//! Module-local bindings for context-owned symbols.
use crate::value::{aggregate_fields, array_data_layout, scalar_bits};
use crate::{
    Block, BlockRef, Constant, Context, Function, FunctionAttributes, OperationKind, Symbol,
    Terminator, ThreadLocalMode, Ty, Type,
};
use hashbrown::HashMap;
use std::{ops::Deref, ptr::NonNull};
use vanad_support::ilist::{Node, OwnedIlist};

struct Binding<'ctx> {
    symbol: Symbol<'ctx>,
    item: Option<BindingKind<'ctx>>,
}

enum BindingKind<'ctx> {
    Function(NonNull<Node<Function<'ctx>>>),
    Declaration(FunctionDeclaration<'ctx>),
    Global(GlobalVariable<'ctx>),
}

pub struct FunctionDeclaration<'ctx> {
    pub symbol: Symbol<'ctx>,
    pub signature: Ty<'ctx>,
    pub attributes: FunctionAttributes<'ctx>,
}

pub struct GlobalVariable<'ctx> {
    pub symbol: Symbol<'ctx>,
    pub element_type: Ty<'ctx>,
    /// A missing initializer denotes a declaration.
    pub initializer: Option<Constant<'ctx>>,
    pub constant: bool,
    pub address_space: u32,
    pub thread_local: ThreadLocalMode,
    pub attributes: GlobalAttributes<'ctx>,
}

impl<'ctx> GlobalVariable<'ctx> {
    pub fn new(
        symbol: Symbol<'ctx>,
        element_type: Ty<'ctx>,
        initializer: Option<Constant<'ctx>>,
    ) -> Self {
        Self {
            symbol,
            element_type,
            initializer,
            constant: false,
            address_space: 0,
            thread_local: ThreadLocalMode::None,
            attributes: GlobalAttributes::default(),
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GlobalAttributes<'ctx> {
    pub linkage: crate::GlobalLinkage,
    pub visibility: crate::Visibility,
    pub unnamed_address: crate::UnnamedAddress,
    pub dso_local: bool,
    pub alignment: u32,
    pub section: Option<&'ctx [u8]>,
    pub comdat: Option<crate::Comdat<'ctx>>,
}

pub enum ModuleSymbol<'m, 'ctx> {
    Function(&'m Function<'ctx>),
    Declaration(&'m FunctionDeclaration<'ctx>),
    Global(&'m GlobalVariable<'ctx>),
}

pub struct Module<'ctx> {
    ctx: &'ctx Context,
    name: Box<str>,
    symbols: HashMap<&'ctx str, Binding<'ctx>>,
    functions: OwnedIlist<Function<'ctx>>,
}

/// Edit a definition without allowing replacement of its bound symbol.
pub struct FunctionMut<'m, 'ctx>(&'m mut Function<'ctx>);

impl<'ctx> Deref for FunctionMut<'_, 'ctx> {
    type Target = Function<'ctx>;
    fn deref(&self) -> &Self::Target {
        self.0
    }
}
impl<'ctx> FunctionMut<'_, 'ctx> {
    pub fn attributes_mut(&mut self) -> &mut FunctionAttributes<'ctx> {
        self.0.attributes_mut()
    }
    pub fn entry_mut(&mut self) -> &mut Block<'ctx> {
        self.0.entry_mut()
    }
    pub fn blocks_mut(&mut self) -> impl Iterator<Item = &mut Block<'ctx>> {
        self.0.blocks_mut()
    }
    pub fn append_block(&mut self, body: BlockRef<'ctx>, term: Terminator<'ctx>) {
        self.0.append_block(body, term)
    }
}

impl<'ctx> Module<'ctx> {
    pub(crate) fn new(ctx: &'ctx Context, name: Box<str>) -> Self {
        Self {
            ctx,
            name,
            symbols: HashMap::new(),
            functions: OwnedIlist::new(),
        }
    }
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn context(&self) -> &'ctx Context {
        self.ctx
    }
    pub fn lookup_symbol(&self, name: &str) -> Option<Symbol<'ctx>> {
        self.symbols.get(name).map(|binding| binding.symbol)
    }
    pub fn intern_symbol(&mut self, name: &str) -> Symbol<'ctx> {
        if let Some(symbol) = self.lookup_symbol(name) {
            return symbol;
        }
        let symbol = self.ctx.symbol(name);
        self.symbols
            .insert(symbol.as_str(), Binding { symbol, item: None });
        symbol
    }
    pub fn lookup_function(&self, name: &str) -> Option<&Function<'ctx>> {
        match self.lookup(name)? {
            ModuleSymbol::Function(function) => Some(function),
            _ => None,
        }
    }
    pub fn resolve(&self, symbol: Symbol<'ctx>) -> Option<&Function<'ctx>> {
        self.lookup_function(symbol.as_str())
            .filter(|f| f.symbol() == symbol)
    }
    pub fn lookup(&self, name: &str) -> Option<ModuleSymbol<'_, 'ctx>> {
        match self.symbols.get(name)?.item.as_ref()? {
            BindingKind::Function(node) => {
                // The append-only list owns the node for the lifetime of the module.
                Some(ModuleSymbol::Function(unsafe { node.as_ref() }.value()))
            }
            BindingKind::Declaration(decl) => Some(ModuleSymbol::Declaration(decl)),
            BindingKind::Global(global) => Some(ModuleSymbol::Global(global)),
        }
    }
    pub fn resolve_symbol(&self, symbol: Symbol<'ctx>) -> Option<ModuleSymbol<'_, 'ctx>> {
        if self.lookup_symbol(symbol.as_str())? != symbol {
            return None;
        }
        self.lookup(symbol.as_str())
    }
    pub fn lookup_declaration(&self, name: &str) -> Option<&FunctionDeclaration<'ctx>> {
        match self.lookup(name)? {
            ModuleSymbol::Declaration(decl) => Some(decl),
            _ => None,
        }
    }
    pub fn lookup_global(&self, name: &str) -> Option<&GlobalVariable<'ctx>> {
        match self.lookup(name)? {
            ModuleSymbol::Global(global) => Some(global),
            _ => None,
        }
    }
    pub fn declarations(&self) -> impl Iterator<Item = &FunctionDeclaration<'ctx>> {
        self.symbols
            .values()
            .filter_map(|binding| match &binding.item {
                Some(BindingKind::Declaration(decl)) => Some(decl),
                _ => None,
            })
    }
    pub fn globals(&self) -> impl Iterator<Item = &GlobalVariable<'ctx>> {
        self.symbols
            .values()
            .filter_map(|binding| match &binding.item {
                Some(BindingKind::Global(global)) => Some(global),
                _ => None,
            })
    }
    pub fn functions(
        &self,
    ) -> impl ExactSizeIterator<Item = &Function<'ctx>> + DoubleEndedIterator {
        self.functions.iter()
    }
    pub fn functions_mut(&mut self) -> impl Iterator<Item = FunctionMut<'_, 'ctx>> {
        self.functions.iter_mut().map(FunctionMut)
    }
    pub fn lookup_function_mut(&mut self, name: &str) -> Option<FunctionMut<'_, 'ctx>> {
        let symbol = self.lookup_symbol(name)?;
        self.functions_mut().find(|f| f.symbol() == symbol)
    }
    fn binding_mut(&mut self, symbol: Symbol<'ctx>) -> Result<&mut Binding<'ctx>, String> {
        if self.ctx.symbol(symbol.as_str()) != symbol {
            return Err(format!("symbol {symbol} belongs to another context"));
        }
        Ok(self
            .symbols
            .entry(symbol.as_str())
            .or_insert(Binding { symbol, item: None }))
    }
    pub fn insert_declaration(
        &mut self,
        declaration: FunctionDeclaration<'ctx>,
    ) -> Result<(), String> {
        let symbol = declaration.symbol;
        if !matches!(declaration.signature.as_type(), Type::Function(_)) {
            return Err(format!("invalid function signature for {symbol}"));
        }
        let binding = self.binding_mut(symbol)?;
        if binding.item.is_some() {
            return Err(format!("duplicate symbol {symbol}"));
        }
        binding.item = Some(BindingKind::Declaration(declaration));
        Ok(())
    }
    pub fn declare_function(
        &mut self,
        name: &str,
        signature: Ty<'ctx>,
    ) -> Result<Symbol<'ctx>, String> {
        let symbol = self.ctx.symbol(name);
        self.insert_declaration(FunctionDeclaration {
            symbol,
            signature,
            attributes: FunctionAttributes::default(),
        })?;
        Ok(symbol)
    }
    /// Insert a global declaration or definition. A matching declaration can be defined once.
    pub fn insert_global(&mut self, global: GlobalVariable<'ctx>) -> Result<(), String> {
        let symbol = global.symbol;
        let align = global.attributes.alignment;
        if align != 0 && !align.is_power_of_two() {
            return Err(format!("invalid alignment for {symbol}"));
        }
        let binding = self.binding_mut(symbol)?;
        match &binding.item {
            None => {}
            Some(BindingKind::Global(decl))
                if decl.initializer.is_none() && global.initializer.is_some() =>
            {
                if decl.element_type != global.element_type
                    || decl.address_space != global.address_space
                    || decl.constant != global.constant
                    || decl.thread_local != global.thread_local
                {
                    return Err(format!("incompatible definition of {symbol}"));
                }
            }
            _ => return Err(format!("duplicate symbol {symbol}")),
        }
        binding.item = Some(BindingKind::Global(global));
        Ok(())
    }
    pub fn append_global(
        &mut self,
        name: &str,
        element_type: Ty<'ctx>,
        initializer: Option<Constant<'ctx>>,
    ) -> Result<Symbol<'ctx>, String> {
        let symbol = self.ctx.symbol(name);
        self.insert_global(GlobalVariable::new(symbol, element_type, initializer))?;
        Ok(symbol)
    }
    /// Attach a standalone definition, resolving an existing forward reference.
    pub fn insert_function(
        &mut self,
        function: Function<'ctx>,
    ) -> Result<FunctionMut<'_, 'ctx>, String> {
        let symbol = function.symbol();
        if !std::ptr::eq(function.context(), self.ctx) || self.ctx.symbol(function.name()) != symbol
        {
            return Err("function belongs to another context".into());
        }
        let binding = self
            .symbols
            .entry(symbol.as_str())
            .or_insert(Binding { symbol, item: None });
        match &binding.item {
            None => {}
            Some(BindingKind::Declaration(decl)) => {
                if decl.signature != function.signature()
                    || decl.attributes.properties.calling_convention
                        != function.attributes().properties.calling_convention
                {
                    return Err(format!("incompatible definition of {symbol}"));
                }
            }
            _ => return Err(format!("duplicate symbol {symbol}")),
        }
        self.functions.push_back(function);
        binding.item = self
            .functions
            .back_node()
            .map(|node| BindingKind::Function(node.into()));
        Ok(FunctionMut(self.functions.back_mut().unwrap()))
    }
    pub fn append_function(
        &mut self,
        name: &str,
        return_type: Ty<'ctx>,
    ) -> Result<FunctionMut<'_, 'ctx>, String> {
        let function = Function::new(self.ctx.symbol(name), return_type, self.ctx.create_block());
        self.insert_function(function)
    }
    pub fn append_function_with_signature(
        &mut self,
        name: &str,
        return_type: Ty<'ctx>,
        parameters: &[Ty<'ctx>],
        variadic: bool,
    ) -> Result<FunctionMut<'_, 'ctx>, String> {
        let entry = self.ctx.create_block();
        for &parameter in parameters {
            entry.append_argument(parameter);
        }
        let mut function = Function::new(self.ctx.symbol(name), return_type, entry);
        function.set_variadic(variadic);
        if let Some(declaration) = self.lookup_declaration(name) {
            *function.attributes_mut() = declaration.attributes.clone();
        }
        self.insert_function(function)
    }
    fn verify_address(&self, symbol: Symbol<'ctx>, address_space: u32) -> Result<(), String> {
        if self.ctx.symbol(symbol.as_str()) != symbol {
            return Err(format!("foreign address symbol {symbol}"));
        }
        let expected = match self.resolve_symbol(symbol) {
            Some(ModuleSymbol::Global(global)) => global.address_space,
            Some(ModuleSymbol::Function(_) | ModuleSymbol::Declaration(_)) => 0,
            None => return Ok(()),
        };
        if address_space != expected {
            return Err(format!("address space mismatch for {symbol}"));
        }
        Ok(())
    }
    fn verify_constant(&self, ty: Ty<'_>, constant: Constant<'ctx>) -> Result<(), String> {
        let node = ty.as_type();
        match constant {
            Constant::Undef | Constant::Poison => {}
            Constant::NullPointer if matches!(node, Type::Pointer(_)) => {}
            Constant::Float(_) if matches!(node, Type::Float) => {}
            Constant::Double(_) if matches!(node, Type::Double) => {}
            Constant::Integer(bytes)
                if matches!(node, Type::Integer(integer)
                if Self::matches_bits(bytes, integer.bits())) => {}
            Constant::AggregateZero
                if matches!(node, Type::Array(_)) || node.record_packing().is_some() => {}
            Constant::ByteArray(bytes)
                if array_data_layout(ty).is_some_and(|(_, size)| bytes.len() == size) => {}
            Constant::Vector(bytes)
                if matches!(node, Type::FixedVector(vector)
                if scalar_bits(vector.elem()).is_some_and(|bits| {
                    let stride = bits.div_ceil(8) as usize;
                    stride != 0
                        && stride.checked_mul(vector.len() as usize) == Some(bytes.len())
                        && bytes.chunks_exact(stride).all(|lane| Self::matches_bits(lane, bits))
                })) => {}
            Constant::GlobalAddress(symbol) | Constant::GlobalGep { name: symbol, .. } => {
                let Type::Pointer(pointer) = node else {
                    return Err(format!("address of {symbol} requires a pointer type"));
                };
                self.verify_address(symbol, pointer.addr_space())?;
                if let Constant::GlobalGep { indices, .. } = constant {
                    for &(index, bytes) in indices {
                        self.verify_constant(index, Constant::Integer(bytes))?;
                    }
                }
            }
            Constant::AddressCast { source, value } => {
                if !matches!(
                    (source.as_type(), node),
                    (Type::Pointer(_), Type::Pointer(_) | Type::Integer(_))
                        | (Type::Integer(_), Type::Pointer(_))
                ) {
                    return Err("invalid constant address cast".into());
                }
                self.verify_constant(source, *value)?;
            }
            Constant::Aggregate(parts) => {
                for (field, &part) in aggregate_fields(ty, parts.len())?.into_iter().zip(parts) {
                    self.verify_constant(field, part)?;
                }
            }
            _ => return Err("constant type mismatch".into()),
        }
        Ok(())
    }
    fn matches_bits(bytes: &[u8], bits: u32) -> bool {
        let remainder = bits % 8;
        bytes.len() == bits.div_ceil(8) as usize
            && (remainder == 0 || bytes.last().is_some_and(|byte| byte >> remainder == 0))
    }
    /// External references may remain unresolved. Bound references must match their targets.
    pub fn verify(&self) -> Result<(), String> {
        for global in self.globals() {
            if let Some(initializer) = global.initializer {
                self.verify_constant(global.element_type, initializer)
                    .map_err(|e| format!("{}: {e}", global.symbol))?;
            }
        }
        for function in self.functions() {
            if !std::ptr::eq(function.context(), self.ctx) {
                return Err(format!("{}: foreign entry block", function.name()));
            }
            function
                .verify()
                .map_err(|e| format!("{}: {e}", function.name()))?;
            for op in function.blocks().flat_map(|block| block.body.operations()) {
                if let OperationKind::ConstantOperation(constant) = op.kind() {
                    self.verify_constant(op.result().value().ty(), constant)
                        .map_err(|e| format!("{}: {e}", function.name()))?;
                }
                let OperationKind::Call(symbol) = op.kind() else {
                    continue;
                };
                if self.ctx.symbol(symbol.as_str()) != symbol {
                    return Err(format!("{}: foreign callee {symbol}", function.name()));
                }
                let (signature, convention) = match self.resolve_symbol(symbol) {
                    Some(ModuleSymbol::Function(target)) => (
                        target.signature(),
                        target.attributes().properties.calling_convention,
                    ),
                    Some(ModuleSymbol::Declaration(target)) => (
                        target.signature,
                        target.attributes.properties.calling_convention,
                    ),
                    Some(ModuleSymbol::Global(_)) => {
                        return Err(format!(
                            "{}: {symbol} is a global variable",
                            function.name()
                        ));
                    }
                    None => continue,
                };
                let node = signature.as_type();
                let Type::Function(target) = node else {
                    unreachable!()
                };
                let params = node.tail();
                let mut args = op.operands().map(|arg| arg.value().ty());
                if op.result().value().ty() != target.ret()
                    || op.calling_convention() != convention
                    || op.variadic_fixed_count() != target.vararg().then_some(params.len())
                    || !args.by_ref().take(params.len()).eq(params.iter().copied())
                    || (!target.vararg() && args.next().is_some())
                {
                    return Err(format!(
                        "{}: incompatible call to {symbol}",
                        function.name()
                    ));
                }
            }
        }
        Ok(())
    }
}
