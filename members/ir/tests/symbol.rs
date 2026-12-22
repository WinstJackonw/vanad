use ir::*;
use pin_init::PtrPinWith;

#[test]
fn module_bindings_and_direct_calls() {
    assert_eq!(size_of::<Symbol>(), size_of::<usize>());
    assert_eq!(size_of::<Option<Symbol>>(), size_of::<usize>());
    let ctx = Box::pin_with(Context::new()).unwrap();
    let mut m = ctx.create_module("m");
    let target = m.intern_symbol("target");
    assert!(m.lookup_function("target").is_none());
    let b = m
        .append_function("caller", ctx.i32_ty())
        .unwrap()
        .entry_block();
    let call = b.append_symbol_call(target, ctx.i32_ty(), &[]);
    assert_eq!(call.symbol(), None);
    assert_eq!(
        call.kind(),
        OpKind::Call(Callee::Direct(
            m.append_function("target", ctx.i32_ty()).unwrap().symbol()
        ))
    );
    assert_eq!(m.lookup_function("target").unwrap().symbol(), target);
    assert_eq!(ctx.create_module("other").lookup_symbol("target"), None);
}
#[test]
fn local_names_roundtrip() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let b = ctx.create_block();
    let x = b.append_argument(ctx.i32_ty()).value();
    let a = b.append_binary(BinOp::Add, x, x);
    let sum = b.append_binary(BinOp::Add, a.result().value(), x);
    sum.set_symbol(Some(ctx.symbol("sum")));
    let f = Function::single("triple", b, Some(sum.result().value()));
    let bytes = bitcode::encode(&f).unwrap();
    let decoded = bitcode::decode(&ctx, &bytes).unwrap();
    let names = decoded
        .entry_block()
        .operations()
        .map(|op| op.symbol())
        .collect::<Vec<_>>();
    assert_eq!(names, [None, Some(ctx.symbol("sum"))]);
    assert_eq!(a.symbol(), None);
}

#[test]
fn function_bindings_survive_append_and_module_move() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let mut module = ctx.create_module("functions");
    module.append_function("first", ctx.void_ty()).unwrap();
    let address = std::ptr::from_ref(module.lookup_function("first").unwrap());
    for i in 0..512 {
        module
            .append_function(&format!("f{i}"), ctx.void_ty())
            .unwrap();
    }
    let moved = Box::new(module);
    assert_eq!(
        address,
        std::ptr::from_ref(moved.lookup_function("first").unwrap())
    );
    assert_eq!(moved.functions().count(), 513);
    assert_eq!(moved.lookup_function("f511").unwrap().name(), "f511");
}

#[test]
fn definition_binding_is_checked_and_editable() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let other = Box::pin_with(Context::new()).unwrap();
    let mut module = ctx.create_module("m");
    let id = module.intern_symbol("id");
    let entry = ctx.create_block();
    let arg = entry.append_argument(ctx.i32_ty()).value();
    module
        .insert_function(Function::single("id", entry, Some(arg)))
        .unwrap();
    assert_eq!(
        module.resolve(id).unwrap().signature(),
        ctx.function_ty(ctx.i32_ty(), &[ctx.i32_ty()], false)
    );
    assert!(module.append_function("id", ctx.void_ty()).is_err());
    assert!(module.resolve(other.symbol("id")).is_none());
    assert!(
        module
            .insert_function(Function::single("foreign", other.create_block(), None))
            .is_err()
    );
    assert!(module.lookup_symbol("foreign").is_none());
    module
        .lookup_function_mut("id")
        .unwrap()
        .attributes_mut()
        .properties
        .no_inline = true;
    assert!(
        module
            .resolve(id)
            .unwrap()
            .attributes()
            .properties
            .no_inline
    );
    assert_eq!(module.functions().len(), 1);
    module.verify().unwrap();
}

#[test]
fn forward_call_is_checked_once_defined() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let mut module = ctx.create_module("m");
    let target = module.intern_symbol("target");
    let entry = ctx.create_block();
    let call = entry.append_symbol_call(target, ctx.i32_ty(), &[]);
    module
        .insert_function(Function::single(
            "caller",
            entry,
            Some(call.result().value()),
        ))
        .unwrap();
    module.verify().unwrap();
    module.append_function("target", ctx.void_ty()).unwrap();
    assert!(
        module
            .verify()
            .unwrap_err()
            .contains("incompatible call to target")
    );
}

#[test]
fn variadic_declaration_is_checked_and_can_be_defined() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let mut module = ctx.create_module("m");
    let word = ctx.i32_ty();
    let target = module.intern_symbol("target");
    assert_eq!(
        module.declare_function("target", ctx.function_ty(word, &[word], true)),
        Ok(target)
    );
    let caller = module
        .append_function("caller", word)
        .unwrap()
        .entry_block();
    let arg = caller.append_argument(word).value();
    let call = caller.append_symbol_call(target, word, &[arg, arg]);
    assert!(module.verify().unwrap_err().contains("incompatible call"));
    call.set_variadic_fixed_count(1);
    module.verify().unwrap();

    assert!(module.append_function("target", word).is_err());
    assert_eq!(module.declarations().count(), 1);
    let target_fn = module
        .append_function_with_signature("target", word, &[word], true)
        .unwrap();
    assert!(target_fn.is_variadic());
    assert_eq!(module.declarations().count(), 0);
    assert!(matches!(
        module.resolve_symbol(target),
        Some(ModuleSymbol::Function(_))
    ));
    module.verify().unwrap();
}

#[test]
fn globals_share_the_module_namespace_and_verify_symbolic_addresses() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let foreign = Box::pin_with(Context::new()).unwrap();
    let mut module = ctx.create_module("m");
    let word = ctx.i32_ty();
    let target = module.intern_symbol("target");
    module
        .append_global(
            "address",
            ctx.ptr_ty(),
            Some(Constant::GlobalAddress(target)),
        )
        .unwrap();
    module.verify().unwrap();
    let mut declaration = GlobalVariable::new(target, word, None);
    declaration.address_space = 1;
    module.insert_global(declaration).unwrap();
    assert!(
        module
            .verify()
            .unwrap_err()
            .contains("address space mismatch")
    );
    assert!(module.append_function("target", word).is_err());
    assert!(module.resolve_symbol(foreign.symbol("target")).is_none());
    assert!(
        module
            .append_global("target", word, Some(Constant::Undef))
            .is_err()
    );
    assert!(
        module
            .lookup_global("target")
            .unwrap()
            .initializer
            .is_none()
    );
    let mut definition = GlobalVariable::new(target, word, Some(Constant::Integer(&[7, 0, 0, 0])));
    definition.address_space = 1;
    module.insert_global(definition).unwrap();
    assert_eq!(module.globals().count(), 2);
    assert!(
        matches!(module.resolve_symbol(target), Some(ModuleSymbol::Global(global))
        if global.initializer.is_some())
    );
}

#[test]
fn module_rejects_calls_to_globals_and_mistyped_initializers() {
    let ctx = Box::pin_with(Context::new()).unwrap();
    let mut module = ctx.create_module("m");
    let target = module
        .append_global("target", ctx.i32_ty(), Some(Constant::Float(0)))
        .unwrap();
    assert!(
        module
            .verify()
            .unwrap_err()
            .contains("constant type mismatch")
    );

    let mut module = ctx.create_module("m");
    module.append_global("target", ctx.i32_ty(), None).unwrap();
    let caller = module
        .append_function("caller", ctx.void_ty())
        .unwrap()
        .entry_block();
    caller.append_symbol_call(target, ctx.void_ty(), &[]);
    assert!(
        module
            .verify()
            .unwrap_err()
            .contains("target is a global variable")
    );
}
