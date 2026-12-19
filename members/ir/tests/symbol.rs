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
        OperationKind::Call(m.append_function("target", ctx.i32_ty()).unwrap().symbol())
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
