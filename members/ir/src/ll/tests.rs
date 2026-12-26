use super::*;
use pin_init::PtrPinWith;

const LOOP: &str = r#"
source_filename = "loop.c"
define i32 @sum(i32 %n) {
entry:
 br label %loop
loop:
 %i = phi i32 [ 0, %entry ], [ %next, %body ]
 %total = phi i32 [ 0, %entry ], [ %add, %body ]
 %done = icmp eq i32 %i, %n
 br i1 %done, label %exit, label %body
body:
 %next = add nuw i32 %i, 1
 %add = add nsw i32 %i, %total ; accumulator
 br label %loop
exit:
 ret i32 %total
}
"#;
const MEMORY: &str = r#"
@msg = private unnamed_addr constant [5 x i8] c"hi;\0A\00", align 1
@data = internal global [2 x i32] [i32 -1, i32 42], align 4
@ext = external global i32
declare void @log(i32, ...)
define i32 @lookup(i32 %0) {
 %2 = getelementptr inbounds [2 x i32], ptr @data, i64 0, i32 %0
 %3 = load i32, ptr %2, align 4
 %4 = alloca i32, align 4
 store volatile i32 %3, ptr %4, align 4
 call void (i32, ...) @log(i32 %3, ptr %4)
 switch i32 %3, label %bad [i32 -1, label %ok i32 42, label %ok]
ok:
 ret i32 %3
bad:
 unreachable
}
"#;
const FLOAT: &str = r#"
define double @choose(double %x, ptr %fn) {
 br label %later
end:
 %y = fneg double %v
 %ok = fcmp olt double %y, 1.5
 %z = select i1 %ok, double %y, double %x
 ret double %z
later:
 %v = call double %fn(double %x)
 br label %end
}
"#;
fn roundtrip(s: &str) -> String {
    let c = Box::pin_with(Context::new()).unwrap();
    let text = print(&parse(&c, s).unwrap()).unwrap();
    let other = Box::pin_with(Context::new()).unwrap();
    let m = parse(&other, &text).unwrap();
    assert_eq!(text, print(&m).unwrap());
    text
}
#[test]
fn loop_arguments() {
    let c = Box::pin_with(Context::new()).unwrap();
    let m = parse(&c, LOOP).unwrap();
    let f = m.functions().next().unwrap();
    assert_eq!(f.blocks()[1].arguments().count(), 2);
    let Terminator::Branch(edge) = f.blocks()[2].terminator() else {
        panic!()
    };
    assert_eq!(edge.destination, f.blocks()[1]);
    for (arg, name) in edge.arguments.iter().zip(["next", "add"]) {
        assert_eq!(
            arg.value()
                .get_defining_op()
                .unwrap()
                .symbol()
                .unwrap()
                .as_str(),
            name
        )
    }
    assert_eq!(roundtrip(LOOP).matches(" = phi ").count(), 2)
}
#[test]
fn globals_memory_and_switch() {
    assert!(roundtrip(MEMORY).contains("store volatile i32"))
}
#[test]
fn forward_use_and_indirect_call() {
    assert!(roundtrip(FLOAT).contains("call double %"))
}
#[test]
fn rejects_bad_input() {
    let c = Box::pin_with(Context::new()).unwrap();
    for s in [
        "define i32 @f(){ret i32 %missing}",
        "define void @f(){br label %missing}",
        "define void @f(){%p = alloca i32, align 3 ret void}",
        "define void @f(){br label %b b: %x = phi i32 [1, %bogus] ret void}",
        "define i32 @f(){ret double 0.0}",
        "define void @f(){%x = load i32, i32 1 ret void}",
        "define void @f(){",
    ] {
        assert!(parse(&c, s).is_err(), "{s}")
    }
}
#[test]
#[ignore = "requires clang with opaque pointers"]
fn clang_accepts_output() {
    use std::{
        io::Write,
        process::{Command, Stdio},
    };
    for s in [LOOP, MEMORY, FLOAT] {
        let text = roundtrip(s);
        let mut child = Command::new("clang")
            .args(["-x", "ir", "-c", "-", "-o", "/dev/null"])
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(text.as_bytes())
            .unwrap();
        assert!(child.wait().unwrap().success(), "{text}");
    }
}
