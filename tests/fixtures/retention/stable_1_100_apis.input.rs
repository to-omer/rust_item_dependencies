use std::mem::DropGuard;

fn unused() {}

fn fail() -> ! {
    panic!("never called");
}

fn handle(value: Result<u32, !>) {
    let guard = DropGuard::new(value.unwrap(), |n| println!("guard:{n}"));
    if *guard == 0 {
        fail();
    }
}

fn main() {
    handle(Ok(42));
}
