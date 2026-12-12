use core::ops::{Deref, Mul};

struct Wrapper<T>(T);
struct Borrowed(Wrapper<u8>);

impl Deref for Borrowed {
    type Target = Wrapper<u8>;

    fn deref(&self) -> &Wrapper<u8> {
        &self.0
    }
}

impl<T> Mul<Wrapper<T>> for &Wrapper<T> {
    type Output = u8;

    fn mul(self, _: Wrapper<T>) -> u8 {
        99
    }
}

impl<T> Mul<&Wrapper<T>> for &Wrapper<T> {
    type Output = u8;

    fn mul(self, _: &Wrapper<T>) -> u8 {
        42
    }
}

fn multiply<T>(lower: Wrapper<T>, upper: Wrapper<T>) -> u8 {
    &lower * &upper
}

fn value(wrapper: &Wrapper<u8>) -> u8 {
    wrapper.0
}

fn main() {
    let wrapped = Borrowed(Wrapper(7));
    println!("{} {}", multiply(Wrapper(()), Wrapper(())), value(&wrapped));
}
