macro_rules! declaration {
    () => {
        fn generated(&self) -> impl Iterator<Item = u8>;
    };
}

trait Source {
    fn read(&self) -> u8;
    fn unused_required(&self) -> impl Iterator<Item = u8>;
    async fn unused_async(&self) -> u8 {
        self.read()
    }
    fn needed(&self) -> impl Iterator<Item = u8> {
        core::iter::once(self.read())
    }
    declaration!();
}

macro_rules! methods {
    () => {
        fn unused_required(&self) -> impl Iterator<Item = u8> {
            core::iter::once(99)
        }
        fn read(&self) -> u8 {
            *self
        }
        fn generated(&self) -> impl Iterator<Item = u8> {
            [self.read()].into_iter()
        }
    };
}

impl Source for u8 {
    methods!();
}

fn main() {
    println!(
        "{} {}",
        42_u8.needed().next().unwrap(),
        42_u8.generated().next().unwrap()
    );
}
