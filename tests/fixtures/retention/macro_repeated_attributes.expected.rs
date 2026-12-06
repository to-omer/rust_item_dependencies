macro_rules! impl_methods {
    ($($(#[$attr:meta])* $name:ident = $value:literal);* $(;)?) => {$(
        $(#[$attr])*
        fn $name() -> u32 { $value }
    )*};
}

impl_methods!(#[inline] used = 42);

fn main() { println!("{}", used()); }
