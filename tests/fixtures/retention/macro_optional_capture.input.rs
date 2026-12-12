trait Scan {
    fn scan() -> u32;
}

enum Kind {
    A,
    B,
}

mod scanning {
    macro_rules! value {
        ($read:ident) => {
            $read()
        };
    }
    pub(crate) use value as read_value;
}
use scanning::read_value as scan_value;

macro_rules! implement {
    (@convert) => {};
    (@convert $kind:expr) => {};
    ($($ty:ty => $read:ident $(/ $kind:expr)? $(; $width:literal)?),* $(,)?) => {
        $(impl Scan for $ty {
            implement!(@convert $($kind)?);
            #[inline]
            fn scan() -> u32 { scan_value!($read) }
        })*
    };
}

fn read() -> u32 {
    42
}

implement!(u8 => read / Kind::A; 1, u32 => read / if true { Kind::A } else { Kind::B }, i32 => read);

fn main() {
    println!("{}", u32::scan());
}
