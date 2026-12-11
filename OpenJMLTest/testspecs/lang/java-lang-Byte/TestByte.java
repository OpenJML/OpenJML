@org.jmlspecs.annotation.NullableByDefault
public class TestByte {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc((byte)10, (byte)-42);
        wrong_esc((byte)10, (byte)-42);
    }

    public static void esc(byte x, byte y) {
        //@ check Byte.hashCode(x) == x;
        //@ check Byte.compare(x, y) > 0 <==> x > y;
        //@ check Byte.compare(x, y) == 0 <==> x == y;
        //@ check Byte.compare(x, y) < 0 <==> x < y;
        //@ check Byte.compareUnsigned((byte)-1, (byte)1) > 0;
        //@ check Byte.compareUnsigned((byte)1, (byte)2) < 0;
        //@ check Byte.compareUnsigned(x, x) == 0;
    }

    public static void wrong_esc(byte x, byte y) {
        //@ check Byte.hashCode(x) != x;
        //@ check !(Byte.compare(x, y) > 0 <==> x > y);
        //@ check !(Byte.compare(x, y) == 0 <==> x == y);
        //@ check !(Byte.compare(x, y) < 0 <==> x < y);
        //@ check !(Byte.compareUnsigned((byte)-1, (byte)1) > 0);
        //@ check !(Byte.compareUnsigned((byte)1, (byte)2) < 0);
        //@ check !(Byte.compareUnsigned(x, x) == 0);
    }
}
