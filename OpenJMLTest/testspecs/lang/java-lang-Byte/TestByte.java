@org.jmlspecs.annotation.NullableByDefault
public class TestByte {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc((byte)10, (byte)-42);
        wrong_esc_1((byte)10, (byte)-42);
        wrong_esc_2((byte)10, (byte)-42);
        wrong_esc_3((byte)10, (byte)-42);
        wrong_esc_4((byte)10, (byte)-42);
        wrong_esc_5((byte)10, (byte)-42);
        wrong_esc_6((byte)10, (byte)-42);
        wrong_esc_7((byte)10, (byte)-42);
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

    public static void wrong_esc_1(byte x, byte y) {
        //@ check Byte.hashCode(x) != x;
    }

    public static void wrong_esc_2(byte x, byte y) {
        //@ check !(Byte.compare(x, y) > 0 <==> x > y);
    }

    public static void wrong_esc_3(byte x, byte y) {
        //@ check !(Byte.compare(x, y) == 0 <==> x == y);
    }

    public static void wrong_esc_4(byte x, byte y) {
        //@ check !(Byte.compare(x, y) < 0 <==> x < y);
    }

    public static void wrong_esc_5(byte x, byte y) {
        //@ check !(Byte.compareUnsigned((byte)-1, (byte)1) > 0);
    }

    public static void wrong_esc_6(byte x, byte y) {
        //@ check !(Byte.compareUnsigned((byte)1, (byte)2) < 0);
    }

    public static void wrong_esc_7(byte x, byte y) {
        //@ check !(Byte.compareUnsigned(x, x) == 0);
    }
}
