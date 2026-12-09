@org.jmlspecs.annotation.NullableByDefault
public class TestShort {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc((short)10, (short)-42);
        wrong_esc((short)10, (short)-42);
    }

    public static void esc(short x, short y) {
        //@ check Short.hashCode(x) == x;
        //@ check Short.compare(x, y) > 0 <==> x > y;
        //@ check Short.compare(x, y) == 0 <==> x == y;
        //@ check Short.compare(x, y) < 0 <==> x < y;
        //@ check Short.compareUnsigned((short)-1, (short)1) > 0;
        //@ check Short.compareUnsigned((short)1, (short)2) < 0;
        //@ check Short.compareUnsigned(x, x) == 0;
        escBits();
        wrong_escBits();
    }

    // Bit-level specs: the proof of this method uses bit-vector arithmetic
    public static void escBits() {
        //@ check Short.reverseBytes((short)0x0102) == (short)0x0201;
        //@ check Short.reverseBytes((short)0x00ff) == -256;
    }

    public static void wrong_esc(short x, short y) {
        //@ check Short.hashCode(x) != x;
        //@ check !(Short.compare(x, y) > 0 <==> x > y);
        //@ check !(Short.compare(x, y) == 0 <==> x == y);
        //@ check !(Short.compare(x, y) < 0 <==> x < y);
        //@ check !(Short.compareUnsigned((short)-1, (short)1) > 0);
        //@ check !(Short.compareUnsigned((short)1, (short)2) < 0);
        //@ check !(Short.compareUnsigned(x, x) == 0);
        escBits();
    }

    public static void wrong_escBits() {
        //@ check Short.reverseBytes((short)0x0102) != (short)0x0201;
        //@ check Short.reverseBytes((short)0x00ff) != -256;
    }
}
