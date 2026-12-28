@org.jmlspecs.annotation.NullableByDefault
public class TestShort {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc((short)10, (short)-42);
        wrong_esc_1((short)10, (short)-42);
        wrong_esc_2((short)10, (short)-42);
        wrong_esc_3((short)10, (short)-42);
        wrong_esc_4((short)10, (short)-42);
        wrong_esc_5((short)10, (short)-42);
        wrong_esc_6((short)10, (short)-42);
        wrong_esc_7((short)10, (short)-42);
        narrowing();
        wrong_narrowing();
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
        wrong_escBits_1();
        wrong_escBits_2();
    }

    // Bit-level specs: the proof of this method uses bit-vector arithmetic
    public static void escBits() {
        //@ check Short.reverseBytes((short)0x0102) == (short)0x0201;
        //@ check Short.reverseBytes((short)0x00ff) == -256;
    }

    public static void wrong_esc_1(short x, short y) {
        //@ check Short.hashCode(x) != x;
    }

    public static void wrong_esc_2(short x, short y) {
        //@ check !(Short.compare(x, y) > 0 <==> x > y);
    }

    public static void wrong_esc_3(short x, short y) {
        //@ check !(Short.compare(x, y) == 0 <==> x == y);
    }

    public static void wrong_esc_4(short x, short y) {
        //@ check !(Short.compare(x, y) < 0 <==> x < y);
    }

    public static void wrong_esc_5(short x, short y) {
        //@ check !(Short.compareUnsigned((short)-1, (short)1) > 0);
    }

    public static void wrong_esc_6(short x, short y) {
        //@ check !(Short.compareUnsigned((short)1, (short)2) < 0);
    }

    public static void wrong_esc_7(short x, short y) {
        //@ check !(Short.compareUnsigned(x, x) == 0);
    }

    public static void wrong_escBits_1() {
        //@ check Short.reverseBytes((short)0x0102) != (short)0x0201;
    }

    public static void wrong_escBits_2() {
        //@ check Short.reverseBytes((short)0x00ff) != -256;
    }

    // byteValue keeps the low-order 8 bits (#1359)
    public static void narrowing() {
        Short a = (short)300;
        byte b = a.byteValue();
        //@ check b == 44;
    }

    public static void wrong_narrowing() {
        Short a = (short)300;
        byte b = a.byteValue();
        //@ check b != 44;
    }
}
