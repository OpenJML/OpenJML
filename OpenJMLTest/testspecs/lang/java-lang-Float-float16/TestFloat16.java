// Tests of the conversions between float and the binary16 format
public class TestFloat16 {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        special();
        encode();
        symbolic(1.5f);
        nonnegative((short)100);
        wrong_infinity();
        wrong_overflow();
        wrong_negative(-1.5f);
        System.out.println("DONE");
    }

    public static void special() {
        //@ check Float.isNaN(Float.float16ToFloat((short)31745));
        //@ check Float.isNaN(Float.float16ToFloat((short)-1));
        //@ check Float.float16ToFloat((short)31744) == Float.POSITIVE_INFINITY;
        //@ check Float.float16ToFloat((short)-1024) == Float.NEGATIVE_INFINITY;
        //@ check Float.float16ToFloat((short)0) == 0.0f;
    }

    public static void encode() {
        //@ check Float.floatToFloat16(Float.POSITIVE_INFINITY) == 31744;
        //@ check Float.floatToFloat16(70000.0f) == 31744;
        //@ check Float.floatToFloat16(-70000.0f) == -1024;
        //@ check Float.floatToFloat16(0.0f) == 0;
        float z = -0.0f; // in a Java statement, because RAC evaluates -0.0f in a specification as a real number
        //@ check Float.floatToFloat16(z) == Short.MIN_VALUE;
        //@ check Float.floatToFloat16(1.0E-10f) == 0;
    }

    //@ requires 1.0f <= f <= 1000.0f;
    public static void symbolic(float f) {
        short s = Float.floatToFloat16(f);
        //@ check 0 < s < 31744;
        float g = Float.float16ToFloat(s);
        //@ check 0.0f < g <= 65504.0f;
    }

    //@ requires 0 <= s <= 31744;
    public static void nonnegative(short s) {
        //@ check Float.float16ToFloat(s) >= 0.0f;
    }

    public static void wrong_infinity() {
        //@ check Float.float16ToFloat((short)31744) == Float.MAX_VALUE;
    }

    public static void wrong_overflow() {
        //@ check Float.floatToFloat16(70000.0f) == Short.MAX_VALUE;
    }

    //@ requires f < 0.0f;
    public static void wrong_negative(float f) {
        //@ check Float.floatToFloat16(f) >= 0;
    }
}
