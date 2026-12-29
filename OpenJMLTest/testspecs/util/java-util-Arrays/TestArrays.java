import java.util.Arrays;

/** Tests of Arrays.toString, hashCode, deepToString and deepHashCode, in particular on null (#1360); other methods are
    not yet covered.
    Each wrong_ method has one claim that is false. */
public class TestArrays {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        null_int();
        wrong_hashCode_int();
        wrong_toString_int();
        null_long();
        wrong_hashCode_long();
        wrong_toString_long();
        null_short();
        wrong_hashCode_short();
        wrong_toString_short();
        null_char();
        wrong_hashCode_char();
        wrong_toString_char();
        null_byte();
        wrong_hashCode_byte();
        wrong_toString_byte();
        null_boolean();
        wrong_hashCode_boolean();
        wrong_toString_boolean();
        null_float();
        wrong_hashCode_float();
        wrong_toString_float();
        null_double();
        wrong_hashCode_double();
        wrong_toString_double();
        null_Object();
        wrong_hashCode_Object();
        wrong_toString_Object();
        deepNull();
        wrong_deepHashCode();
        wrong_deepToString();
        notNull();
        wrong_notNull();
        System.out.println("END");
    }

    public static void null_int() {
        int h = Arrays.hashCode((int[]) null);
        //@ check h == 0;
        String s = Arrays.toString((int[]) null);
        //@ check s.equals("null");
    }

    public static void wrong_hashCode_int() {
        int h = Arrays.hashCode((int[]) null);
        //@ check h != 0;
    }

    public static void wrong_toString_int() {
        String s = Arrays.toString((int[]) null);
        //@ check !s.equals("null");
    }

    public static void null_long() {
        int h = Arrays.hashCode((long[]) null);
        //@ check h == 0;
        String s = Arrays.toString((long[]) null);
        //@ check s.equals("null");
    }

    public static void wrong_hashCode_long() {
        int h = Arrays.hashCode((long[]) null);
        //@ check h != 0;
    }

    public static void wrong_toString_long() {
        String s = Arrays.toString((long[]) null);
        //@ check !s.equals("null");
    }

    public static void null_short() {
        int h = Arrays.hashCode((short[]) null);
        //@ check h == 0;
        String s = Arrays.toString((short[]) null);
        //@ check s.equals("null");
    }

    public static void wrong_hashCode_short() {
        int h = Arrays.hashCode((short[]) null);
        //@ check h != 0;
    }

    public static void wrong_toString_short() {
        String s = Arrays.toString((short[]) null);
        //@ check !s.equals("null");
    }

    public static void null_char() {
        int h = Arrays.hashCode((char[]) null);
        //@ check h == 0;
        String s = Arrays.toString((char[]) null);
        //@ check s.equals("null");
    }

    public static void wrong_hashCode_char() {
        int h = Arrays.hashCode((char[]) null);
        //@ check h != 0;
    }

    public static void wrong_toString_char() {
        String s = Arrays.toString((char[]) null);
        //@ check !s.equals("null");
    }

    public static void null_byte() {
        int h = Arrays.hashCode((byte[]) null);
        //@ check h == 0;
        String s = Arrays.toString((byte[]) null);
        //@ check s.equals("null");
    }

    public static void wrong_hashCode_byte() {
        int h = Arrays.hashCode((byte[]) null);
        //@ check h != 0;
    }

    public static void wrong_toString_byte() {
        String s = Arrays.toString((byte[]) null);
        //@ check !s.equals("null");
    }

    public static void null_boolean() {
        int h = Arrays.hashCode((boolean[]) null);
        //@ check h == 0;
        String s = Arrays.toString((boolean[]) null);
        //@ check s.equals("null");
    }

    public static void wrong_hashCode_boolean() {
        int h = Arrays.hashCode((boolean[]) null);
        //@ check h != 0;
    }

    public static void wrong_toString_boolean() {
        String s = Arrays.toString((boolean[]) null);
        //@ check !s.equals("null");
    }

    public static void null_float() {
        int h = Arrays.hashCode((float[]) null);
        //@ check h == 0;
        String s = Arrays.toString((float[]) null);
        //@ check s.equals("null");
    }

    public static void wrong_hashCode_float() {
        int h = Arrays.hashCode((float[]) null);
        //@ check h != 0;
    }

    public static void wrong_toString_float() {
        String s = Arrays.toString((float[]) null);
        //@ check !s.equals("null");
    }

    public static void null_double() {
        int h = Arrays.hashCode((double[]) null);
        //@ check h == 0;
        String s = Arrays.toString((double[]) null);
        //@ check s.equals("null");
    }

    public static void wrong_hashCode_double() {
        int h = Arrays.hashCode((double[]) null);
        //@ check h != 0;
    }

    public static void wrong_toString_double() {
        String s = Arrays.toString((double[]) null);
        //@ check !s.equals("null");
    }

    public static void null_Object() {
        int h = Arrays.hashCode((Object[]) null);
        //@ check h == 0;
        String s = Arrays.toString((Object[]) null);
        //@ check s.equals("null");
    }

    public static void wrong_hashCode_Object() {
        int h = Arrays.hashCode((Object[]) null);
        //@ check h != 0;
    }

    public static void wrong_toString_Object() {
        String s = Arrays.toString((Object[]) null);
        //@ check !s.equals("null");
    }

    public static void deepNull() {
        int h = Arrays.deepHashCode(null);
        //@ check h == 0;
        String s = Arrays.deepToString(null);
        //@ check s.equals("null");
    }

    public static void wrong_deepHashCode() {
        int h = Arrays.deepHashCode(null);
        //@ check h != 0;
    }

    public static void wrong_deepToString() {
        String s = Arrays.deepToString(null);
        //@ check !s.equals("null");
    }

    public static void notNull() {
        String s = Arrays.toString(new int[]{1, 2});
        //@ check s != null;
    }

    public static void wrong_notNull() {
        String s = Arrays.toString(new int[]{1, 2});
        //@ check s.equals("null");
    }
}
