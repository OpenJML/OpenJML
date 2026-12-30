import java.nio.*;

public class TestByteOrder {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        constants();
        wrong_constants_1();
        wrong_constants_2();
        wrong_constants_3();
        nativeOrder();
        wrong_nativeOrder();
        System.out.println("DONE");
    }

    public static void constants() {
        //@ check ByteOrder.BIG_ENDIAN != ByteOrder.LITTLE_ENDIAN;
        String s = ByteOrder.BIG_ENDIAN.toString();
        //@ check s.equals("BIG_ENDIAN");
        String t = ByteOrder.LITTLE_ENDIAN.toString();
        //@ check t.equals("LITTLE_ENDIAN");
    }

    public static void nativeOrder() {
        ByteOrder o = ByteOrder.nativeOrder();
        //@ check o == ByteOrder.BIG_ENDIAN || o == ByteOrder.LITTLE_ENDIAN;
    }

    public static void wrong_constants_1() {
        //@ check ByteOrder.BIG_ENDIAN == ByteOrder.LITTLE_ENDIAN;
    }

    public static void wrong_constants_2() {
        String s = ByteOrder.BIG_ENDIAN.toString();
        //@ check !(s.equals("BIG_ENDIAN"));
    }

    public static void wrong_constants_3() {
        String s = ByteOrder.BIG_ENDIAN.toString();
        String t = ByteOrder.LITTLE_ENDIAN.toString();
        //@ check !(t.equals("LITTLE_ENDIAN"));
    }

    public static void wrong_nativeOrder() {
        ByteOrder o = ByteOrder.nativeOrder();
        //@ check !(o == ByteOrder.BIG_ENDIAN || o == ByteOrder.LITTLE_ENDIAN);
    }
}
