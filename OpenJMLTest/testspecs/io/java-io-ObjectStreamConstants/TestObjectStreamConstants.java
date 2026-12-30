import java.io.*;

public class TestObjectStreamConstants {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        values();
        wrong_values_1();
        wrong_values_2();
        wrong_values_3();
        System.out.println("DONE");
    }

    public static void values() {
        short m = ObjectStreamConstants.STREAM_MAGIC;
        //@ check m == -21267;
        byte n = ObjectStreamConstants.TC_NULL, r = ObjectStreamConstants.TC_REFERENCE;
        //@ check r == n + 1;
        int v = ObjectStreamConstants.PROTOCOL_VERSION_2;
        //@ check v == 2;
    }

    public static void wrong_values_1() {
        short m = ObjectStreamConstants.STREAM_MAGIC;
        //@ check m != -21267;
    }

    public static void wrong_values_2() {
        byte n = ObjectStreamConstants.TC_NULL, r = ObjectStreamConstants.TC_REFERENCE;
        //@ check !(r == n + 1);
    }

    public static void wrong_values_3() {
        int v = ObjectStreamConstants.PROTOCOL_VERSION_2;
        //@ check v != 2;
    }
}
