import java.util.*;
import java.nio.ByteBuffer;

public class TestBase64 {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        encode();
        encodeSymbolic(new byte[]{1, 2, 3, 4, 5});
        unpadded();
        encodeString();
        encodeInto();
        encodeSmall();
        mime(new byte[]{1, 2, 3, 4, 5});
        badSeparator();
        nullSeparator(null);
        encodeNull(null);
        decodeNull(null);
        decode(new byte[]{65, 65, 65, 65});
        decodeString("AAAA");
        wrapNull(null);
        System.out.println("DONE");
    }

    public static void encode() {
        byte[] b = Base64.getEncoder().encode(new byte[]{1, 2, 3, 4});
        //@ check b.length == 8;
    }

    public static void encodeSymbolic(byte[] a) {
        //@ assume a.length < 1000;
        byte[] b = Base64.getUrlEncoder().encode(a);
        //@ check b != a && b.length >= a.length;
    }

    public static void unpadded() {
        byte[] b = Base64.getEncoder().withoutPadding().encode(new byte[]{1, 2, 3, 4});
        //@ check b.length == 6;
    }

    public static void encodeString() {
        String s = Base64.getEncoder().encodeToString(new byte[]{1, 2, 3});
        //@ check s.length() == 4;
    }

    public static void encodeInto() {
        byte[] d = new byte[10];
        int n = Base64.getEncoder().encode(new byte[]{1, 2, 3}, d);
        //@ check n == 4;
    }

    public static void encodeSmall() {
        byte[] d = new byte[3];
        try {
            Base64.getEncoder().encode(new byte[]{1, 2, 3}, d);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void mime(byte[] a) {
        //@ assume a.length < 1000;
        byte[] b = Base64.getMimeEncoder().encode(a);
        //@ check b.length >= a.length;
    }

    public static void badSeparator() {
        byte[] s = {'a'};
        try {
            Base64.getMimeEncoder(8, s);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullSeparator(byte /*@ nullable */ [] s) {
        //@ assume s == null;
        try {
            Base64.getMimeEncoder(8, s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void encodeNull(byte /*@ nullable */ [] a) {
        //@ assume a == null;
        try {
            Base64.getEncoder().encode(a);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void decodeNull(byte /*@ nullable */ [] a) {
        //@ assume a == null;
        try {
            Base64.getDecoder().decode(a);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void decode(byte[] a) {
        try {
            byte[] b = Base64.getDecoder().decode(a);
            //@ check b != a && b.length <= a.length;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void decodeString(String s) {
        try {
            byte[] b = Base64.getDecoder().decode(s);
            //@ check b.length <= s.length();
        } catch (IllegalArgumentException e) {
        }
    }

    public static void wrapNull(/*@ nullable */ java.io.OutputStream s) {
        //@ assume s == null;
        try {
            Base64.getEncoder().wrap(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
