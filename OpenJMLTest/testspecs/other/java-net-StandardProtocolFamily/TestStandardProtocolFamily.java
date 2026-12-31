import java.net.*;

public class TestStandardProtocolFamily {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        constants();
        wrong_constants_1();
        wrong_constants_2();
        wrong_constants_3();
        wrong_constants_4();
        ordinals();
        wrong_ordinals_1();
        wrong_ordinals_2();
        valueOf();
        wrong_valueOf();
        name();
        wrong_name();
        System.out.println("DONE");
    }

    public static void constants() {
        StandardProtocolFamily[] v = StandardProtocolFamily.values();
        //@ check v.length == 3;
        //@ check v[0] == StandardProtocolFamily.INET;
        //@ check v[2] == StandardProtocolFamily.UNIX;
        //@ check StandardProtocolFamily.INET != StandardProtocolFamily.UNIX;
    }

    public static void ordinals() {
        //@ check StandardProtocolFamily.INET.ordinal() == 0;
        //@ check StandardProtocolFamily.UNIX.ordinal() == 2;
    }

    public static void valueOf() {
        StandardProtocolFamily e = StandardProtocolFamily.valueOf("UNIX");
        //@ check e != null;
    }

    public static void name() {
        ProtocolFamily f = StandardProtocolFamily.INET;
        String s = f.name();
        //@ check s != null;
    }

    public static void wrong_constants_1() {
        StandardProtocolFamily[] v = StandardProtocolFamily.values();
        //@ check v.length != 3;
    }

    public static void wrong_constants_2() {
        StandardProtocolFamily[] v = StandardProtocolFamily.values();
        //@ check v[0] != StandardProtocolFamily.INET;
    }

    public static void wrong_constants_3() {
        StandardProtocolFamily[] v = StandardProtocolFamily.values();
        //@ check v[2] != StandardProtocolFamily.UNIX;
    }

    public static void wrong_constants_4() {
        StandardProtocolFamily[] v = StandardProtocolFamily.values();
        //@ check StandardProtocolFamily.INET == StandardProtocolFamily.UNIX;
    }

    public static void wrong_ordinals_1() {
        //@ check StandardProtocolFamily.INET.ordinal() != 0;
    }

    public static void wrong_ordinals_2() {
        //@ check StandardProtocolFamily.UNIX.ordinal() != 2;
    }

    public static void wrong_valueOf() {
        StandardProtocolFamily e = StandardProtocolFamily.valueOf("UNIX");
        //@ check e == null;
    }

    public static void wrong_name() {
        ProtocolFamily f = StandardProtocolFamily.INET;
        String s = f.name();
        //@ check s == null;
    }
}
