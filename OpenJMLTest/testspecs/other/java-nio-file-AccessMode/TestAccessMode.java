import java.nio.file.*;

public class TestAccessMode {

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
        System.out.println("DONE");
    }

    public static void constants() {
        AccessMode[] v = AccessMode.values();
        //@ check v.length == 3;
        //@ check v[0] == AccessMode.READ;
        //@ check v[2] == AccessMode.EXECUTE;
        //@ check AccessMode.READ != AccessMode.EXECUTE;
    }

    public static void ordinals() {
        //@ check AccessMode.READ.ordinal() == 0;
        //@ check AccessMode.EXECUTE.ordinal() == 2;
    }

    public static void valueOf() {
        AccessMode e = AccessMode.valueOf("EXECUTE");
        //@ check e != null;
    }

    public static void wrong_constants_1() {
        AccessMode[] v = AccessMode.values();
        //@ check v.length != 3;
    }

    public static void wrong_constants_2() {
        AccessMode[] v = AccessMode.values();
        //@ check v[0] != AccessMode.READ;
    }

    public static void wrong_constants_3() {
        AccessMode[] v = AccessMode.values();
        //@ check v[2] != AccessMode.EXECUTE;
    }

    public static void wrong_constants_4() {
        AccessMode[] v = AccessMode.values();
        //@ check AccessMode.READ == AccessMode.EXECUTE;
    }

    public static void wrong_ordinals_1() {
        //@ check AccessMode.READ.ordinal() != 0;
    }

    public static void wrong_ordinals_2() {
        //@ check AccessMode.EXECUTE.ordinal() != 2;
    }

    public static void wrong_valueOf() {
        AccessMode e = AccessMode.valueOf("EXECUTE");
        //@ check e == null;
    }
}
