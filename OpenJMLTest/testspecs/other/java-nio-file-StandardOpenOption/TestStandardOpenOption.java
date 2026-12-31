import java.nio.file.*;

public class TestStandardOpenOption {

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
        StandardOpenOption[] v = StandardOpenOption.values();
        //@ check v.length == 10;
        //@ check v[0] == StandardOpenOption.READ;
        //@ check v[9] == StandardOpenOption.DSYNC;
        //@ check StandardOpenOption.READ != StandardOpenOption.DSYNC;
    }

    public static void ordinals() {
        //@ check StandardOpenOption.READ.ordinal() == 0;
        //@ check StandardOpenOption.DSYNC.ordinal() == 9;
    }

    public static void valueOf() {
        StandardOpenOption e = StandardOpenOption.valueOf("DSYNC");
        //@ check e != null;
    }

    public static void wrong_constants_1() {
        StandardOpenOption[] v = StandardOpenOption.values();
        //@ check v.length != 10;
    }

    public static void wrong_constants_2() {
        StandardOpenOption[] v = StandardOpenOption.values();
        //@ check v[0] != StandardOpenOption.READ;
    }

    public static void wrong_constants_3() {
        StandardOpenOption[] v = StandardOpenOption.values();
        //@ check v[9] != StandardOpenOption.DSYNC;
    }

    public static void wrong_constants_4() {
        StandardOpenOption[] v = StandardOpenOption.values();
        //@ check StandardOpenOption.READ == StandardOpenOption.DSYNC;
    }

    public static void wrong_ordinals_1() {
        //@ check StandardOpenOption.READ.ordinal() != 0;
    }

    public static void wrong_ordinals_2() {
        //@ check StandardOpenOption.DSYNC.ordinal() != 9;
    }

    public static void wrong_valueOf() {
        StandardOpenOption e = StandardOpenOption.valueOf("DSYNC");
        //@ check e == null;
    }
}
