import java.nio.file.*;

public class TestStandardCopyOption {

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
        StandardCopyOption[] v = StandardCopyOption.values();
        //@ check v.length == 3;
        //@ check v[0] == StandardCopyOption.REPLACE_EXISTING;
        //@ check v[2] == StandardCopyOption.ATOMIC_MOVE;
        //@ check StandardCopyOption.REPLACE_EXISTING != StandardCopyOption.ATOMIC_MOVE;
    }

    public static void ordinals() {
        //@ check StandardCopyOption.REPLACE_EXISTING.ordinal() == 0;
        //@ check StandardCopyOption.ATOMIC_MOVE.ordinal() == 2;
    }

    public static void valueOf() {
        StandardCopyOption e = StandardCopyOption.valueOf("ATOMIC_MOVE");
        //@ check e != null;
    }

    public static void wrong_constants_1() {
        StandardCopyOption[] v = StandardCopyOption.values();
        //@ check v.length != 3;
    }

    public static void wrong_constants_2() {
        StandardCopyOption[] v = StandardCopyOption.values();
        //@ check v[0] != StandardCopyOption.REPLACE_EXISTING;
    }

    public static void wrong_constants_3() {
        StandardCopyOption[] v = StandardCopyOption.values();
        //@ check v[2] != StandardCopyOption.ATOMIC_MOVE;
    }

    public static void wrong_constants_4() {
        StandardCopyOption[] v = StandardCopyOption.values();
        //@ check StandardCopyOption.REPLACE_EXISTING == StandardCopyOption.ATOMIC_MOVE;
    }

    public static void wrong_ordinals_1() {
        //@ check StandardCopyOption.REPLACE_EXISTING.ordinal() != 0;
    }

    public static void wrong_ordinals_2() {
        //@ check StandardCopyOption.ATOMIC_MOVE.ordinal() != 2;
    }

    public static void wrong_valueOf() {
        StandardCopyOption e = StandardCopyOption.valueOf("ATOMIC_MOVE");
        //@ check e == null;
    }
}
