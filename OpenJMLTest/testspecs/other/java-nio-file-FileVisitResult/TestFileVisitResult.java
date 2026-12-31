import java.nio.file.*;

public class TestFileVisitResult {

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
        FileVisitResult[] v = FileVisitResult.values();
        //@ check v.length == 4;
        //@ check v[0] == FileVisitResult.CONTINUE;
        //@ check v[3] == FileVisitResult.SKIP_SIBLINGS;
        //@ check FileVisitResult.CONTINUE != FileVisitResult.SKIP_SIBLINGS;
    }

    public static void ordinals() {
        //@ check FileVisitResult.CONTINUE.ordinal() == 0;
        //@ check FileVisitResult.SKIP_SIBLINGS.ordinal() == 3;
    }

    public static void valueOf() {
        FileVisitResult e = FileVisitResult.valueOf("SKIP_SIBLINGS");
        //@ check e != null;
    }

    public static void wrong_constants_1() {
        FileVisitResult[] v = FileVisitResult.values();
        //@ check v.length != 4;
    }

    public static void wrong_constants_2() {
        FileVisitResult[] v = FileVisitResult.values();
        //@ check v[0] != FileVisitResult.CONTINUE;
    }

    public static void wrong_constants_3() {
        FileVisitResult[] v = FileVisitResult.values();
        //@ check v[3] != FileVisitResult.SKIP_SIBLINGS;
    }

    public static void wrong_constants_4() {
        FileVisitResult[] v = FileVisitResult.values();
        //@ check FileVisitResult.CONTINUE == FileVisitResult.SKIP_SIBLINGS;
    }

    public static void wrong_ordinals_1() {
        //@ check FileVisitResult.CONTINUE.ordinal() != 0;
    }

    public static void wrong_ordinals_2() {
        //@ check FileVisitResult.SKIP_SIBLINGS.ordinal() != 3;
    }

    public static void wrong_valueOf() {
        FileVisitResult e = FileVisitResult.valueOf("SKIP_SIBLINGS");
        //@ check e == null;
    }
}
