import java.nio.file.*;

public class TestFileVisitOption {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        constants();
        wrong_constants_1();
        wrong_constants_2();
        ordinals();
        wrong_ordinals_1();
        wrong_ordinals_2();
        valueOf();
        wrong_valueOf();
        System.out.println("DONE");
    }

    public static void constants() {
        FileVisitOption[] v = FileVisitOption.values();
        //@ check v.length == 1;
        //@ check v[0] == FileVisitOption.FOLLOW_LINKS;
    }

    public static void ordinals() {
        //@ check FileVisitOption.FOLLOW_LINKS.ordinal() == 0;
        //@ check FileVisitOption.FOLLOW_LINKS.ordinal() == 0;
    }

    public static void valueOf() {
        FileVisitOption e = FileVisitOption.valueOf("FOLLOW_LINKS");
        //@ check e != null;
    }

    public static void wrong_constants_1() {
        FileVisitOption[] v = FileVisitOption.values();
        //@ check v.length != 1;
    }

    public static void wrong_constants_2() {
        FileVisitOption[] v = FileVisitOption.values();
        //@ check v[0] != FileVisitOption.FOLLOW_LINKS;
    }

    public static void wrong_ordinals_1() {
        //@ check FileVisitOption.FOLLOW_LINKS.ordinal() != 0;
    }

    public static void wrong_ordinals_2() {
        //@ check FileVisitOption.FOLLOW_LINKS.ordinal() != 0;
    }

    public static void wrong_valueOf() {
        FileVisitOption e = FileVisitOption.valueOf("FOLLOW_LINKS");
        //@ check e == null;
    }
}
