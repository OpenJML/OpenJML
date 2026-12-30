import java.nio.file.*;

public class TestLinkOption {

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
        options();
        wrong_options();
        System.out.println("DONE");
    }

    public static void constants() {
        LinkOption[] v = LinkOption.values();
        //@ check v.length == 1;
        //@ check v[0] == LinkOption.NOFOLLOW_LINKS;
    }

    public static void ordinals() {
        //@ check LinkOption.NOFOLLOW_LINKS.ordinal() == 0;
        //@ check LinkOption.NOFOLLOW_LINKS.ordinal() == 0;
    }

    public static void valueOf() {
        LinkOption e = LinkOption.valueOf("NOFOLLOW_LINKS");
        //@ check e != null;
    }

    public static void options() {
        OpenOption o = LinkOption.NOFOLLOW_LINKS;
        CopyOption c = LinkOption.NOFOLLOW_LINKS;
        //@ check o == c;
    }

    public static void wrong_constants_1() {
        LinkOption[] v = LinkOption.values();
        //@ check v.length != 1;
    }

    public static void wrong_constants_2() {
        LinkOption[] v = LinkOption.values();
        //@ check v[0] != LinkOption.NOFOLLOW_LINKS;
    }

    public static void wrong_ordinals_1() {
        //@ check LinkOption.NOFOLLOW_LINKS.ordinal() != 0;
    }

    public static void wrong_ordinals_2() {
        //@ check LinkOption.NOFOLLOW_LINKS.ordinal() != 0;
    }

    public static void wrong_valueOf() {
        LinkOption e = LinkOption.valueOf("NOFOLLOW_LINKS");
        //@ check e == null;
    }

    public static void wrong_options() {
        OpenOption o = LinkOption.NOFOLLOW_LINKS;
        CopyOption c = LinkOption.NOFOLLOW_LINKS;
        //@ check o != c;
    }
}
