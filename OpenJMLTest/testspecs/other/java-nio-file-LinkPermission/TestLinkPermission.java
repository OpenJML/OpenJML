import java.nio.file.*;

public class TestLinkPermission {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct();
        System.out.println("DONE");
    }

    public static void construct() {
        LinkPermission p = new LinkPermission("hard"), q = new LinkPermission("symbolic", null);
        //@ check p != q;
    }

    public static void wrong_construct() {
        LinkPermission p = new LinkPermission("hard"), q = new LinkPermission("symbolic", null);
        //@ check p == q;
    }
}
