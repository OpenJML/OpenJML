import java.util.*;

public class TestListResourceBundle {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        get(new Bundle(), "a");
        getNull(new Bundle());
        missing(new Bundle());
        System.out.println("DONE");
    }

    static class Bundle extends ListResourceBundle {
        protected Object[][] getContents() {
            return new Object[][]{ {"a", "x"} };
        }
    }

    public static void get(ListResourceBundle b, String k) {
        /*@ nullable */ Object o = b.handleGetObject(k);
        Enumeration<String> e = b.getKeys();
        //@ check e != null;
    }

    public static void getNull(ListResourceBundle b) {
        try {
            b.handleGetObject(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void missing(ListResourceBundle b) {
        boolean c = b.containsKey("zz");
        try {
            Object o = b.getObject("zz");
            //@ check c;
        } catch (MissingResourceException e) {
            //@ check !c;
        }
    }
}
