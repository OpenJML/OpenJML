import java.util.*;

public class TestResourceBundle {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        getString(new Bundle(), "a");
        missing(new Bundle(), "zz");
        missingString(new Bundle(), "zz");
        getObjectNull(new Bundle());
        getStringNull(new Bundle());
        containsKeyNull(new Bundle());
        keys(new Bundle());
        find();
        findNull();
        findNullLocale(null);
        clearNull();
        control(ResourceBundle.Control.getControl(ResourceBundle.Control.FORMAT_DEFAULT));
        controlNull();
        formatsNull(ResourceBundle.Control.getControl(ResourceBundle.Control.FORMAT_DEFAULT));
        nameNull(ResourceBundle.Control.getControl(ResourceBundle.Control.FORMAT_DEFAULT));
        suffixNull(ResourceBundle.Control.getControl(ResourceBundle.Control.FORMAT_DEFAULT));
        timeNull(ResourceBundle.Control.getControl(ResourceBundle.Control.FORMAT_DEFAULT));
        System.out.println("DONE");
    }

    static class Bundle extends ListResourceBundle {
        protected Object[][] getContents() {
            return new Object[][]{ {"a", "x"} };
        }
    }

    public static void getString(ResourceBundle b, String k) {
        //@ assume b.containsKey(k) && b.getObject(k) instanceof String;
        String s = b.getString(k);
        Object o = b.getObject(k);
        //@ check s == o;
    }

    public static void missing(ResourceBundle b, String k) {
        //@ assume !b.containsKey(k);
        try {
            b.getObject(k);
            //@ unreachable;
        } catch (MissingResourceException e) {
        }
    }

    public static void missingString(ResourceBundle b, String k) {
        //@ assume !b.containsKey(k);
        try {
            b.getString(k);
            //@ unreachable;
        } catch (MissingResourceException e) {
        }
    }

    public static void getObjectNull(ResourceBundle b) {
        try {
            b.getObject(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void getStringNull(ResourceBundle b) {
        try {
            b.getString(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void containsKeyNull(ResourceBundle b) {
        try {
            b.containsKey(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void keys(ResourceBundle b) {
        Set<String> s = b.keySet();
        Set<String> r = b.keySet();
        Enumeration<String> e = b.getKeys();
        /*@ nullable */ Locale l = b.getLocale();
        /*@ nullable */ String n = b.getBaseBundleName();
        //@ check s != r && e != null;
    }

    public static void find() {
        try {
            ResourceBundle b = ResourceBundle.getBundle("no.such.bundle");
            //@ check b != null;
        } catch (MissingResourceException e) {
        }
        ResourceBundle.clearCache();
    }

    public static void findNull() {
        try {
            ResourceBundle.getBundle(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void findNullLocale(/*@ nullable */ Locale l) {
        //@ assume l == null;
        try {
            ResourceBundle.getBundle("a", l);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void clearNull() {
        try {
            ResourceBundle.clearCache(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void control(ResourceBundle.Control c) {
        long l = c.getTimeToLive("a", Locale.ROOT);
        String r = c.toResourceName("a.b", "properties");
        List<String> f = c.getFormats("a");
        //@ check l >= -2 && r.length() == 14 && f != null;
    }

    public static void controlNull() {
        try {
            ResourceBundle.Control.getControl(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void formatsNull(ResourceBundle.Control c) {
        try {
            c.getFormats(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nameNull(ResourceBundle.Control c) {
        try {
            c.toBundleName("a", null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void suffixNull(ResourceBundle.Control c) {
        try {
            c.toResourceName("a", null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void timeNull(ResourceBundle.Control c) {
        try {
            c.getTimeToLive(null, Locale.ROOT);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
