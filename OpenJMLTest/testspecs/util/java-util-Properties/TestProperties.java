import java.util.Properties;

public class TestProperties {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc();
        wrong_esc_1();
        wrong_esc_2();
        wrong_esc_3();
        wrong_esc_4();
        wrong_defaults_1();
        wrong_defaults_2();
    }

    public static void esc() {
        Properties p = new Properties();
        p.put("k", "v");
        p.put("n", Integer.valueOf(1));
        /*@ nullable */ String s = p.getProperty("k", "d");
        //@ check s == (p.get("k") instanceof String ? (String)p.get("k") : "d");
        s = p.getProperty("n", "d"); // a non-String value is ignored
        //@ check s == (p.get("n") instanceof String ? (String)p.get("n") : "d");
        s = p.getProperty("absent", null); // the default may be null
        //@ check s == (p.get("absent") instanceof String ? (String)p.get("absent") : null);
        s = p.getProperty("absent"); // the result may be null
        //@ check s == (p.get("absent") instanceof String ? (String)p.get("absent") : null);

        Properties q = new Properties(p); // a missing value is looked up in the defaults
        s = q.getProperty("k");
        //@ check s == (q.get("k") instanceof String ? (String)q.get("k") : p.getProperty("k"));
        s = q.getProperty("k", "d");
        //@ check s == (q.getProperty("k") != null ? q.getProperty("k") : "d");

        try {
            p.getProperty(null, "d");
            //@ check false;
        } catch (NullPointerException e) {
        }
        try {
            p.getProperty(null);
            //@ check false;
        } catch (NullPointerException e) {
        }
        //@ print "DONE";
    }

    public static void wrong_esc_1() {
        Properties p = new Properties();
        p.put("k", "v");
        p.put("n", Integer.valueOf(1));
        /*@ nullable */ String s = p.getProperty("k", "d");
        //@ check !(s == (p.get("k") instanceof String ? (String)p.get("k") : "d"));
    }

    public static void wrong_esc_2() {
        Properties p = new Properties();
        p.put("k", "v");
        p.put("n", Integer.valueOf(1));
        /*@ nullable */ String s = p.getProperty("k", "d");
        s = p.getProperty("n", "d"); // a non-String value is ignored
        //@ check !(s == (p.get("n") instanceof String ? (String)p.get("n") : "d"));
    }

    public static void wrong_esc_3() {
        Properties p = new Properties();
        p.put("k", "v");
        p.put("n", Integer.valueOf(1));
        /*@ nullable */ String s = p.getProperty("k", "d");
        s = p.getProperty("n", "d"); // a non-String value is ignored
        s = p.getProperty("absent", null); // the default may be null
        //@ check !(s == (p.get("absent") instanceof String ? (String)p.get("absent") : null));
    }

    public static void wrong_esc_4() {
        Properties p = new Properties();
        p.put("k", "v");
        p.put("n", Integer.valueOf(1));
        /*@ nullable */ String s = p.getProperty("k", "d");
        s = p.getProperty("n", "d"); // a non-String value is ignored
        s = p.getProperty("absent", null); // the default may be null
        s = p.getProperty("absent"); // the result may be null
        //@ check !(s == (p.get("absent") instanceof String ? (String)p.get("absent") : null));
    }

    // a separate method, since proving all the wrong checks of esc() in one method times out
    public static void wrong_defaults_1() {
        Properties p = new Properties();
        p.put("k", "v");
        Properties q = new Properties(p); // a missing value is looked up in the defaults
        /*@ nullable */ String s = q.getProperty("k");
        //@ check !(s == (q.get("k") instanceof String ? (String)q.get("k") : p.getProperty("k")));
    }

    public static void wrong_defaults_2() {
        Properties p = new Properties();
        p.put("k", "v");
        Properties q = new Properties(p); // a missing value is looked up in the defaults
        /*@ nullable */ String s = q.getProperty("k");
        s = q.getProperty("k", "d");
        //@ check !(s == (q.getProperty("k") != null ? q.getProperty("k") : "d"));
    }
}
