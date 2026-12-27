import java.util.Properties;

@org.jmlspecs.annotation.NullableByDefault
public class TestSystem {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc();
        wrong_esc_1();
        wrong_esc_2();
        wrong_esc_3();
        properties();
        wrong_properties_1();
        wrong_properties_2();
        wrong_properties_3();
        wrong_properties_4();
        wrong_properties_5();
        badKeys();
        wrong_badKeys();
        allProperties();
        wrong_allProperties_1();
        wrong_allProperties_2();
        wrong_allProperties_3();
        System.out.println("DONE");
    }

    public static void esc() {
        String s = System.lineSeparator();
        //@ check s != null;
        //@ check s == System.lineSeparator();
        //@ check System.out != null && System.err != null && System.in != null;
        System.out.print("");
    }

    // getProperty and setProperty (#1206)
    public static void properties() {
        String k = "TestSystem.key";
        String v = "value";
        String w = "other";
        System.setProperty(k, v);
        //@ check System.getProperty(k) == v;
        //@ check System.getProperty(k, "default") == v;
        String old = System.setProperty(k, w);
        //@ check old == v;
        //@ check System.getProperty(k) == w;
        //@ check System.getProperty(k) == System.getProperties().getProperty(k);
    }

    // A null key or value throws NullPointerException, an empty key IllegalArgumentException (#1206)
    public static void badKeys() {
        try {
            System.getProperty(null);
            //@ check false;
        } catch (NullPointerException e) {
        }
        try {
            System.getProperty("");
            //@ check false;
        } catch (IllegalArgumentException e) {
        }
        try {
            System.getProperty(null, "default");
            //@ check false;
        } catch (NullPointerException e) {
        }
        try {
            System.getProperty("", "default");
            //@ check false;
        } catch (IllegalArgumentException e) {
        }
        try {
            System.setProperty(null, "value");
            //@ check false;
        } catch (NullPointerException e) {
        }
        try {
            System.setProperty("", "value");
            //@ check false;
        } catch (IllegalArgumentException e) {
        }
        try {
            System.setProperty("TestSystem.key", null);
            //@ check false;
        } catch (NullPointerException e) {
        }
    }

    // getProperties and setProperties; the original properties are restored
    public static void allProperties() {
        Properties saved = System.getProperties();
        //@ check saved != null && saved == System.getProperties();
        Properties p = new Properties();
        System.setProperties(p);
        //@ check System.getProperties() == p;
        System.setProperties(saved);
        //@ check System.getProperties() == saved;
    }

    public static void wrong_esc_1() {
        String s = System.lineSeparator();
        //@ check s == null;
    }

    public static void wrong_esc_2() {
        String s = System.lineSeparator();
        //@ check s != System.lineSeparator();
    }

    public static void wrong_esc_3() {
        String s = System.lineSeparator();
        //@ check !(System.out != null && System.err != null && System.in != null);
    }

    public static void wrong_properties_1() {
        String k = "TestSystem.key";
        String v = "value";
        System.setProperty(k, v);
        //@ check System.getProperty(k) != v;
    }

    public static void wrong_properties_2() {
        String k = "TestSystem.key";
        String v = "value";
        System.setProperty(k, v);
        //@ check !(System.getProperty(k, "default") == v);
    }

    public static void wrong_properties_3() {
        String k = "TestSystem.key";
        String v = "value";
        String w = "other";
        System.setProperty(k, v);
        String old = System.setProperty(k, w);
        //@ check old != v;
    }

    public static void wrong_properties_4() {
        String k = "TestSystem.key";
        String v = "value";
        String w = "other";
        System.setProperty(k, v);
        String old = System.setProperty(k, w);
        //@ check System.getProperty(k) != w;
    }

    public static void wrong_properties_5() {
        String k = "TestSystem.key";
        String v = "value";
        String w = "other";
        System.setProperty(k, v);
        String old = System.setProperty(k, w);
        //@ check System.getProperty(k) != System.getProperties().getProperty(k);
    }

    public static void wrong_badKeys() {
        try {
            System.getProperty(null);
            //@ check false;
        } catch (NullPointerException e) {
        }
        try {
            System.getProperty("");
            //@ check false;
        } catch (IllegalArgumentException e) {
        }
        try {
            System.getProperty(null, "default");
            //@ check false;
        } catch (NullPointerException e) {
        }
        try {
            System.getProperty("", "default");
            //@ check false;
        } catch (IllegalArgumentException e) {
        }
        try {
            System.setProperty(null, "value");
            //@ check false;
        } catch (NullPointerException e) {
        }
        try {
            System.setProperty("", "value");
            //@ check false;
        } catch (IllegalArgumentException e) {
        }
        try {
            System.setProperty("TestSystem.key", null);
            //@ check false;
        } catch (NullPointerException e) {
        }
    }

    public static void wrong_allProperties_1() {
        Properties saved = System.getProperties();
        //@ check !(saved != null && saved == System.getProperties());
    }

    public static void wrong_allProperties_2() {
        Properties saved = System.getProperties();
        Properties p = new Properties();
        System.setProperties(p);
        //@ check System.getProperties() != p;
    }

    public static void wrong_allProperties_3() {
        Properties saved = System.getProperties();
        Properties p = new Properties();
        System.setProperties(p);
        System.setProperties(saved);
        //@ check System.getProperties() != saved;
    }
}
