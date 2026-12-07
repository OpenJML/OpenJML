import java.util.Properties;

public class TestProperties {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        esc();
    }

    public static void esc() {
        Properties p = new Properties();
        p.put("k", "v");
        p.put("n", Integer.valueOf(1));
        String s = p.getProperty("k", "d");
        //@ check s == (p.get("k") instanceof String ? (String)p.get("k") : "d");
        s = p.getProperty("n", "d");
        //@ check s == (p.get("n") instanceof String ? (String)p.get("n") : "d");
        s = p.getProperty("absent", null); // the default may be null
        //@ check s == (p.get("absent") instanceof String ? (String)p.get("absent") : null);
        s = p.getProperty("absent"); // the result may be null
        try {
            p.getProperty(null, "d");
            //@ check false;
        } catch (NullPointerException e) {
        }
        //@ print "DONE";
    }
}
