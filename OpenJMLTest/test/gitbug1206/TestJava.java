// System.setProperty: NullPointerException for a null key or value, IllegalArgumentException for an empty key,
// otherwise the property is set (#1206)
public class TestJava {

    public void set() {
        String k = "gitbug1206";
        String v = "value";
        System.setProperty(k, v);
        //@ check System.getProperty(k) == v;
    }

    public void nullValue() {
        try {
            System.setProperty("gitbug1206", null);
            //@ check false;
        } catch (NullPointerException e) {
        }
    }

    public void nullKey() {
        try {
            System.setProperty(null, "value");
            //@ check false;
        } catch (NullPointerException e) {
        }
    }

    public void emptyKey() {
        try {
            System.setProperty("", "value");
            //@ check false;
        } catch (IllegalArgumentException e) {
        }
    }

    public void emptyKeyNullValue() {
        try {
            System.setProperty("", null);
            //@ check false;
        } catch (IllegalArgumentException e) {
        }
    }
}
