import java.util.Properties;

// RAC of calls to methods specified by model programs, including System.getProperty (#1206)
public class A {
    //@ public normal_behavior
    //@   ensures \result == 3;
    //@ pure
    public static int get3() { return 3; }

    //@ public normal_behavior
    //@ { return get3(); }
    //@ pure
    public static int get0() { return 3; }

    public static void main(String[] args) {
        System.out.println("get0 " + get0());
        System.out.println("java.version " + (System.getProperty("java.version") != null));
        Properties p = new Properties();
        p.setProperty("a", "b");
        System.out.println("getProperty " + p.getProperty("a", "d") + " " + p.getProperty("x", "d"));
    }
}
