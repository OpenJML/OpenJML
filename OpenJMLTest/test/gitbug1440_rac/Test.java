// As gitbug1440, at runtime: only the calls labeled 'error' are reported
public class Test {

    //@ public normal_behavior
    //@   requires i >= 0 else IllegalArgumentException;
    //@ pure
    public static void reqElse(int i) { if (i < 0) throw new IllegalArgumentException(); }

    //@ public normal_behavior
    //@   recommends i >= 0 else IllegalArgumentException;
    //@ pure
    public static void rec(int i) { if (i < 0) throw new IllegalArgumentException(); }

    static void none(int i) {
        reqElse(i);
    }
    static void forbid(int i) {
        reqElse(i); //@ forbid IllegalArgumentException;
    }
    static void forbidOther(int i) {
        reqElse(i); //@ forbid NullPointerException;
    }
    static void allowSpecific(int i) {
        reqElse(i); //@ allow IllegalArgumentException; forbid RuntimeException;
    }
    static void ignore(int i) {
        reqElse(i); //@ ignore IllegalArgumentException;
    }
    static void forbidRec(int i) {
        rec(i); //@ forbid IllegalArgumentException;
    }
    static void forbidParse(String s) {
        Integer.parseInt(s); //@ forbid NumberFormatException;
    }
    static Test cast(Object o) {
        return (Test)o;
    }
    static Test castAllow(Object o) {
        return (Test)o; //@ allow ClassCastException;
    }
    static /*@ nullable */ Test castCaught(Object o) {
        try { return (Test)o; } catch (ClassCastException e) { System.out.println("caught"); return null; }
    }

    static void run(String name, Runnable r) {
        System.out.println(name);
        try { r.run(); } catch (RuntimeException e) { System.out.println("thrown: " + e.getClass().getName()); }
    }

    public static void main(String... args) {
        run("none", () -> none(-1));
        run("forbid: error", () -> forbid(-1));
        run("forbid, no exception", () -> forbid(1));
        run("forbidOther", () -> forbidOther(-1));
        run("allowSpecific", () -> allowSpecific(-1));
        run("ignore", () -> ignore(-1));
        run("forbidRec: one error", () -> forbidRec(-1));
        run("forbidParse: error", () -> forbidParse("x"));
        run("cast: error if Java checks are on", () -> cast("x"));
        run("castAllow", () -> castAllow("x"));
        run("castCaught", () -> castCaught("x"));
        System.out.println("END");
    }
}
