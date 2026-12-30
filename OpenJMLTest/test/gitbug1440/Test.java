// Line annotations and the exceptions that a callee specifies without recommends (#1440).
// Only the lines and methods labeled 'error' are reported.
import java.io.IOException;

public class Test {

    //@ public normal_behavior
    //@   requires i >= 0 else IllegalArgumentException;
    //@ pure
    public static void reqElse(int i) { if (i < 0) throw new IllegalArgumentException(); }

    //@ public normal_behavior
    //@   requires i >= 0;
    //@ also public exceptional_behavior
    //@   requires i < 0;
    //@   signals_only IllegalArgumentException;
    //@ pure
    public static void exceptional(int i) { if (i < 0) throw new IllegalArgumentException(); }

    //@ public behavior
    //@   assignable \nothing;
    //@   signals_only IOException;
    public static void mayThrow() throws IOException { }

    //@ public normal_behavior
    //@   assignable \nothing;
    public static void normal() { }

    //@ public normal_behavior
    //@   recommends i >= 0 else IllegalArgumentException;
    //@ pure
    public static void rec(int i) { if (i < 0) throw new IllegalArgumentException(); }

    // forbid

    static void forbidReqElse(int i) {
        reqElse(i); //@ forbid IllegalArgumentException; // error
    }
    //@ requires i >= 0;
    static void forbidReqElseOK(int i) {
        reqElse(i); //@ forbid IllegalArgumentException;
    }
    static void forbidExceptional(int i) {
        exceptional(i); //@ forbid IllegalArgumentException; // error
    }
    static void forbidMayThrow() throws IOException {
        mayThrow(); //@ forbid IOException; // error
    }
    static void forbidNormal() {
        normal(); //@ forbid;
    }
    static void forbidAll(int i) {
        reqElse(i); //@ forbid; // error
    }
    static void forbidSuper(int i) {
        reqElse(i); //@ forbid RuntimeException; // error
    }
    // A method without specifications may throw any unchecked exception
    static void forbidNoSpec() {
        noSpec(); //@ forbid; // error
    }
    static void noSpec() { }
    static void forbidOther(int i) {
        reqElse(i); //@ forbid NullPointerException;
    }
    // An annotation on the call overrides the catch clause and the signals_only clause
    static void forbidCaught(int i) {
        try {
            reqElse(i); //@ forbid IllegalArgumentException; // error
        } catch (IllegalArgumentException e) { }
    }
    //@ signals_only IllegalArgumentException;
    static void forbidDeclared(int i) {
        reqElse(i); //@ forbid IllegalArgumentException; // error
    }
    static void forbidRec(int i) {
        rec(i); //@ forbid IllegalArgumentException; // error: just the precondition
    }
    static void forbidNew(int i) {
        new Made(i); //@ forbid IllegalArgumentException; // error
    }
    public static class Made {
        //@ public normal_behavior
        //@   requires i >= 0 else IllegalArgumentException;
        //@ pure
        public Made(int i) { if (i < 0) throw new IllegalArgumentException(); }
    }

    // The most specific class applies
    static void allowSpecific(int i) {
        reqElse(i); //@ allow IllegalArgumentException; forbid RuntimeException;
    }
    static void forbidSpecific(int i) {
        reqElse(i); //@ forbid IllegalArgumentException; allow RuntimeException; // error
    }
    static void conflict(int i) {
        reqElse(i); //@ allow IllegalArgumentException; forbid IllegalArgumentException; // error, and a warning
    }

    // ignore and allow

    //@ normal_behavior
    static void ignoreReqElse(int i) {
        reqElse(i); //@ ignore IllegalArgumentException;
        //@ assert i >= 0; // follows from the assumption that there is no exception
    }
    //@ normal_behavior
    static void ignoreMayThrow() throws IOException {
        mayThrow(); //@ ignore IOException;
    }
    //@ normal_behavior
    static void ignoreOther(int i) {  // error
        reqElse(i); //@ ignore NullPointerException;
    }
    //@ normal_behavior
    static void allowReqElse(int i) { // error: the caller's specification still applies
        reqElse(i); //@ allow IllegalArgumentException;
    }
    static void allowNoSpec(int i) {
        reqElse(i); //@ allow IllegalArgumentException;
    }

    // Without an annotation, nothing changes
    static void none(int i) {
        reqElse(i);
    }

    // The exceptional path of a call that is allowed to throw is still followed
    static int caught(int i) {
        try {
            reqElse(i); //@ allow IllegalArgumentException;
        } catch (IllegalArgumentException e) {
            //@ assert i < 0;
            //@ assert false; // error: reachable
        }
        return i;
    }

    // Casts

    static Test castPlain(Object o) {
        return (Test)o; // error
    }
    static Test castAllow(Object o) {
        return (Test)o; //@ allow ClassCastException;
    }
    static Test castIgnore(Object o) {
        Test t = (Test)o; //@ ignore ClassCastException;
        //@ assert o == null || o instanceof Test;
        return t;
    }
    static Test castCaught(Object o) {
        try {
            return (Test)o;
        } catch (ClassCastException e) {
            //@ assert !(o instanceof Test);
            //@ assert false; // error: reachable
            return null;
        }
    }
    //@ signals_only ClassCastException;
    static Test castDeclared(Object o) {
        return (Test)o;
    }
    static Test castForbidden(Object o) {
        try {
            return (Test)o; //@ forbid ClassCastException; // error
        } catch (ClassCastException e) {
            return null;
        }
    }
}
