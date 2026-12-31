import org.ietf.jgss.*;

public class TestGSSException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_int(5);
        construct_int_int_String(5, 5, "m");
        construct_int_int_String(5, 5, null);
        codes(5);
        codes(0);
        codes(23);
        constants();
        minor("n");
        System.out.println("DONE");
    }

    public static void construct_int(int majorCode) {
        GSSException obj = new GSSException(majorCode);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg0 != null;
        //@ check obj.getMajor() == (GSSException.BAD_BINDINGS <= majorCode <= GSSException.GAP_TOKEN ? majorCode : GSSException.FAILURE);
        //@ check obj.getMinor() == 0;
        //@ check obj.getMinorString() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_int_int_String(int majorCode, int minorCode, /*@ nullable */ String minorString) {
        GSSException obj = new GSSException(majorCode, minorCode, minorString);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check msg0 != null;
        //@ check obj.getMajor() == (GSSException.BAD_BINDINGS <= majorCode <= GSSException.GAP_TOKEN ? majorCode : GSSException.FAILURE);
        //@ check obj.getMinor() == minorCode;
        //@ check obj.getMinorString() == minorString;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void codes(int c) {
        GSSException e = new GSSException(c);
        //@ check 1 <= c <= 22 ==> e.getMajor() == c;
        //@ check !(1 <= c <= 22) ==> e.getMajor() == GSSException.FAILURE;
        String s = e.getMajorString();
        //@ check s != null;
        s = e.toString();
        //@ check s != null;
    }

    public static void constants() {
        GSSException e = new GSSException(GSSException.GAP_TOKEN, 7, "n");
        //@ check e.getMajor() == 22 && e.getMinor() == 7;
        e = new GSSException(GSSException.BAD_BINDINGS);
        //@ check e.getMajor() == 1 && e.getMinor() == 0;
    }

    public static void minor(String n) {
        GSSException e = new GSSException(GSSException.BAD_NAME);
        e.setMinor(8, n);
        //@ check e.getMajor() == 3 && e.getMinor() == 8 && e.getMinorString() == n;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
        e.setMinor(0, null);
        //@ check e.getMinor() == 0 && e.getMinorString() == null;
    }
}
