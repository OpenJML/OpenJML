import org.w3c.dom.ranges.*;

public class TestRangeException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_short_String((short) 5, "m");
        construct_short_String((short) 5, null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_short_String(short code, /*@ nullable */ String message) {
        RangeException obj = new RangeException(code, message);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (message == null ? msg0 == null : message.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.code == code;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void constant() {
        RuntimeException obj = new RangeException((short) 5, "abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
