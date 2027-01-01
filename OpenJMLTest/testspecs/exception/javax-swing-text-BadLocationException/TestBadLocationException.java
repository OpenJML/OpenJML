import javax.swing.text.*;

public class TestBadLocationException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_int("m", 5);
        construct_String_int(null, 5);
        constant();
        System.out.println("DONE");
    }

    public static void construct_String_int(/*@ nullable */ String s, int offs) {
        BadLocationException obj = new BadLocationException(s, offs);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (s == null ? msg0 == null : s.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.offsetRequested() == offs;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void constant() {
        Exception obj = new BadLocationException("abc", 5);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
