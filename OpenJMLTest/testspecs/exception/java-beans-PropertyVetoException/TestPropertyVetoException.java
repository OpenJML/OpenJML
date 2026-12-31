import java.beans.*;

public class TestPropertyVetoException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_PropertyChangeEvent("m", new java.beans.PropertyChangeEvent("s", "p", "a", "b"));
        construct_String_PropertyChangeEvent(null, new java.beans.PropertyChangeEvent("s", "p", "a", "b"));
        construct_String_PropertyChangeEvent("m", null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_String_PropertyChangeEvent(/*@ nullable */ String mess, /*@ nullable */ PropertyChangeEvent evt) {
        PropertyVetoException obj = new PropertyVetoException(mess, evt);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (mess == null ? msg0 == null : mess.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getPropertyChangeEvent() == evt;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void constant() {
        Exception obj = new PropertyVetoException("abc", (PropertyChangeEvent) null);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
