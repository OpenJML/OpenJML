import javax.swing.event.TreeExpansionEvent;
import javax.swing.tree.*;

public class TestExpandVetoException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_TreeExpansionEvent(new javax.swing.event.TreeExpansionEvent("s", new javax.swing.tree.TreePath("p")));
        construct_TreeExpansionEvent(null);
        construct_TreeExpansionEvent_String(new javax.swing.event.TreeExpansionEvent("s", new javax.swing.tree.TreePath("p")), "m");
        construct_TreeExpansionEvent_String(null, "m");
        construct_TreeExpansionEvent_String(new javax.swing.event.TreeExpansionEvent("s", new javax.swing.tree.TreePath("p")), null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_TreeExpansionEvent(/*@ nullable */ TreeExpansionEvent event) {
        ExpandVetoException obj = new ExpandVetoException(event);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        //-RAC@ check obj.event == event;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_TreeExpansionEvent_String(/*@ nullable */ TreeExpansionEvent event, /*@ nullable */ String message) {
        ExpandVetoException obj = new ExpandVetoException(event, message);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (message == null ? msg0 == null : message.equals(msg0));
        //@ check obj.getCause() == null;
        //-RAC@ check obj.event == event;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void constant() {
        Exception obj = new ExpandVetoException((TreeExpansionEvent) null, "abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
