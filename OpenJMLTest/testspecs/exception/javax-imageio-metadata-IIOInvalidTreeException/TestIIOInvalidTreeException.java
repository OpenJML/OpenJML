import javax.imageio.metadata.*;
import org.w3c.dom.Node;

public class TestIIOInvalidTreeException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_Node("m", null);
        construct_String_Node(null, null);
        construct_String_Throwable_Node("m", new RuntimeException("c"), null);
        construct_String_Throwable_Node(null, new RuntimeException("c"), null);
        construct_String_Throwable_Node("m", null, null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_String_Node(/*@ nullable */ String message, /*@ nullable */ Node offendingNode) {
        IIOInvalidTreeException obj = new IIOInvalidTreeException(message, offendingNode);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (message == null ? msg0 == null : message.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getOffendingNode() == offendingNode;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String_Throwable_Node(/*@ nullable */ String message, /*@ nullable */ Throwable cause, /*@ nullable */ Node offendingNode) {
        IIOInvalidTreeException obj = new IIOInvalidTreeException(message, cause, offendingNode);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (message == null ? msg0 == null : message.equals(msg0));
        //@ check obj.getCause() == cause;
        //@ check obj.getOffendingNode() == offendingNode;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }

    public static void constant() {
        javax.imageio.IIOException obj = new IIOInvalidTreeException("abc", (Node) null);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
