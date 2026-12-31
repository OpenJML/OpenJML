import java.awt.datatransfer.*;

public class TestUnsupportedFlavorException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_DataFlavor(java.awt.datatransfer.DataFlavor.stringFlavor);
        construct_DataFlavor(null);
        System.out.println("DONE");
    }

    public static void construct_DataFlavor(/*@ nullable */ DataFlavor flavor) {
        UnsupportedFlavorException obj = new UnsupportedFlavorException(flavor);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == null;
        //@ check flavor == null ==> msg0 == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }
}
