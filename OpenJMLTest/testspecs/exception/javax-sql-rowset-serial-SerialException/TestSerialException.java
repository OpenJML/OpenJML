import javax.sql.rowset.serial.*;

public class TestSerialException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String("m");
        construct_String(null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        SerialException obj = new SerialException();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        //@ check obj.getSQLState() == null;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_String(/*@ nullable */ String msg) {
        SerialException obj = new SerialException(msg);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (msg == null ? msg0 == null : msg.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getSQLState() == null;
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void constant() {
        java.sql.SQLException obj = new SerialException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
