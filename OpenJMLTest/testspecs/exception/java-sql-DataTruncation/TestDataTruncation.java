import java.sql.*;

public class TestDataTruncation {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_int_boolean_boolean_int_int(5, true, true, 5, 5);
        construct_int_boolean_boolean_int_int_Throwable(5, true, true, 5, 5, new RuntimeException("c"));
        construct_int_boolean_boolean_int_int_Throwable(5, true, true, 5, 5, null);
        System.out.println("DONE");
    }

    public static void construct_int_boolean_boolean_int_int(int index, boolean parameter, boolean read, int dataSize, int transferSize) {
        DataTruncation obj = new DataTruncation(index, parameter, read, dataSize, transferSize);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("Data truncation");
        //@ check obj.getCause() == null;
        //@ check (read ? "01004" : "22001").equals(obj.getSQLState());
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        //@ check obj.getIndex() == index;
        //@ check obj.getParameter() == parameter;
        //@ check obj.getRead() == read;
        //@ check obj.getDataSize() == dataSize;
        //@ check obj.getTransferSize() == transferSize;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_int_boolean_boolean_int_int_Throwable(int index, boolean parameter, boolean read, int dataSize, int transferSize, /*@ nullable */ Throwable cause) {
        DataTruncation obj = new DataTruncation(index, parameter, read, dataSize, transferSize, cause);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("Data truncation");
        //@ check obj.getCause() == cause;
        //@ check (read ? "01004" : "22001").equals(obj.getSQLState());
        //@ check obj.getErrorCode() == 0;
        //@ check obj.getNextException() == null;
        //@ check obj.getIndex() == index;
        //@ check obj.getParameter() == parameter;
        //@ check obj.getRead() == read;
        //@ check obj.getDataSize() == dataSize;
        //@ check obj.getTransferSize() == transferSize;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown && obj.getCause() == cause;
    }
}
