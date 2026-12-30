// getMessage() may be overridden to compute the message: each call then returns a fresh String, and the message
// follows the fields it is computed from
import java.io.InvalidClassException;
import java.io.WriteAbortedException;
import java.rmi.RemoteException;
import java.rmi.server.ServerCloneException;
import java.util.IllegalFormatPrecisionException;
import java.util.MissingFormatWidthException;

public class M {
    public void wrong_sameObject() {
        IllegalFormatPrecisionException e = new IllegalFormatPrecisionException(5);
        String m1 = e.getMessage();
        String m2 = e.getMessage();
        //@ check m1 == m2; // ERROR
    }

    public void wrong_sameObjectThrowable() {
        Throwable e = new WriteAbortedException("a", new Exception("b"));
        /*@ nullable */ String m1 = e.getMessage();
        /*@ nullable */ String m2 = e.getMessage();
        //@ check m1 == m2; // ERROR
    }

    public void sameChars() {
        IllegalFormatPrecisionException e = new IllegalFormatPrecisionException(5);
        String m1 = e.getMessage();
        String m2 = e.getMessage();
        //@ check m1.chars == m2.chars;
    }

    public void wrong_classname() {
        InvalidClassException e = new InvalidClassException("A", "r");
        /*@ nullable */ String m1 = e.getMessage();
        e.classname = "B";
        /*@ nullable */ String m2 = e.getMessage();
        //@ check m1 != null && m2 != null ==> m1.chars == m2.chars; // ERROR
    }

    public void wrong_classnameNull() {
        InvalidClassException e = new InvalidClassException("A", (String)null);
        /*@ nullable */ String m1 = e.getMessage();
        e.classname = null;
        /*@ nullable */ String m2 = e.getMessage();
        //@ check (m1 == null) == (m2 == null); // ERROR
    }

    public void wrong_classnameLocalized() {
        InvalidClassException e = new InvalidClassException("A", "r");
        /*@ nullable */ String m1 = e.getLocalizedMessage();
        e.classname = "B";
        /*@ nullable */ String m2 = e.getLocalizedMessage();
        //@ check m1 != null && m2 != null ==> m1.chars == m2.chars; // ERROR
    }

    public void wrong_classnameLocalizedNull() {
        InvalidClassException e = new InvalidClassException("A", (String)null);
        /*@ nullable */ String m1 = e.getLocalizedMessage();
        e.classname = null;
        /*@ nullable */ String m2 = e.getLocalizedMessage();
        //@ check (m1 == null) == (m2 == null); // ERROR
    }

    @SuppressWarnings("deprecation")
    public void wrong_writeAborted() {
        WriteAbortedException e = new WriteAbortedException("a", new Exception("b"));
        /*@ nullable */ String m1 = e.getMessage();
        e.detail = null;
        /*@ nullable */ String m2 = e.getMessage();
        //@ check m1 != null && m2 != null ==> m1.chars == m2.chars; // ERROR
    }

    public void wrong_remote(RemoteException e) {
        /*@ nullable */ String m1 = e.getMessage();
        e.detail = new Exception("b");
        /*@ nullable */ String m2 = e.getMessage();
        //@ check m1 != null && m2 != null ==> m1.chars == m2.chars; // ERROR
    }

    // getCause() returns detail
    public void wrong_remoteCause(RemoteException e, Throwable c) {
        /*@ nullable */ Throwable c1 = e.getCause();
        e.detail = c;
        /*@ nullable */ Throwable c2 = e.getCause();
        //@ check c1 == c2; // ERROR
    }

    public void wrong_serverClone(ServerCloneException e) {
        /*@ nullable */ String m1 = e.getMessage();
        e.detail = new Exception("b");
        /*@ nullable */ String m2 = e.getMessage();
        //@ check m1 != null && m2 != null ==> m1.chars == m2.chars; // ERROR
    }

    // The message is the specifier given to the constructor
    public void formatWidth() {
        MissingFormatWidthException e = new MissingFormatWidthException("%d");
        String m = e.getMessage();
        //@ check m.chars == "%d".chars;
    }

    public void wrong_formatWidth() {
        MissingFormatWidthException e = new MissingFormatWidthException("%d");
        String m = e.getMessage();
        //@ check m.chars != "%d".chars; // ERROR
    }
}
