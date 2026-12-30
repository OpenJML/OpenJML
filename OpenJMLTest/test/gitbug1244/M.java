// getMessage() may be overridden to compute the message: each call then returns a fresh String, and the message
// follows the fields it is computed from
import java.io.InvalidClassException;
import java.io.WriteAbortedException;
import java.rmi.RemoteException;
import java.rmi.server.ServerCloneException;
import java.util.IllegalFormatPrecisionException;
import java.util.MissingFormatWidthException;
import javax.naming.NamingException;
import org.xml.sax.SAXException;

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

    // SAXException.getMessage() falls back to the message of the cause
    //@ requires !e._causeSet & e != c;
    public void wrong_initCause(SAXException e, Exception c) {
        /*@ nullable */ String m1 = e.getMessage();
        e.initCause(c);
        /*@ nullable */ String m2 = e.getMessage();
        //@ check (m1 == null) == (m2 == null); // ERROR
    }

    //@ requires !e._causeSet & e != c;
    public void wrong_initCauseLocalized(Throwable e, Exception c) {
        /*@ nullable */ String m1 = e.getLocalizedMessage();
        e.initCause(c);
        /*@ nullable */ String m2 = e.getLocalizedMessage();
        //@ check (m1 == null) == (m2 == null); // ERROR
    }

    // Throwable itself does not use the cause in the message
    public void initCause(Exception c) {
        Throwable e = new Throwable("a");
        e.initCause(c);
        //@ check e.getCause() == c;
        /*@ nullable */ String m = e.getMessage();
        //@ check m != null && m.chars == "a".chars;
        /*@ nullable */ String lm = e.getLocalizedMessage();
        //@ check lm != null && lm.chars == "a".chars;
    }

    public void wrong_initCauseSame(Exception c) {
        Throwable e = new Throwable("a");
        e.initCause(c);
        /*@ nullable */ String m = e.getMessage();
        //@ check m == null; // ERROR
    }

    // An overriding toString() may add to the class name even if there is no message
    //@ requires !e._hasLocalizedMessage;
    public void wrong_toString(NamingException e) {
        String s = e.toString();
        //@ check s.chars == e.getClass().getName().chars; // ERROR
    }

    public void toStringThrowable() {
        Throwable e = new Throwable();
        String s = e.toString();
        //@ check s.chars == e.getClass().getName().chars;
    }

    public void wrong_toStringThrowable() {
        Throwable e = new Throwable("a");
        String s = e.toString();
        //@ check s.chars == e.getClass().getName().chars; // ERROR
    }
}
