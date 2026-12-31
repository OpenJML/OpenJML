import java.util.*;
import java.io.*;

public class TestFormatter {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        make(new StringBuilder());
        format(new Formatter());
        formatNull(new Formatter());
        outClosed();
        localeClosed();
        toStringClosed();
        flushClosed();
        formatClosed();
        closeTwice();
        streamNull(null);
        printNull(null);
        System.out.println("DONE");
    }

    public static void make(StringBuilder b) {
        Formatter f = new Formatter(b);
        Appendable a = f.out();
        //-RAC@ check a == b;
        Formatter g = new Formatter();
        Appendable c = g.out();
        //@ check c != null && c != b;
    }

    public static void format(Formatter f) {
        //-RAC@ assume f.isOpen;
        try {
            Formatter g = f.format("%d", 5);
            //@ check g == f;
            String s = f.toString();
            //@ check s != null;
        } catch (RuntimeException e) {
        }
    }

    public static void formatNull(Formatter f) {
        //-RAC@ assume f.isOpen;
        try {
            f.format(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void outClosed() {
        Formatter f = new Formatter();
        f.close();
        try {
            f.out();
            //@ unreachable;
        } catch (FormatterClosedException e) {
        }
    }

    public static void localeClosed() {
        Formatter f = new Formatter();
        f.close();
        try {
            f.locale();
            //@ unreachable;
        } catch (FormatterClosedException e) {
        }
    }

    public static void toStringClosed() {
        Formatter f = new Formatter();
        f.close();
        try {
            f.toString();
            //@ unreachable;
        } catch (FormatterClosedException e) {
        }
    }

    public static void flushClosed() {
        Formatter f = new Formatter();
        f.close();
        try {
            f.flush();
            //@ unreachable;
        } catch (FormatterClosedException e) {
        }
    }

    public static void formatClosed() {
        Formatter f = new Formatter();
        f.close();
        try {
            f.format("a");
            //@ unreachable;
        } catch (FormatterClosedException e) {
        }
    }

    public static void closeTwice() {
        Formatter f = new Formatter(Locale.ROOT);
        f.flush();
        f.close();
        f.close();
        boolean b = f.ioException() == null;
    }

    public static void streamNull(/*@ nullable */ OutputStream s) {
        //@ assume s == null;
        try {
            new Formatter(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void printNull(/*@ nullable */ PrintStream s) {
        //@ assume s == null;
        try {
            new Formatter(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
