import java.io.*;

public class TestConsole {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        use(System.console());
        wrong_use_1(System.console());
        wrong_use_2(System.console());
        wrong_use_3(System.console());
        System.out.println("DONE");
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() {
        read(null);
        wrong_read(null);
    }

    public static void use(/*@ nullable */ Console c) {
        if (c == null) return;
        PrintWriter w = c.writer();
        Reader r = c.reader();
        //@ check w == c.writer() & r == c.reader();
        Console d = c.format("a%n");
        //@ check d == c;
        d = c.printf("b%n");
        //@ check d == c;
        c.flush();
    }

    public static void wrong_use_1(/*@ nullable */ Console c) {
        if (c == null) return;
        PrintWriter w = c.writer();
        Reader r = c.reader();
        //@ check !(w == c.writer() & r == c.reader());
    }

    public static void wrong_use_2(/*@ nullable */ Console c) {
        if (c == null) return;
        PrintWriter w = c.writer();
        Reader r = c.reader();
        Console d = c.format("a%n");
        //@ check d != c;
    }

    public static void wrong_use_3(/*@ nullable */ Console c) {
        if (c == null) return;
        PrintWriter w = c.writer();
        Reader r = c.reader();
        Console d = c.format("a%n");
        d = c.printf("b%n");
        //@ check d != c;
    }

    public static void read(Console c) {
        /*@ nullable */ String s = c.readLine();
        s = c.readLine("a%s", "b");
        char /*@ nullable */ [] p = c.readPassword();
        p = c.readPassword("a%s", "b");
        java.nio.charset.Charset k = c.charset();
        //@ check k == c.charset();
    }

    public static void wrong_read(Console c) {
        /*@ nullable */ String s = c.readLine();
        s = c.readLine("a%s", "b");
        char /*@ nullable */ [] p = c.readPassword();
        p = c.readPassword("a%s", "b");
        java.nio.charset.Charset k = c.charset();
        //@ check k != c.charset();
    }
}
