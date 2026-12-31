import java.io.*;

public class TestFilterWriter {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        open();
        wrong_open_1();
        wrong_open_2();
        close();
        wrong_close_1();
        wrong_close_2();
        System.out.println("DONE");
    }

    static class Sub extends FilterWriter {
        //@ public normal_behavior
        //-RAC@   ensures isOpen & this.out == out & throwsIfClosed == out.throwsIfClosed;
        //@ pure
        public Sub(Writer out) { super(out); }
    }

    public static void open() throws IOException {
        FilterWriter w = new Sub(new StringWriter());
        //-RAC@ check w.isOpen;
        w.write('a');
        w.write(new char[2], 0, 2);
        w.write("abc", 1, 2);
        w.flush();
        //-RAC@ check w.isOpen;
    }

    public static void close() throws IOException {
        Writer u = new StringWriter();
        FilterWriter w = new Sub(u);
        w.close();
        //-RAC@ check !w.isOpen;
        //-RAC@ check !u.isOpen;
    }

    public static void wrong_open_1() throws IOException {
        FilterWriter w = new Sub(new StringWriter());
        //-RAC@ check !w.isOpen;
    }

    public static void wrong_open_2() throws IOException {
        FilterWriter w = new Sub(new StringWriter());
        w.write('a');
        w.write(new char[2], 0, 2);
        w.write("abc", 1, 2);
        w.flush();
        //-RAC@ check !w.isOpen;
    }

    public static void wrong_close_1() throws IOException {
        Writer u = new StringWriter();
        FilterWriter w = new Sub(u);
        w.close();
        //-RAC@ check w.isOpen;
    }

    public static void wrong_close_2() throws IOException {
        Writer u = new StringWriter();
        FilterWriter w = new Sub(u);
        w.close();
        //-RAC@ check u.isOpen;
    }
}
