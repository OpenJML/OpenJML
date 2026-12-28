import java.io.*;

public class TestPrintStream {

    public static void open() {
        PrintStream p = new PrintStream(new ByteArrayOutputStream());
        p.print(1); p.println(true);
        //-RAC@ check p.isOpen & p.endsInNewLine;
        boolean e = p.checkError();
        //-RAC@ check e == p.error;
        p.flush();
        //-RAC@ check p.isOpen;
    }

    public static void text() {
        PrintStream p = new PrintStream(new ByteArrayOutputStream());
        p.print("ab");
        //-RAC@ check p.outputText == "ab".chars;
    }

    public static void chained() {
        PrintStream p = new PrintStream(new ByteArrayOutputStream());
        PrintStream q = p.printf("a");
        //@ check q == p;
    }

    public static void closed() {
        PrintStream p = new PrintStream(new ByteArrayOutputStream());
        p.close();
        p.close();
        //-RAC@ check !p.isOpen;
        p.print("a");
        p.println(1);
        p.write(1);
        PrintStream q = p.printf("a");
        p.flush();
        boolean e = p.checkError();
        //@ check e & q == p;
        //-RAC@ check !p.isOpen;
        //-RAC@ check p.outputText.isEmpty();
    }

    public static void wrong_closedError() {
        PrintStream p = new PrintStream(new ByteArrayOutputStream());
        p.close();
        p.print("a");
        boolean e = p.checkError();
        //@ check !e;
    }

    public static void wrong_closedIsOpen() {
        PrintStream p = new PrintStream(new ByteArrayOutputStream());
        p.close();
        p.print("a");
        //-RAC@ check p.isOpen;
    }

    //-RAC@ requires out.isOpen;
    public static void closesUnderlying(FileOutputStream out) throws IOException {
        PrintStream p = new PrintStream(out);
        p.close();
        boolean thrown = false;
        try { out.write(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    //-RAC@ requires out.isOpen;
    public static void wrong_underlying(FileOutputStream out) throws IOException {
        PrintStream p = new PrintStream(out);
        p.close();
        boolean thrown = false;
        try { out.write(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void main(String... args) throws IOException {
        open(); text(); chained(); closed();
        wrong_closedError(); wrong_closedIsOpen();
        File f = File.createTempFile("TestPrintStream", null);
        f.deleteOnExit();
        closesUnderlying(new FileOutputStream(f)); wrong_underlying(new FileOutputStream(f));
        System.out.println("END");
    }
}
