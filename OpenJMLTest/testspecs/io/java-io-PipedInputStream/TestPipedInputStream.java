import java.io.*;

public class TestPipedInputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        connect(new PipedOutputStream());
        wrong_connect_1(new PipedOutputStream());
        wrong_connect_2(new PipedOutputStream());
        connectLater(new PipedInputStream(), new PipedOutputStream());
        wrong_connectLater(new PipedInputStream(), new PipedOutputStream());
        badSize();
        wrong_badSize();
        sized(new PipedOutputStream());
        wrong_sized(new PipedOutputStream());
        badSizeOf(new PipedOutputStream());
        wrong_badSizeOf(new PipedOutputStream());
        receive(new PipedOutputStream());
        wrong_receive(new PipedOutputStream());
        transfer(new PipedOutputStream());
        System.out.println("DONE");
    }

    static class MyInput extends PipedInputStream {
        public MyInput(PipedOutputStream s) throws IOException { super(s, 8); }
        //@ public behavior
        //@   assignable objectState;
        //@   signals_only IOException;
        public void accept(int b) throws IOException { receive(b); }
    }

    public static void connect(PipedOutputStream b) throws IOException {
        PipedInputStream a = new PipedInputStream(b);
        //-RAC@ check a.isOpen;
        a.close();
        //-RAC@ check !a.isOpen;
    }

    public static void connectLater(PipedInputStream a, PipedOutputStream b) throws IOException {
        //-RAC@ assume a.isOpen;
        a.connect(b);
        //-RAC@ check a.isOpen;
    }

    public static void badSize() throws IOException {
        boolean thrown = false;
        try { new PipedInputStream(0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_connect_1(PipedOutputStream b) throws IOException {
        PipedInputStream a = new PipedInputStream(b);
        //-RAC@ check !a.isOpen;
    }

    public static void wrong_connect_2(PipedOutputStream b) throws IOException {
        PipedInputStream a = new PipedInputStream(b);
        a.close();
        //-RAC@ check a.isOpen;
    }

    public static void wrong_connectLater(PipedInputStream a, PipedOutputStream b) throws IOException {
        //-RAC@ assume a.isOpen;
        a.connect(b);
        //-RAC@ check !a.isOpen;
    }

    public static void wrong_badSize() throws IOException {
        boolean thrown = false;
        try { new PipedInputStream(0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void sized(PipedOutputStream b) throws IOException {
        PipedInputStream a = new PipedInputStream(b, 8);
        //-RAC@ check a.isOpen;
        a.close();
    }

    public static void badSizeOf(PipedOutputStream b) throws IOException {
        boolean thrown = false;
        try { new PipedInputStream(b, 0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void receive(PipedOutputStream b) throws IOException {
        MyInput a = new MyInput(b);
        a.accept(7);
        //@ check a != null;
    }

    public static void wrong_sized(PipedOutputStream b) throws IOException {
        PipedInputStream a = new PipedInputStream(b, 8);
        //-RAC@ check !a.isOpen;
        a.close();
    }

    public static void wrong_badSizeOf(PipedOutputStream b) throws IOException {
        boolean thrown = false;
        try { new PipedInputStream(b, 0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_receive(PipedOutputStream b) throws IOException {
        MyInput a = new MyInput(b);
        a.accept(7);
        //@ check a == null;
    }

    public static void transfer(PipedOutputStream o) throws IOException {
        PipedInputStream i = new PipedInputStream(o);
        byte[] b = new byte[4];
        o.write(b, 0, 3);
        o.write(5);
        o.flush();
        int a = i.available();
        int c = i.read();
        int n = i.read(b, 1, 2);
        //@ check a >= 0 & -1 <= c <= 255 & -1 <= n <= 2;
    }
}
