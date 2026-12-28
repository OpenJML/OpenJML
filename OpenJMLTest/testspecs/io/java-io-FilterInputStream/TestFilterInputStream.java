import java.io.*;

public class TestFilterInputStream {

    static class Filter extends FilterInputStream {
        //-RAC@ public normal_behavior
        //-RAC@   requires in.isOpen;
        //-RAC@   ensures isOpen & this.in == in & throwsIfClosed == in.throwsIfClosed;
        //@ pure
        public Filter(InputStream in) { super(in); }
    }

    //-RAC@ requires in.isOpen;
    public static int open(FileInputStream in) throws IOException {
        Filter s = new Filter(in);
        int b = s.read();
        //@ check -1 <= b <= 255;
        s.close();
        //-RAC@ check !s.isOpen & !in.isOpen;
        return b;
    }

    //-RAC@ requires in.isOpen;
    public static void closed(FileInputStream in) throws IOException {
        Filter s = new Filter(in);
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    //-RAC@ requires in.isOpen;
    public static void wrong_closed(FileInputStream in) throws IOException {
        Filter s = new Filter(in);
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static int closedBytes() throws IOException {
        Filter s = new Filter(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        int b = s.read();
        //@ check -1 <= b <= 255;
        return b;
    }

    public static void wrong_closedBytes() throws IOException {
        Filter s = new Filter(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        int b = s.read();
        //@ check b == -1;
    }

    public static void main(String... args) throws IOException {
        File f = File.createTempFile("TestFilterInputStream", null);
        f.deleteOnExit();
        try (FileOutputStream w = new FileOutputStream(f)) { w.write(200); w.write(1); w.write(2); }
        System.out.println(open(new FileInputStream(f)));
        closed(new FileInputStream(f));
        wrong_closed(new FileInputStream(f));
        System.out.println(closedBytes());
        wrong_closedBytes();
        System.out.println("END");
    }
}
