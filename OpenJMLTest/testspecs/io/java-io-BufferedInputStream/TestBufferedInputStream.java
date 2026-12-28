import java.io.*;

public class TestBufferedInputStream {

    public static int[] open(File f) throws IOException {
        BufferedInputStream s = new BufferedInputStream(new FileInputStream(f), 10);
        //-RAC@ check s.isOpen;
        int b = s.read();
        //@ check -1 <= b <= 255;
        int n = s.read(new byte[2], 0, 2);
        //@ check -1 <= n <= 2;
        s.close();
        //-RAC@ check !s.isOpen;
        return new int[]{ b, n };
    }

    public static void badSize() throws IOException {
        boolean thrown = false;
        try { new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }), 0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_read() throws IOException {
        ByteArrayInputStream in = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        BufferedInputStream s = new BufferedInputStream(in);
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_readArray() throws IOException {
        ByteArrayInputStream in = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        BufferedInputStream s = new BufferedInputStream(in);
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2]); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_readAll() throws IOException {
        ByteArrayInputStream in = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        BufferedInputStream s = new BufferedInputStream(in);
        s.close();
        boolean thrown = false;
        try { s.readAllBytes(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_skip() throws IOException {
        ByteArrayInputStream in = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        BufferedInputStream s = new BufferedInputStream(in);
        s.close();
        boolean thrown = false;
        try { s.skip(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_available() throws IOException {
        ByteArrayInputStream in = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        BufferedInputStream s = new BufferedInputStream(in);
        s.close();
        boolean thrown = false;
        try { s.available(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_reset() throws IOException {
        ByteArrayInputStream in = new ByteArrayInputStream(new byte[]{ 1, 2, 3 });
        BufferedInputStream s = new BufferedInputStream(in);
        s.close();
        boolean thrown = false;
        try { s.reset(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closesUnderlying(File f) throws IOException {
        FileInputStream in = new FileInputStream(f);
        BufferedInputStream s = new BufferedInputStream(in);
        s.close();
        //-RAC@ check !in.isOpen;
        boolean thrown = false;
        try { in.read(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closedRead() throws IOException {
        BufferedInputStream s = new BufferedInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3 }));
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_underlying(File f) throws IOException {
        FileInputStream in = new FileInputStream(f);
        BufferedInputStream s = new BufferedInputStream(in);
        s.close();
        boolean thrown = false;
        try { in.read(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void main(String... args) throws IOException {
        File f = File.createTempFile("TestBufferedInputStream", null);
        f.deleteOnExit();
        try (FileOutputStream w = new FileOutputStream(f)) { w.write(200); w.write(1); w.write(2); }
        System.out.println(java.util.Arrays.toString(open(f)));
        badSize();
        closed_read();
        closed_readArray();
        closed_readAll();
        closed_skip();
        closed_available();
        closed_reset();
        closesUnderlying(f);
        wrong_closedRead();
        wrong_underlying(f);
        System.out.println("END");
    }
}
