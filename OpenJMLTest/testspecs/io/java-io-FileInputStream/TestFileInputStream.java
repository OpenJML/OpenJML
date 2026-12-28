import java.io.*;

public class TestFileInputStream {

    public static int[] reads(File f) throws IOException {
        FileInputStream in = new FileInputStream(f.getPath());
        int b = in.read();
        //@ check -1 <= b <= 255;
        byte[] d = new byte[3];
        int n = in.read(d);
        //@ check -1 <= n <= 3;
        int k = in.read(d, 1, 2);
        //@ check -1 <= k <= 2;
        byte[] r = in.readAllBytes();
        //@ check r != null;
        in.close();
        //-RAC@ check !in.isOpen;
        return new int[]{ b, n, k, r.length };
    }

    public static void wrong_read(File f) throws IOException {
        FileInputStream in = new FileInputStream(f.getPath());
        int n = in.read(new byte[3]);
        //@ check n > 3;
        in.close();
    }

    public static void wrong_readRange(File f) throws IOException {
        FileInputStream in = new FileInputStream(f.getPath());
        int k = in.read(new byte[3], 0, 3);
        //@ check k > 3;
        in.close();
    }

    public static void closed_read(FileInputStream s) throws IOException {
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_readArray(FileInputStream s) throws IOException {
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2]); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_readAll(FileInputStream s) throws IOException {
        s.close();
        boolean thrown = false;
        try { s.readAllBytes(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_skip(FileInputStream s) throws IOException {
        s.close();
        boolean thrown = false;
        try { s.skip(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_available(FileInputStream s) throws IOException {
        s.close();
        boolean thrown = false;
        try { s.available(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed(FileInputStream s) throws IOException {
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void main(String... args) throws IOException {
        File f = File.createTempFile("TestFileInputStream", null);
        f.deleteOnExit();
        try (FileOutputStream out = new FileOutputStream(f)) {
            for (int i = 0; i < 9; i++) out.write(200 + i);
        }
        System.out.println(java.util.Arrays.toString(reads(f)));
        wrong_read(f);
        wrong_readRange(f);
        closed_read(new FileInputStream(f));
        closed_readArray(new FileInputStream(f));
        closed_readAll(new FileInputStream(f));
        closed_skip(new FileInputStream(f));
        closed_available(new FileInputStream(f));
        wrong_closed(new FileInputStream(f));
        System.out.println("END");
    }
}
