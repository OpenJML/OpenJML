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

    public static void main(String... args) throws IOException {
        File f = File.createTempFile("TestFileInputStream", null);
        f.deleteOnExit();
        try (FileOutputStream out = new FileOutputStream(f)) {
            for (int i = 0; i < 9; i++) out.write(200 + i);
        }
        System.out.println(java.util.Arrays.toString(reads(f)));
        wrong_read(f);
        wrong_readRange(f);
        System.out.println("END");
    }
}
