import java.io.*;
import java.nio.CharBuffer;

public class TestReadable {

    // read may change the state of the Readable and of the buffer, but of nothing else
    public static int read(Readable r, CharBuffer cb, int[] a) throws IOException {
        int k = a.length > 0 ? a[0] : 0;
        int n = r.read(cb);
        //@ check n >= -1;
        //@ check a.length > 0 ==> a[0] == k;
        return n;
    }

    public static void wrong_read(Readable r, CharBuffer cb) throws IOException {
        int n = r.read(cb);
        //@ check n >= 0;
    }

    public static void wrong_closed_neverThrows(Readable r, CharBuffer cb) {
        boolean thrown = false;
        try { r.read(cb); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void main(String... args) throws IOException {
        System.out.println(read(new StringReader("ab"), CharBuffer.allocate(5), new int[]{ 5 }));
        wrong_read(new StringReader(""), CharBuffer.allocate(5));
        Reader r = new StringReader("ab");
        r.close();
        wrong_closed_neverThrows(r, CharBuffer.allocate(5));
        System.out.println("END");
    }
}
