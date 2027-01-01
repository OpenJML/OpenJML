import java.util.zip.*;
import java.util.*;
import java.io.*;

public class TestCheckedInputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        read(new ByteArrayInputStream(new byte[]{1, 2, 3}), new CRC32());
        System.out.println("DONE");
    }

    public static void read(InputStream in, Checksum c) {
        try {
            CheckedInputStream s = new CheckedInputStream(in, c);
            int b = s.read();
            byte[] a = new byte[10];
            int n = s.read(a, 0, a.length);
            long k = s.skip(3);
            Checksum d = s.getChecksum();
            s.close();
            //@ check -1 <= b <= 255 && n <= 10 && k <= 3 && d == c;
        } catch (IOException e) {
        }
    }
}
