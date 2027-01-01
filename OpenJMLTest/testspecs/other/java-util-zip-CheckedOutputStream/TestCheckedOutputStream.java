import java.util.zip.*;
import java.util.*;
import java.io.*;

public class TestCheckedOutputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        write(new ByteArrayOutputStream(), new CRC32());
        System.out.println("DONE");
    }

    public static void write(OutputStream out, Checksum c) {
        try {
            CheckedOutputStream s = new CheckedOutputStream(out, c);
            s.write(1);
            s.write(new byte[3], 1, 2);
            s.flush();
            Checksum d = s.getChecksum();
            s.close();
            //@ check d == c;
        } catch (IOException e) {
        }
    }
}
