import java.util.zip.*;
import java.util.*;
import java.io.*;
import java.nio.charset.*;

public class TestZipInputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        entries(zip());
        charset(zip());
        transfer(zip(), new ByteArrayOutputStream());
        closed(zip());
        nullStream(null);
        nullCharset(null, zip());
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc
    static InputStream zip() {
        try {
            ByteArrayOutputStream b = new ByteArrayOutputStream();
            ZipOutputStream s = new ZipOutputStream(b);
            s.putNextEntry(new ZipEntry("a"));
            s.write(new byte[]{1, 2, 3});
            s.closeEntry();
            s.close();
            return new ByteArrayInputStream(b.toByteArray());
        } catch (IOException e) {
            throw new RuntimeException(e);
        }
    }

    public static void entries(InputStream in) {
        try {
            ZipInputStream s = new ZipInputStream(in);
            /*@ nullable */ ZipEntry z = s.getNextEntry();
            int b = s.read();
            int n = s.available();
            s.closeEntry();
            //-RAC@ check s.isOpen;
            s.close();
            //@ check -1 <= b && n >= 0;
        } catch (IOException e) {
        }
    }

    public static void charset(InputStream in) {
        try {
            ZipInputStream s = new ZipInputStream(in, StandardCharsets.UTF_8);
            s.getNextEntry();
            byte[] a = s.readNBytes(2);
            long k = s.skip(1);
            byte[] b = s.readAllBytes();
            int n = s.readNBytes(new byte[3], 0, 3);
            //@ check a.length <= 2 && k <= 1 && n <= 3;
        } catch (IOException e) {
        }
    }

    public static void transfer(InputStream in, OutputStream out) {
        try {
            ZipInputStream s = new ZipInputStream(in);
            s.getNextEntry();
            long n = s.transferTo(out);
            //@ check n >= 0;
        } catch (IOException e) {
        }
    }

    public static void closed(InputStream in) {
        try {
            ZipInputStream s = new ZipInputStream(in);
            s.close();
            s.read();
            //@ unreachable;
        } catch (IOException e) {
        }
    }

    public static void nullStream(/*@ nullable */ InputStream z) {
        //@ assume z == null;
        try {
            new ZipInputStream(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullCharset(/*@ nullable */ Charset z, InputStream in) {
        //@ assume z == null;
        try {
            new ZipInputStream(in, z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
