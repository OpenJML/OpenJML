import java.util.jar.*;
import java.util.*;
import java.io.*;
import java.util.zip.*;

public class TestJarInputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        entries(zip());
        nullStream(null);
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
            JarInputStream s = new JarInputStream(in);
            JarInputStream u = new JarInputStream(new ByteArrayInputStream(new byte[0]), false);
            /*@ nullable */ Manifest m = s.getManifest();
            /*@ nullable */ JarEntry j = s.getNextJarEntry();
            byte[] b = new byte[3];
            int n = s.read(b, 0, 3);
            /*@ nullable */ ZipEntry z = s.getNextEntry();
            //-RAC@ check s.isOpen;
            //@ check n <= 3;
        } catch (IOException e) {
        }
    }

    public static void nullStream(/*@ nullable */ InputStream z) {
        //@ assume z == null;
        try {
            new JarInputStream(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException e) {
        }
    }
}
