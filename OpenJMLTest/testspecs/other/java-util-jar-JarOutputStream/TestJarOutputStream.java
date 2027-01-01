import java.util.jar.*;
import java.util.*;
import java.io.*;
import java.util.zip.*;

public class TestJarOutputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        entries(new ByteArrayOutputStream(), new Manifest());
        plain(new ByteArrayOutputStream());
        nullManifest(new ByteArrayOutputStream(), null);
        System.out.println("DONE");
    }

    public static void entries(OutputStream out, Manifest m) {
        try {
            JarOutputStream s = new JarOutputStream(out, m);
            s.putNextEntry(new ZipEntry("a"));
            s.write(new byte[]{1, 2}, 0, 2);
            s.closeEntry();
            //-RAC@ check s.isOpen;
            s.close();
            //-RAC@ check !s.isOpen && !out.isOpen;
        } catch (IOException e) {
        }
    }

    public static void plain(OutputStream out) {
        try {
            JarOutputStream s = new JarOutputStream(out);
            //-RAC@ check s.isOpen;
        } catch (IOException e) {
        }
    }

    public static void nullManifest(OutputStream out, /*@ nullable */ Manifest z) {
        //@ assume z == null;
        try {
            new JarOutputStream(out, z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException e) {
        }
    }
}
