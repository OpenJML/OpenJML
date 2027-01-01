import java.util.jar.*;
import java.util.*;
import java.io.*;
import java.nio.charset.*;
import java.util.zip.*;

public class TestJarFile {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        entries(file());
        closed(file());
        badMode(file());
        nullFile(null);
        nullName(file());
        open(file());
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc
    static File file() {
        try {
            File f = File.createTempFile("jml", ".jar");
            f.deleteOnExit();
            ZipOutputStream s = new ZipOutputStream(new FileOutputStream(f));
            s.putNextEntry(new ZipEntry("a"));
            s.write(new byte[]{1, 2, 3});
            s.closeEntry();
            s.close();
            return f;
        } catch (IOException e) {
            throw new RuntimeException(e);
        }
    }

    public static void entries(File f) {
        try {
            JarFile z = new JarFile(f);
            /*@ nullable */ ZipEntry e = z.getEntry("a");
            if (e != null) {
                /*@ nullable */ InputStream s = z.getInputStream(e);
            }
            int n = z.size();
            String q = z.getName();
            Object a = z.entries();
            Object b = z.stream();
            /*@ nullable */ String c = z.getComment();
            //-RAC@ check z.isOpen;
            z.close();
            //@ check n >= 0 && a != b;
        } catch (IOException e) {
        }
    }

    public static void closed(File f) {
        try {
            JarFile z = new JarFile(f);
            z.close();
            try {
                z.size();
                //@ unreachable;
            } catch (IllegalStateException e) {
            }
        } catch (IOException e) {
        }
    }

    public static void badMode(File f) {
        try {
            new JarFile(f, true, 2);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        } catch (IOException e) {
        }
    }

    public static void nullFile(/*@ nullable */ File z) {
        //@ assume z == null;
        try {
            new JarFile(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException e) {
        }
    }

    public static void nullName(File f) {
        try {
            JarFile z = new JarFile(f);
            try {
                /*@ nullable */ String s = null;
                z.getEntry(s);
                //@ unreachable;
            } catch (NullPointerException e) {
            }
        } catch (IOException e) {
        }
    }

    public static void open(File f) {
        try {
            JarFile a = new JarFile(f, false);
            JarFile b = new JarFile(f.getPath());
            JarFile c = new JarFile(f.getPath(), true);
            JarFile d = new JarFile(f, true, 1);
            JarFile e = new JarFile(f, true, 1, JarFile.runtimeVersion());
            Object v = JarFile.baseVersion();
            Object w = e.getVersion();
            boolean m = e.isMultiRelease();
            /*@ nullable */ Manifest q = e.getManifest();
            /*@ nullable */ JarEntry j = e.getJarEntry("a");
            Object s = e.versionedStream();
            //-RAC@ check a.isOpen && e.isOpen;
        } catch (IOException e) {
        }
    }
}
