import java.util.zip.*;
import java.util.*;
import java.io.*;
import java.nio.charset.*;

public class TestZipFile {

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
            ZipFile z = new ZipFile(f);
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
            ZipFile z = new ZipFile(f);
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
            new ZipFile(f, 2);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        } catch (IOException e) {
        }
    }

    public static void nullFile(/*@ nullable */ File z) {
        //@ assume z == null;
        try {
            new ZipFile(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException e) {
        }
    }

    public static void nullName(File f) {
        try {
            ZipFile z = new ZipFile(f);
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
            ZipFile a = new ZipFile(f, ZipFile.OPEN_READ);
            ZipFile b = new ZipFile(f.getPath());
            ZipFile c = new ZipFile(f, StandardCharsets.UTF_8);
            ZipFile d = new ZipFile(f.getPath(), StandardCharsets.UTF_8);
            ZipFile e = new ZipFile(f, ZipFile.OPEN_READ, StandardCharsets.UTF_8);
            //-RAC@ check a.isOpen && b.isOpen && c.isOpen && d.isOpen && e.isOpen;
        } catch (IOException e) {
        }
    }
}
