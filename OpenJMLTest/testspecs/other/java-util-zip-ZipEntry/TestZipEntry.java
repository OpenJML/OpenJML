import java.util.zip.*;
import java.util.*;
import java.nio.file.attribute.FileTime;
import java.time.*;

public class TestZipEntry {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create("x");
        nullName(null);
        nullEntry(null);
        copy(new ZipEntry("q"));
        sizes();
        comment();
        times(LocalDateTime.of(2020, 1, 1, 1, 1), FileTime.fromMillis(100000000000L));
        cloned();
        badSize();
        badCrc();
        badMethod();
        badExtra();
        nullTime(null);
        nullTimeLocal(null);
        System.out.println("DONE");
    }

    public static void create(String s) {
        //@ assume s.length() < 100;
        ZipEntry z = new ZipEntry(s);
        String a = z.getName();
        long n = z.getSize();
        long k = z.getCompressedSize();
        long c = z.getCrc();
        int m = z.getMethod();
        //@ check a == s && n == -1 && k == -1 && c == -1 && m == -1;
    }

    public static void nullName(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            new ZipEntry(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullEntry(/*@ nullable */ ZipEntry s) {
        //@ assume s == null;
        try {
            new ZipEntry(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void copy(ZipEntry e) {
        ZipEntry z = new ZipEntry(e);
        String a = z.getName();
        String b = e.getName();
        //@ check a == b;
    }

    public static void sizes() {
        ZipEntry z = new ZipEntry("a");
        z.setSize(10);
        z.setCompressedSize(5);
        z.setCrc(7);
        z.setMethod(ZipEntry.STORED);
        long a = z.getSize();
        long b = z.getCompressedSize();
        long c = z.getCrc();
        int m = z.getMethod();
        //@ check a == 10 && b == 5 && c == 7 && m == 0;
    }

    public static void comment() {
        ZipEntry z = new ZipEntry("a");
        z.setComment("c");
        z.setExtra(null);
        /*@ nullable */ String s = z.getComment();
        byte /*@ nullable */ [] x = z.getExtra();
        z.setComment(null);
        /*@ nullable */ String u = z.getComment();
        //@ check s == "c" && x == null && u == null;
    }

    public static void times(LocalDateTime d, FileTime f) {
        ZipEntry z = new ZipEntry("a");
        z.setTime(100000000000L);
        z.setTimeLocal(d);
        ZipEntry a = z.setLastModifiedTime(f);
        ZipEntry b = z.setLastAccessTime(f);
        ZipEntry c = z.setCreationTime(f);
        long n = z.getSize();
        z.getTime();
        z.getTimeLocal();
        z.getLastModifiedTime();
        z.getLastAccessTime();
        z.getCreationTime();
        //@ check a == z && b == z && c == z && n == -1;
    }

    public static void cloned() {
        ZipEntry z = new ZipEntry("a");
        z.setSize(4);
        ZipEntry c = (ZipEntry)z.clone();
        long n = c.getSize();
        String s = z.toString();
        boolean d = z.isDirectory();
        int h = z.hashCode();
        //@ check c != z && n == 4;
    }

    public static void badSize() {
        ZipEntry z = new ZipEntry("a");
        try {
            z.setSize(-1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badCrc() {
        ZipEntry z = new ZipEntry("a");
        try {
            z.setCrc(-1);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badMethod() {
        ZipEntry z = new ZipEntry("a");
        try {
            z.setMethod(3);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badExtra() {
        ZipEntry z = new ZipEntry("a");
        try {
            z.setExtra(new byte[65536]);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullTime(/*@ nullable */ FileTime f) {
        //@ assume f == null;
        ZipEntry z = new ZipEntry("a");
        try {
            z.setLastModifiedTime(f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullTimeLocal(/*@ nullable */ LocalDateTime f) {
        //@ assume f == null;
        ZipEntry z = new ZipEntry("a");
        try {
            z.setTimeLocal(f);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
