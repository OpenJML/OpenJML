import java.util.zip.*;
import java.util.*;
import java.io.*;
import java.nio.charset.*;

public class TestZipOutputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        entries(new ByteArrayOutputStream());
        settings(new ByteArrayOutputStream());
        badMethod(new ByteArrayOutputStream());
        badLevel(new ByteArrayOutputStream());
        nullEntry(new ByteArrayOutputStream(), null);
        nullCharset(new ByteArrayOutputStream(), null);
        nullStream(null);
        System.out.println("DONE");
    }

    public static void entries(OutputStream out) {
        try {
            ZipOutputStream s = new ZipOutputStream(out);
            s.putNextEntry(new ZipEntry("a"));
            s.write(new byte[]{1, 2}, 0, 2);
            s.closeEntry();
            //-RAC@ check s.isOpen;
        } catch (IOException e) {
        }
    }

    public static void settings(OutputStream out) {
        try {
            ZipOutputStream s = new ZipOutputStream(out);
            s.setComment("c");
            s.setLevel(5);
            s.setMethod(ZipOutputStream.DEFLATED);
            //-RAC@ check s.isOpen;
            s.close();
            //-RAC@ check !s.isOpen && !out.isOpen;
        } catch (IOException e) {
        }
    }

    public static void badMethod(OutputStream out) {
        ZipOutputStream s = new ZipOutputStream(out, StandardCharsets.UTF_8);
        try {
            s.setMethod(5);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void badLevel(OutputStream out) {
        ZipOutputStream s = new ZipOutputStream(out, StandardCharsets.UTF_8);
        try {
            s.setLevel(10);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullEntry(OutputStream out, /*@ nullable */ ZipEntry z) {
        //@ assume z == null;
        ZipOutputStream s = new ZipOutputStream(out);
        try {
            s.putNextEntry(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException e) {
        }
    }

    public static void nullCharset(OutputStream out, /*@ nullable */ Charset z) {
        //@ assume z == null;
        try {
            new ZipOutputStream(out, z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullStream(/*@ nullable */ OutputStream z) {
        //@ assume z == null;
        try {
            new ZipOutputStream(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
