import java.util.jar.*;
import java.util.*;
import java.nio.file.attribute.FileTime;
import java.time.*;
import java.util.zip.*;
import java.io.*;

public class TestJarEntry {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create("x");
        nullName(null);
        nullEntry(null);
        copy(new ZipEntry("q"));
        attributes();
        System.out.println("DONE");
    }

    public static void create(String s) {
        //@ assume s.length() < 100;
        JarEntry z = new JarEntry(s);
        String a = z.getName();
        String r = z.getRealName();
        //@ check a == s;
    }

    public static void nullName(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            new JarEntry(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullEntry(/*@ nullable */ ZipEntry s) {
        //@ assume s == null;
        try {
            new JarEntry(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void copy(ZipEntry e) {
        JarEntry z = new JarEntry(e);
        String a = z.getName();
        String b = e.getName();
        //@ check a == b;
    }

    public static void attributes() {
        try {
            JarEntry z = new JarEntry("a");
            /*@ nullable */ Attributes a = z.getAttributes();
            /*@ nullable */ Object c = z.getCertificates();
            /*@ nullable */ Object d = z.getCodeSigners();
            JarEntry y = new JarEntry(z);
            String s = y.getName();
            //@ check s == "a";
        } catch (IOException e) {
        }
    }
}
