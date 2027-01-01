import java.util.jar.*;
import java.util.*;
import java.io.*;

public class TestManifest {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        create();
        copy(new Manifest());
        write(new Manifest(), new ByteArrayOutputStream(), new ByteArrayInputStream(new byte[]{}));
        nullCopy(null);
        nullStream(null);
        System.out.println("DONE");
    }

    public static void create() {
        Manifest m = new Manifest();
        int n = m.getMainAttributes().size();
        int k = m.getEntries().size();
        //@ check n == 0 && k == 0;
    }

    public static void copy(Manifest m) {
        Manifest c = new Manifest(m);
        Object d = m.clone();
        boolean b = m.equals("x");
        int h = m.hashCode();
        /*@ nullable */ Attributes a = m.getAttributes("x");
        m.clear();
        //@ check c != d && !b;
    }

    public static void write(Manifest m, OutputStream out, InputStream in) {
        try {
            m.write(out);
            m.read(in);
            Manifest c = new Manifest(in);
            //@ check c != m;
        } catch (IOException e) {
        }
    }

    public static void nullCopy(/*@ nullable */ Manifest z) {
        //@ assume z == null;
        try {
            new Manifest(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void nullStream(/*@ nullable */ InputStream z) {
        //@ assume z == null;
        try {
            new Manifest(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException e) {
        }
    }
}
