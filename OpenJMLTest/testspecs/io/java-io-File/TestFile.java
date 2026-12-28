import java.io.*;

public class TestFile {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        parents();
        nonnull();
        wrong_getParent();
        wrong_getParentFile();
        System.out.println("DONE");
    }

    public static void parents() throws Exception {
        File f = new File("a/b");
        /*@ nullable */ String p = f.getParent();
        if (p != null) { int n = p.length(); }
        /*@ nullable */ File q = f.getParentFile();
        if (q != null) { String s = q.getPath(); }
    }

    public static void nonnull() throws Exception {
        File f = new File((String)null, "a");
        String n = f.getName();
        String p = f.getPath();
        String s = f.getAbsolutePath();
        File g = f.getAbsoluteFile();
    }

    public static void wrong_getParent() throws Exception {
        /*@ nullable */ String p = new File("a").getParent();
        //@ check p != null;
    }

    public static void wrong_getParentFile() throws Exception {
        /*@ nullable */ File p = new File("a").getParentFile();
        //@ check p != null;
    }
}
