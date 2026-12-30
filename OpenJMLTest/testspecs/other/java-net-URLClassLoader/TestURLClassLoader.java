import java.net.*;

public class TestURLClassLoader {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        make(new URL("file:/tmp/"));
        wrong_make_1(new URL("file:/tmp/"));
        wrong_make_2(new URL("file:/tmp/"));
        System.out.println("DONE");
    }

    public static void make(URL u) throws java.io.IOException {
        URLClassLoader c = URLClassLoader.newInstance(new URL[]{ u });
        URL[] a = c.getURLs();
        //@ check a != null;
        //@ check \nonnullelements(a);
    }

    public static void wrong_make_1(URL u) throws java.io.IOException {
        URLClassLoader c = URLClassLoader.newInstance(new URL[]{ u });
        URL[] a = c.getURLs();
        //@ check a == null;
    }

    public static void wrong_make_2(URL u) throws java.io.IOException {
        URLClassLoader c = URLClassLoader.newInstance(new URL[]{ u });
        URL[] a = c.getURLs();
        //@ check !(\nonnullelements(a));
    }
}
