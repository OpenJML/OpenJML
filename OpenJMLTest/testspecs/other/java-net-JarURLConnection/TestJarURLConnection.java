import java.net.*;

public class TestJarURLConnection {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        entry(make());
        wrong_entry_1(make());
        wrong_entry_2(make());
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static JarURLConnection make() throws java.io.IOException {
        java.io.File f = java.io.File.createTempFile("test", ".jar");
        f.deleteOnExit();
        new java.util.jar.JarOutputStream(new java.io.FileOutputStream(f)).close();
        return (JarURLConnection)new URL("jar:" + f.toURI() + "!/").openConnection();
    }

    public static void entry(JarURLConnection c) throws java.io.IOException {
        /*@ nullable */ String n = c.getEntryName();
        if (n == null) {
            /*@ nullable */ java.util.jar.JarEntry e = c.getJarEntry();
            //@ check e == null;
        }
        URL u = c.getJarFileURL(), v = c.getJarFileURL();
        //@ check u == v;
    }

    public static void wrong_entry_1(JarURLConnection c) throws java.io.IOException {
        /*@ nullable */ String n = c.getEntryName();
        if (n == null) {
            /*@ nullable */ java.util.jar.JarEntry e = c.getJarEntry();
            //@ check e != null;
        }
        URL u = c.getJarFileURL(), v = c.getJarFileURL();
    }

    public static void wrong_entry_2(JarURLConnection c) throws java.io.IOException {
        /*@ nullable */ String n = c.getEntryName();
        if (n == null) {
            /*@ nullable */ java.util.jar.JarEntry e = c.getJarEntry();
        }
        URL u = c.getJarFileURL(), v = c.getJarFileURL();
        //@ check u != v;
    }
}
