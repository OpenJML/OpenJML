import java.net.*;

public class TestJarURLConnection {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        entry(make());
        wrong_entry_1(make());
        wrong_entry_2(make());
        contents(make());
        wrong_contents(make());
        noEntry(make());
        wrong_noEntry(make());
        noCertificates(make());
        wrong_noCertificates(make());
        System.out.println("DONE");
    }

    // Calls the protected constructor
    abstract static class MyConnection extends JarURLConnection {
        public MyConnection(URL u) throws MalformedURLException {
            super(u);
            //@ check this != null;
        }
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

    public static void contents(JarURLConnection c) throws java.io.IOException {
        java.util.jar.JarFile f = c.getJarFile();
        //@ check f != null;
        /*@ nullable */ java.util.jar.Manifest m = c.getManifest();
        /*@ nullable */ java.util.jar.Attributes a = c.getMainAttributes();
        f.close();
    }

    public static void noEntry(JarURLConnection c) throws java.io.IOException {
        /*@ nullable */ String n = c.getEntryName();
        if (n != null) return;
        /*@ nullable */ java.util.jar.Attributes a = c.getAttributes();
        //@ check a == null;
    }

    public static void noCertificates(JarURLConnection c) throws java.io.IOException {
        /*@ nullable */ String n = c.getEntryName();
        if (n != null) return;
        java.security.cert.Certificate /*@ nullable */ [] a = c.getCertificates();
        //@ check a == null;
    }

    public static void wrong_contents(JarURLConnection c) throws java.io.IOException {
        java.util.jar.JarFile f = c.getJarFile();
        //@ check f == null;
        /*@ nullable */ java.util.jar.Manifest m = c.getManifest();
        /*@ nullable */ java.util.jar.Attributes a = c.getMainAttributes();
        f.close();
    }

    public static void wrong_noEntry(JarURLConnection c) throws java.io.IOException {
        /*@ nullable */ String n = c.getEntryName();
        if (n != null) return;
        /*@ nullable */ java.util.jar.Attributes a = c.getAttributes();
        //@ check a != null;
    }

    public static void wrong_noCertificates(JarURLConnection c) throws java.io.IOException {
        /*@ nullable */ String n = c.getEntryName();
        if (n != null) return;
        java.security.cert.Certificate /*@ nullable */ [] a = c.getCertificates();
        //@ check a != null;
    }
}
