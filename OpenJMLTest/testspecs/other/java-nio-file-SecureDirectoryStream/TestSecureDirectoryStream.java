import java.nio.file.*;
import java.nio.file.attribute.*;

public class TestSecureDirectoryStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        System.out.println("DONE");
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() throws java.io.IOException {
        open(null, null, null);
        wrong_open_1(null, null, null);
        wrong_open_2(null, null, null);
        change(null, null, null);
        wrong_change(null, null, null);
        views(null, null);
        wrong_views(null, null);
    }

    public static void open(SecureDirectoryStream<Path> d, Path p, java.util.Set<OpenOption> o) throws java.io.IOException {
        SecureDirectoryStream<Path> e = d.newDirectoryStream(p);
        //@ check e != d;
        java.nio.channels.SeekableByteChannel c = d.newByteChannel(p, o);
        boolean b = c.isOpen();
        //@ check b;
    }

    public static void change(SecureDirectoryStream<Path> d, Path p, Path q) throws java.io.IOException {
        d.move(p, d, q);
        d.deleteFile(q);
        d.deleteDirectory(p);
        //@ check d != null;
    }

    public static void views(SecureDirectoryStream<Path> d, Path p) throws java.io.IOException {
        /*@ nullable */ BasicFileAttributeView v = d.getFileAttributeView(BasicFileAttributeView.class);
        v = d.getFileAttributeView(p, BasicFileAttributeView.class);
        //@ check d != null;
    }

    public static void wrong_open_1(SecureDirectoryStream<Path> d, Path p, java.util.Set<OpenOption> o) throws java.io.IOException {
        SecureDirectoryStream<Path> e = d.newDirectoryStream(p);
        //@ check e == d;
    }

    public static void wrong_open_2(SecureDirectoryStream<Path> d, Path p, java.util.Set<OpenOption> o) throws java.io.IOException {
        SecureDirectoryStream<Path> e = d.newDirectoryStream(p);
        java.nio.channels.SeekableByteChannel c = d.newByteChannel(p, o);
        boolean b = c.isOpen();
        //@ check !b;
    }

    public static void wrong_change(SecureDirectoryStream<Path> d, Path p, Path q) throws java.io.IOException {
        d.move(p, d, q);
        d.deleteFile(q);
        d.deleteDirectory(p);
        //@ check d == null;
    }

    public static void wrong_views(SecureDirectoryStream<Path> d, Path p) throws java.io.IOException {
        /*@ nullable */ BasicFileAttributeView v = d.getFileAttributeView(BasicFileAttributeView.class);
        v = d.getFileAttributeView(p, BasicFileAttributeView.class);
        //@ check d == null;
    }
}
