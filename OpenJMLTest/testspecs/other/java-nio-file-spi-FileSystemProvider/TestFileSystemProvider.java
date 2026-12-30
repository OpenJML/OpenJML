import java.nio.file.spi.*;
import java.nio.file.*;

public class TestFileSystemProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        installed();
        same(FileSystems.getDefault().provider(), Path.of("a"));
        output(FileSystems.getDefault().provider(), temp());
        channels(FileSystems.getDefault().provider(), temp(), java.util.Set.of(StandardOpenOption.READ));
        queries(FileSystems.getDefault().provider(), temp());
        changes(FileSystems.getDefault().provider(), temp());
        systems(FileSystems.getDefault().provider(), java.net.URI.create("file:///"));
        wrong_exists(FileSystems.getDefault().provider(), Path.of("no-such-file"));
        wrong_same(FileSystems.getDefault().provider(), Path.of("/"), Path.of("."));
        System.out.println("DONE");
    }

    abstract static class MyProvider extends FileSystemProvider {
        //@ public behavior
        //@   signals_only SecurityException;
        //@ pure
        public MyProvider() { super(); }
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static Path temp() throws java.io.IOException {
        Path p = Files.createTempFile("TestFileSystemProvider", null);
        p.toFile().deleteOnExit();
        return p;
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() throws java.io.IOException {
        newSystem(null, null, null, null);
    }

    public static void installed() throws java.io.IOException {
        java.util.List<FileSystemProvider> l = FileSystemProvider.installedProviders();
        boolean b = l.isEmpty();
        //@ check !b;
    }

    public static void same(FileSystemProvider v, Path p) throws java.io.IOException {
        boolean b = v.isSameFile(p, p);
        //@ check b;
    }

    public static void output(FileSystemProvider v, Path p) throws java.io.IOException {
        java.io.OutputStream o = v.newOutputStream(p);
        //-RAC@ check o.isOpen & o.outputBytes.length == 0;
        o.close();
        java.io.InputStream i = v.newInputStream(p);
        //-RAC@ check i.isOpen;
        i.close();
        //-RAC@ check !i.isOpen;
    }

    public static void channels(FileSystemProvider v, Path p, java.util.Set<OpenOption> s) throws java.io.IOException {
        java.nio.channels.FileChannel c = v.newFileChannel(p, s);
        boolean b = c.isOpen();
        java.nio.channels.SeekableByteChannel d = v.newByteChannel(p, s);
        boolean e = d.isOpen();
        java.nio.channels.AsynchronousFileChannel f = v.newAsynchronousFileChannel(p, s, null);
        boolean g = f.isOpen();
        //@ check b & e & g;
        c.close();
        d.close();
        f.close();
    }

    public static void queries(FileSystemProvider v, Path p) throws java.io.IOException {
        String s = v.getScheme();
        boolean h = v.isHidden(p), x = v.exists(p);
        FileStore t = v.getFileStore(p);
        v.checkAccess(p);
        java.util.Map<String,Object> m = v.readAttributes(p, "size");
        java.nio.file.attribute.BasicFileAttributes a = v.readAttributes(p, java.nio.file.attribute.BasicFileAttributes.class);
        /*@ nullable */ java.nio.file.attribute.BasicFileAttributes b = v.readAttributesIfExists(p, java.nio.file.attribute.BasicFileAttributes.class);
        /*@ nullable */ java.nio.file.attribute.BasicFileAttributeView w = v.getFileAttributeView(p, java.nio.file.attribute.BasicFileAttributeView.class);
        //@ check s != null & t != null & m != null & a != null;
    }

    public static void changes(FileSystemProvider v, Path p) throws java.io.IOException {
        Path q = p.resolveSibling(p.getFileName() + "a"), r = p.resolveSibling(p.getFileName() + "b");
        v.setAttribute(p, "lastModifiedTime", java.nio.file.attribute.FileTime.fromMillis(0));
        v.copy(p, q);
        v.move(q, r);
        v.createSymbolicLink(q, r);
        Path l = v.readSymbolicLink(q);
        v.delete(q);
        v.createLink(q, r);
        v.delete(q);
        v.createDirectory(q);
        DirectoryStream<Path> d = v.newDirectoryStream(q, x -> true);
        //-RAC@ check d.isOpen;
        d.close();
        boolean b = v.deleteIfExists(q), c = v.deleteIfExists(r);
        //@ check l != null;
    }

    public static void systems(FileSystemProvider v, java.net.URI u) throws java.io.IOException {
        FileSystem f = v.getFileSystem(u);
        Path p = v.getPath(u);
        //@ check f != null & p != null;
    }

    public static void newSystem(FileSystemProvider v, java.net.URI u, Path p, java.util.Map<String,String> m) throws java.io.IOException {
        FileSystem f = v.newFileSystem(u, m), g = v.newFileSystem(p, m);
        //@ check f != null & g != null;
    }

    public static void wrong_exists(FileSystemProvider v, Path p) throws java.io.IOException {
        boolean x = v.exists(p);
        //@ check x;
    }

    public static void wrong_same(FileSystemProvider v, Path p, Path q) throws java.io.IOException {
        boolean b = v.isSameFile(p, q);
        //@ check b;
    }

}
