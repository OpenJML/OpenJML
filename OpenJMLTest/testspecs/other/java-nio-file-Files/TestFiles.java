import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.HashSet;
import java.nio.file.*;
import java.nio.file.attribute.*;
import java.nio.charset.*;

// Tests the methods of Files that were specified as never throwing an exception (#1358).
// Each wrong_ method makes one false claim, which must be reported.
// The claim of wrong_deleteIfExists is not provable, but it is true of the call that RAC executes.
public class TestFiles {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        missing();
        Path p = Files.createTempFile("jml", "tmp"), t = Files.createTempFile("jml", "tmp");
        fileContent(p);
        wrong_fileContent(p);
        streams(p);
        badDepth(p);
        wrong_copies(p, t);
        copies(p, t);
        wrong_readAllBytes();
        wrong_setPosixFilePermissions();
        wrong_deleteIfExists();
        create(dir());
        wrong_create_1(dir());
        wrong_create_2(dir());
        wrong_create_3(dir());
        links(dir());
        wrong_links_1(dir());
        wrong_links_2(dir());
        wrong_links_3(dir());
        temporary(dir());
        wrong_temporary_1(dir());
        wrong_temporary_2(dir());
        kinds(dir());
        wrong_kinds(dir());
        attributes(dir());
        wrong_attributes_1(dir());
        wrong_attributes_2(dir());
        wrong_attributes_3(dir());
        owner(dir());
        wrong_owner_1(dir());
        wrong_owner_2(dir());
        copyStreams(dir());
        wrong_copyStreams_1(dir());
        wrong_copyStreams_2(dir());
        charsets(dir(), StandardCharsets.UTF_8, "abc");
        wrong_charsets_1(dir(), StandardCharsets.UTF_8, "abc");
        wrong_charsets_2(dir(), StandardCharsets.UTF_8, "abc");
        buffered(dir(), StandardCharsets.UTF_8);
        wrong_buffered_1(dir(), StandardCharsets.UTF_8);
        wrong_buffered_2(dir(), StandardCharsets.UTF_8);
        write(dir(), java.util.List.of("x", "y"), StandardCharsets.UTF_8);
        wrong_write_1(dir(), java.util.List.of("x", "y"), StandardCharsets.UTF_8);
        wrong_write_2(dir(), java.util.List.of("x", "y"), StandardCharsets.UTF_8);
        wrong_write_3(dir(), java.util.List.of("x", "y"), StandardCharsets.UTF_8);
        channel(dir(), java.util.Set.of(StandardOpenOption.READ));
        wrong_channel(dir(), java.util.Set.of(StandardOpenOption.READ));
        directoryStreams(dir());
        wrong_directoryStreams_1(dir());
        wrong_directoryStreams_2(dir());
        lineStreams(dir(), StandardCharsets.UTF_8);
        wrong_lineStreams(dir(), StandardCharsets.UTF_8);
        pathStreams(dir());
        wrong_pathStreams_1(dir());
        wrong_pathStreams_2(dir());
        badFind(dir());
        wrong_badFind(dir());
        visit(dir(), new Visitor());
        wrong_visit(dir(), new Visitor());
        visitDepth(dir(), java.util.Set.of(), new Visitor());
        wrong_visitDepth_1(dir(), java.util.Set.of(), new Visitor());
        wrong_visitDepth_2(dir(), java.util.Set.of(), new Visitor());
        System.out.println("DONE");
    }

    // A new directory with one file, a; both are deleted when the program ends
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static Path dir() throws IOException {
        Path d = Files.createTempDirectory("jml");
        Files.writeString(d.resolve("a"), "xyz");
        Runtime.getRuntime().addShutdownHook(new Thread(() -> {
            try (java.util.stream.Stream<Path> s = Files.walk(d)) {
                s.sorted(java.util.Comparator.reverseOrder()).forEach(p -> p.toFile().delete());
            } catch (IOException e) { }
        }));
        return d;
    }

    static class Visitor extends SimpleFileVisitor<Path> {
        public Visitor() { }
    }

    // A new directory with one file, a; both are deleted when the program ends
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    public static void missing() {
        Path p = Paths.get("no-such-directory", "no-such-file");
        try {
            byte[] b = Files.readAllBytes(p);
            //@ check b != null;
        } catch (IOException e) {
        }
    }

    public static void wrong_readAllBytes() {
        boolean threw = false;
        try {
            Files.readAllBytes(Paths.get("no-such-directory", "no-such-file"));
        } catch (IOException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_setPosixFilePermissions() {
        boolean threw = false;
        try {
            Files.setPosixFilePermissions(Paths.get("no-such-directory", "no-such-file"), new HashSet<>());
        } catch (IOException | UnsupportedOperationException e) {
            threw = true;
        }
        //@ check !threw;
    }

    public static void wrong_deleteIfExists() {
        boolean threw = false;
        try {
            Files.deleteIfExists(Paths.get("no-such-directory", "no-such-file"));
        } catch (IOException e) {
            threw = true;
        }
        //@ check !threw;
    }

    // The methods return their argument, and read and write a new file
    public static void fileContent(Path p) throws IOException {
        Path q = Files.writeString(p, "a");
        //@ check q == p;
        long n = Files.size(p), m = Files.mismatch(p, q);
        //@ check n >= 0 & m >= -1;
        String s = Files.readString(p);
        java.util.List<String> l = Files.readAllLines(p);
        boolean h = Files.isSymbolicLink(p), k = Files.isSameFile(p, q);
        //@ check k;
        q = Files.setLastModifiedTime(p, Files.getLastModifiedTime(p));
        //@ check q == p;
    }

    public static void wrong_fileContent(Path p) throws IOException {
        long n = Files.size(p);
        //@ check n < 0;
    }

    public static void streams(Path p) throws IOException {
        java.io.OutputStream o = Files.newOutputStream(p);
        //-RAC@ check o.isOpen;
        java.io.InputStream i = Files.newInputStream(p);
        //-RAC@ check i.isOpen;
        java.nio.channels.SeekableByteChannel c = Files.newByteChannel(p);
        boolean b = c.isOpen();
        //@ check b;
        java.io.BufferedReader r = Files.newBufferedReader(p);
        java.io.BufferedWriter w = Files.newBufferedWriter(p);
        //-RAC@ check r.isOpen & w.isOpen;
    }

    public static void copies(Path p, Path t) throws IOException {
        Path q = Files.copy(p, t, java.nio.file.StandardCopyOption.REPLACE_EXISTING);
        //@ check q == t;
        q = Files.move(p, t, java.nio.file.StandardCopyOption.REPLACE_EXISTING);
        //@ check q == t;
        Files.delete(t);
    }

    public static void wrong_copies(Path p, Path t) throws IOException {
        Path q = Files.copy(p, t, java.nio.file.StandardCopyOption.REPLACE_EXISTING);
        //@ check q != t;
    }

    public static void badDepth(Path p) throws IOException {
        boolean thrown = false;
        try { Files.walk(p, -1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void create(Path d) throws IOException {
        Path f = d.resolve("new"), g = d.resolve("sub");
        Path r = Files.createFile(f);
        //@ check r == f;
        r = Files.createDirectory(g);
        //@ check r == g;
        r = Files.createDirectories(g);
        //@ check r == g;
    }

    public static void links(Path d) throws IOException {
        Path f = d.resolve("a"), g = d.resolve("link"), h = d.resolve("symlink");
        Path r = Files.createLink(g, f);
        //@ check r == g;
        r = Files.createSymbolicLink(h, f);
        //@ check r == h;
        r = Files.readSymbolicLink(h);
        //@ check r != null;
    }

    public static void temporary(Path d) throws IOException {
        Path f = Files.createTempFile(d, null, null), g = Files.createTempDirectory(d, "x");
        //@ check f != g;
        Path h = Files.createTempDirectory(null);
        //@ check h != d;
        Files.delete(h);
    }

    public static void kinds(Path f) throws IOException {
        boolean e = Files.exists(f), n = Files.notExists(f), d = Files.isDirectory(f), r = Files.isRegularFile(f);
        boolean x = Files.isExecutable(f), y = Files.isReadable(f), z = Files.isWritable(f), h = Files.isHidden(f);
        /*@ nullable */ String t = Files.probeContentType(f);
        FileStore s = Files.getFileStore(f);
        //@ check s != null;
    }

    public static void attributes(Path f) throws IOException {
        FileTime t = Files.getLastModifiedTime(f);
        Path r = Files.setAttribute(f, "lastModifiedTime", t);
        //@ check r == f;
        /*@ nullable */ Object o = Files.getAttribute(f, "size");
        java.util.Map<String,Object> m = Files.readAttributes(f, "size");
        //@ check m != null;
        BasicFileAttributes b = Files.readAttributes(f, BasicFileAttributes.class);
        //@ check b != null;
        /*@ nullable */ BasicFileAttributeView v = Files.getFileAttributeView(f, BasicFileAttributeView.class);
    }

    public static void owner(Path f) throws IOException {
        UserPrincipal u = Files.getOwner(f);
        Path r = Files.setOwner(f, u);
        //@ check r == f;
        java.util.Set<PosixFilePermission> p = Files.getPosixFilePermissions(f);
        //@ check p != null;
    }

    public static void copyStreams(Path d) throws IOException {
        Path f = d.resolve("b");
        java.io.ByteArrayOutputStream o = new java.io.ByteArrayOutputStream();
        long n = Files.copy(d.resolve("a"), o);
        //@ check n >= 0;
        n = Files.copy(new java.io.ByteArrayInputStream(new byte[3]), f);
        //@ check n >= 0;
    }

    public static void charsets(Path d, Charset c, String s) throws IOException {
        Path f = d.resolve("a");
        Path r = Files.writeString(f, s, c);
        //@ check r == f;
        String t = Files.readString(f, c);
        java.util.List<String> l = Files.readAllLines(f, c), m = Files.readAllLines(f, c);
        //@ check l != m;
    }

    public static void buffered(Path d, Charset c) throws IOException {
        Path f = d.resolve("a");
        java.io.BufferedWriter w = Files.newBufferedWriter(f, c);
        //-RAC@ check w.isOpen;
        w.close();
        java.io.BufferedReader r = Files.newBufferedReader(f, c);
        //-RAC@ check r.isOpen;
        r.close();
    }

    public static void write(Path d, java.util.List<String> l, Charset c) throws IOException {
        Path f = d.resolve("a");
        Path r = Files.write(f, new byte[2]);
        //@ check r == f;
        r = Files.write(f, l);
        //@ check r == f;
        r = Files.write(f, l, c);
        //@ check r == f;
    }

    public static void channel(Path d, java.util.Set<OpenOption> o) throws IOException {
        java.nio.channels.SeekableByteChannel c = Files.newByteChannel(d.resolve("a"), o);
        boolean b = c.isOpen();
        //@ check b;
        c.close();
    }

    public static void directoryStreams(Path d) throws IOException {
        DirectoryStream<Path> a = Files.newDirectoryStream(d), b = Files.newDirectoryStream(d, "*.x");
        //@ check a != b;
        DirectoryStream<Path> c = Files.newDirectoryStream(d, p -> true);
        //@ check c != b;
        a.close();
        b.close();
        c.close();
    }

    public static void lineStreams(Path d, Charset c) throws IOException {
        Path f = d.resolve("a");
        java.util.stream.Stream<String> a = Files.lines(f), b = Files.lines(f, c);
        //@ check a != b;
        a.close();
        b.close();
    }

    public static void pathStreams(Path d) throws IOException {
        java.util.stream.Stream<Path> a = Files.list(d), b = Files.walk(d);
        //@ check a != b;
        java.util.stream.Stream<Path> c = Files.find(d, 1, (p, t) -> true);
        //@ check c != b;
        a.close();
        b.close();
        c.close();
    }

    public static void badFind(Path d) throws IOException {
        boolean thrown = false;
        try { Files.find(d, -1, (p, t) -> true); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void visit(Path d, Visitor v) throws IOException {
        Path r = Files.walkFileTree(d, v);
        //@ check r == d;
    }

    public static void visitDepth(Path d, java.util.Set<FileVisitOption> o, Visitor v) throws IOException {
        Path r = Files.walkFileTree(d, o, 1, v);
        //@ check r == d;
        boolean thrown = false;
        try { Files.walkFileTree(d, o, -1, v); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_create_1(Path d) throws IOException {
        Path f = d.resolve("new"), g = d.resolve("sub");
        Path r = Files.createFile(f);
        //@ check r != f;
    }

    public static void wrong_create_2(Path d) throws IOException {
        Path f = d.resolve("new"), g = d.resolve("sub");
        Path r = Files.createFile(f);
        r = Files.createDirectory(g);
        //@ check r != g;
    }

    public static void wrong_create_3(Path d) throws IOException {
        Path f = d.resolve("new"), g = d.resolve("sub");
        Path r = Files.createFile(f);
        r = Files.createDirectory(g);
        r = Files.createDirectories(g);
        //@ check r != g;
    }

    public static void wrong_links_1(Path d) throws IOException {
        Path f = d.resolve("a"), g = d.resolve("link"), h = d.resolve("symlink");
        Path r = Files.createLink(g, f);
        //@ check r != g;
    }

    public static void wrong_links_2(Path d) throws IOException {
        Path f = d.resolve("a"), g = d.resolve("link"), h = d.resolve("symlink");
        Path r = Files.createLink(g, f);
        r = Files.createSymbolicLink(h, f);
        //@ check r != h;
    }

    public static void wrong_links_3(Path d) throws IOException {
        Path f = d.resolve("a"), g = d.resolve("link"), h = d.resolve("symlink");
        Path r = Files.createLink(g, f);
        r = Files.createSymbolicLink(h, f);
        r = Files.readSymbolicLink(h);
        //@ check r == null;
    }

    public static void wrong_temporary_1(Path d) throws IOException {
        Path f = Files.createTempFile(d, null, null), g = Files.createTempDirectory(d, "x");
        //@ check f == g;
    }

    public static void wrong_temporary_2(Path d) throws IOException {
        Path f = Files.createTempFile(d, null, null), g = Files.createTempDirectory(d, "x");
        Path h = Files.createTempDirectory(null);
        //@ check h == d;
    }

    public static void wrong_kinds(Path f) throws IOException {
        boolean e = Files.exists(f), n = Files.notExists(f), d = Files.isDirectory(f), r = Files.isRegularFile(f);
        boolean x = Files.isExecutable(f), y = Files.isReadable(f), z = Files.isWritable(f), h = Files.isHidden(f);
        /*@ nullable */ String t = Files.probeContentType(f);
        FileStore s = Files.getFileStore(f);
        //@ check s == null;
    }

    public static void wrong_attributes_1(Path f) throws IOException {
        FileTime t = Files.getLastModifiedTime(f);
        Path r = Files.setAttribute(f, "lastModifiedTime", t);
        //@ check r != f;
    }

    public static void wrong_attributes_2(Path f) throws IOException {
        FileTime t = Files.getLastModifiedTime(f);
        Path r = Files.setAttribute(f, "lastModifiedTime", t);
        /*@ nullable */ Object o = Files.getAttribute(f, "size");
        java.util.Map<String,Object> m = Files.readAttributes(f, "size");
        //@ check m == null;
    }

    public static void wrong_attributes_3(Path f) throws IOException {
        FileTime t = Files.getLastModifiedTime(f);
        Path r = Files.setAttribute(f, "lastModifiedTime", t);
        /*@ nullable */ Object o = Files.getAttribute(f, "size");
        java.util.Map<String,Object> m = Files.readAttributes(f, "size");
        BasicFileAttributes b = Files.readAttributes(f, BasicFileAttributes.class);
        //@ check b == null;
    }

    public static void wrong_owner_1(Path f) throws IOException {
        UserPrincipal u = Files.getOwner(f);
        Path r = Files.setOwner(f, u);
        //@ check r != f;
    }

    public static void wrong_owner_2(Path f) throws IOException {
        UserPrincipal u = Files.getOwner(f);
        Path r = Files.setOwner(f, u);
        java.util.Set<PosixFilePermission> p = Files.getPosixFilePermissions(f);
        //@ check p == null;
    }

    public static void wrong_copyStreams_1(Path d) throws IOException {
        Path f = d.resolve("b");
        java.io.ByteArrayOutputStream o = new java.io.ByteArrayOutputStream();
        long n = Files.copy(d.resolve("a"), o);
        //@ check !(n >= 0);
    }

    public static void wrong_copyStreams_2(Path d) throws IOException {
        Path f = d.resolve("b");
        java.io.ByteArrayOutputStream o = new java.io.ByteArrayOutputStream();
        long n = Files.copy(d.resolve("a"), o);
        n = Files.copy(new java.io.ByteArrayInputStream(new byte[3]), f);
        //@ check !(n >= 0);
    }

    public static void wrong_charsets_1(Path d, Charset c, String s) throws IOException {
        Path f = d.resolve("a");
        Path r = Files.writeString(f, s, c);
        //@ check r != f;
    }

    public static void wrong_charsets_2(Path d, Charset c, String s) throws IOException {
        Path f = d.resolve("a");
        Path r = Files.writeString(f, s, c);
        String t = Files.readString(f, c);
        java.util.List<String> l = Files.readAllLines(f, c), m = Files.readAllLines(f, c);
        //@ check l == m;
    }

    public static void wrong_buffered_1(Path d, Charset c) throws IOException {
        Path f = d.resolve("a");
        java.io.BufferedWriter w = Files.newBufferedWriter(f, c);
        //-RAC@ check !w.isOpen;
    }

    public static void wrong_buffered_2(Path d, Charset c) throws IOException {
        Path f = d.resolve("a");
        java.io.BufferedWriter w = Files.newBufferedWriter(f, c);
        w.close();
        java.io.BufferedReader r = Files.newBufferedReader(f, c);
        //-RAC@ check !r.isOpen;
    }

    public static void wrong_write_1(Path d, java.util.List<String> l, Charset c) throws IOException {
        Path f = d.resolve("a");
        Path r = Files.write(f, new byte[2]);
        //@ check r != f;
    }

    public static void wrong_write_2(Path d, java.util.List<String> l, Charset c) throws IOException {
        Path f = d.resolve("a");
        Path r = Files.write(f, new byte[2]);
        r = Files.write(f, l);
        //@ check r != f;
    }

    public static void wrong_write_3(Path d, java.util.List<String> l, Charset c) throws IOException {
        Path f = d.resolve("a");
        Path r = Files.write(f, new byte[2]);
        r = Files.write(f, l);
        r = Files.write(f, l, c);
        //@ check r != f;
    }

    public static void wrong_channel(Path d, java.util.Set<OpenOption> o) throws IOException {
        java.nio.channels.SeekableByteChannel c = Files.newByteChannel(d.resolve("a"), o);
        boolean b = c.isOpen();
        //@ check !b;
        c.close();
    }

    public static void wrong_directoryStreams_1(Path d) throws IOException {
        DirectoryStream<Path> a = Files.newDirectoryStream(d), b = Files.newDirectoryStream(d, "*.x");
        //@ check a == b;
    }

    public static void wrong_directoryStreams_2(Path d) throws IOException {
        DirectoryStream<Path> a = Files.newDirectoryStream(d), b = Files.newDirectoryStream(d, "*.x");
        DirectoryStream<Path> c = Files.newDirectoryStream(d, p -> true);
        //@ check c == b;
    }

    public static void wrong_lineStreams(Path d, Charset c) throws IOException {
        Path f = d.resolve("a");
        java.util.stream.Stream<String> a = Files.lines(f), b = Files.lines(f, c);
        //@ check a == b;
        a.close();
        b.close();
    }

    public static void wrong_pathStreams_1(Path d) throws IOException {
        java.util.stream.Stream<Path> a = Files.list(d), b = Files.walk(d);
        //@ check a == b;
    }

    public static void wrong_pathStreams_2(Path d) throws IOException {
        java.util.stream.Stream<Path> a = Files.list(d), b = Files.walk(d);
        java.util.stream.Stream<Path> c = Files.find(d, 1, (p, t) -> true);
        //@ check c == b;
    }

    public static void wrong_badFind(Path d) throws IOException {
        boolean thrown = false;
        try { Files.find(d, -1, (p, t) -> true); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_visit(Path d, Visitor v) throws IOException {
        Path r = Files.walkFileTree(d, v);
        //@ check r != d;
    }

    public static void wrong_visitDepth_1(Path d, java.util.Set<FileVisitOption> o, Visitor v) throws IOException {
        Path r = Files.walkFileTree(d, o, 1, v);
        //@ check r != d;
    }

    public static void wrong_visitDepth_2(Path d, java.util.Set<FileVisitOption> o, Visitor v) throws IOException {
        Path r = Files.walkFileTree(d, o, 1, v);
        boolean thrown = false;
        try { Files.walkFileTree(d, o, -1, v); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }
}
