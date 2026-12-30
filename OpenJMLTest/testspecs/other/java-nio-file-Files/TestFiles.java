import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.HashSet;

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
        System.out.println("DONE");
    }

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
}
