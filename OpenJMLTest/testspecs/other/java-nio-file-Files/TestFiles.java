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
    public static void main(String... args) {
        missing();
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
}
