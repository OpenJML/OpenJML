import java.nio.file.attribute.*;
import java.nio.file.*;

public class TestFileAttributeView {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        name(Files.getFileAttributeView(Path.of("."), BasicFileAttributeView.class));
        wrong_name(Files.getFileAttributeView(Path.of("."), BasicFileAttributeView.class));
        System.out.println("DONE");
    }

    public static void name(FileAttributeView v) throws java.io.IOException {
        String s = v.name();
        //@ check s.length() > 0;
    }

    public static void wrong_name(FileAttributeView v) throws java.io.IOException {
        String s = v.name();
        //@ check !(s.length() > 0);
    }
}
