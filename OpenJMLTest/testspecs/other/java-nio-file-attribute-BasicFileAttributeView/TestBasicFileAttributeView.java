import java.nio.file.attribute.*;
import java.nio.file.*;

public class TestBasicFileAttributeView {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        name(Files.getFileAttributeView(Path.of("."), BasicFileAttributeView.class));
        wrong_name_1(Files.getFileAttributeView(Path.of("."), BasicFileAttributeView.class));
        wrong_name_2(Files.getFileAttributeView(Path.of("."), BasicFileAttributeView.class));
        System.out.println("DONE");
    }

    public static void name(BasicFileAttributeView v) throws java.io.IOException {
        String s = v.name();
        //@ check s.length() > 0;
        BasicFileAttributes b = v.readAttributes();
        //@ check b != null;
        v.setTimes(null, null, null);
    }

    public static void wrong_name_1(BasicFileAttributeView v) throws java.io.IOException {
        String s = v.name();
        //@ check !(s.length() > 0);
    }

    public static void wrong_name_2(BasicFileAttributeView v) throws java.io.IOException {
        String s = v.name();
        BasicFileAttributes b = v.readAttributes();
        //@ check b == null;
    }
}
