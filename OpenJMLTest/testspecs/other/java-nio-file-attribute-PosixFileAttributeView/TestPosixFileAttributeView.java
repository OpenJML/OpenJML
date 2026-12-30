import java.nio.file.attribute.*;
import java.nio.file.*;

public class TestPosixFileAttributeView {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        view(Files.getFileAttributeView(Files.createTempFile("jml", "tmp"), PosixFileAttributeView.class));
        wrong_view(Files.getFileAttributeView(Files.createTempFile("jml", "tmp"), PosixFileAttributeView.class));
        System.out.println("DONE");
    }

    public static void view(PosixFileAttributeView v) throws java.io.IOException {
        String s = v.name();
        //@ check s.equals("posix");
        PosixFileAttributes a = v.readAttributes();
        v.setPermissions(a.permissions());
        v.setGroup(a.group());
        v.setOwner(v.getOwner());
    }

    public static void wrong_view(PosixFileAttributeView v) throws java.io.IOException {
        String s = v.name();
        //@ check !(s.equals("posix"));
        PosixFileAttributes a = v.readAttributes();
        v.setPermissions(a.permissions());
        v.setGroup(a.group());
        v.setOwner(v.getOwner());
    }
}
