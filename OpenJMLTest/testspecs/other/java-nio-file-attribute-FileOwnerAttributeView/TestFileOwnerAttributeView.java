import java.nio.file.attribute.*;
import java.nio.file.*;

public class TestFileOwnerAttributeView {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        name(Files.getFileAttributeView(Path.of("."), FileOwnerAttributeView.class));
        wrong_name_1(Files.getFileAttributeView(Path.of("."), FileOwnerAttributeView.class));
        wrong_name_2(Files.getFileAttributeView(Path.of("."), FileOwnerAttributeView.class));
        System.out.println("DONE");
    }

    public static void name(FileOwnerAttributeView v) throws java.io.IOException {
        String s = v.name();
        //@ check s.length() > 0;
        UserPrincipal b = v.getOwner();
        //@ check b != null;
        v.setOwner(b);
    }

    public static void wrong_name_1(FileOwnerAttributeView v) throws java.io.IOException {
        String s = v.name();
        //@ check !(s.length() > 0);
    }

    public static void wrong_name_2(FileOwnerAttributeView v) throws java.io.IOException {
        String s = v.name();
        UserPrincipal b = v.getOwner();
        //@ check b == null;
    }
}
