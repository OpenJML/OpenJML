import java.nio.file.attribute.*;

public class TestFileStoreAttributeView {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        name(new View());
        wrong_name(new View());
        System.out.println("DONE");
    }

    static class View implements FileStoreAttributeView {
        public View() { }
        public String name() { return "x"; }
    }

    public static void name(FileStoreAttributeView v) {
        String s = v.name();
        //@ check s.length() > 0;
    }

    public static void wrong_name(FileStoreAttributeView v) {
        String s = v.name();
        //@ check !(s.length() > 0);
    }
}
