import java.nio.file.*;

public class TestOpenOption {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        use();
        wrong_use();
        System.out.println("DONE");
    }

    public static void use() {
        OpenOption o = StandardOpenOption.READ;
        //@ check o == StandardOpenOption.READ;
    }

    public static void wrong_use() {
        OpenOption o = StandardOpenOption.READ;
        //@ check o != StandardOpenOption.READ;
    }
}
