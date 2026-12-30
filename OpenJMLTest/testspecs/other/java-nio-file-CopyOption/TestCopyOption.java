import java.nio.file.*;

public class TestCopyOption {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        use();
        wrong_use();
        System.out.println("DONE");
    }

    public static void use() {
        CopyOption o = StandardCopyOption.ATOMIC_MOVE;
        //@ check o == StandardCopyOption.ATOMIC_MOVE;
    }

    public static void wrong_use() {
        CopyOption o = StandardCopyOption.ATOMIC_MOVE;
        //@ check o != StandardCopyOption.ATOMIC_MOVE;
    }
}
