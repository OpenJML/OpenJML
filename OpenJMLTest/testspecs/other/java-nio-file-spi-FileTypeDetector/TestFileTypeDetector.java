import java.nio.file.spi.*;

public class TestFileTypeDetector {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        probe(new None(), java.nio.file.Path.of("a"));
        wrong_probe(new None(), java.nio.file.Path.of("a"));
        System.out.println("DONE");
    }

    static class None extends FileTypeDetector {
        public None() { }
        public /*@ nullable */ String probeContentType(java.nio.file.Path path) { return null; }
    }

    public static void probe(FileTypeDetector d, java.nio.file.Path p) throws java.io.IOException {
        /*@ nullable */ String s = d.probeContentType(p);
        //@ check d != null;
    }

    public static void wrong_probe(FileTypeDetector d, java.nio.file.Path p) throws java.io.IOException {
        /*@ nullable */ String s = d.probeContentType(p);
        //@ check d == null;
    }
}
