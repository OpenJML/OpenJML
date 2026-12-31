import java.nio.file.*;
import java.io.IOException;
import java.nio.file.attribute.BasicFileAttributes;

public class TestSimpleFileVisitor {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        overrides(new Sub(), Path.of("."), Files.readAttributes(Path.of("."), BasicFileAttributes.class));
        wrong_overrides_1(new Sub(), Path.of("."), Files.readAttributes(Path.of("."), BasicFileAttributes.class));
        wrong_overrides_2(new Sub(), Path.of("."), Files.readAttributes(Path.of("."), BasicFileAttributes.class));
        wrong_overrides_3(new Sub(), Path.of("."), Files.readAttributes(Path.of("."), BasicFileAttributes.class));
        wrong_overrides_4(new Sub(), Path.of("."), Files.readAttributes(Path.of("."), BasicFileAttributes.class));
        new Rethrow().failures(Path.of("."), new IOException());
        System.out.println("DONE");
    }

    static class Sub extends SimpleFileVisitor<Path> {
        //@ public normal_behavior ensures true;
        //@ pure
        public Sub() { super(); }
        //@ also public behavior assignable \everything;
        public FileVisitResult visitFile(Path file, BasicFileAttributes attrs) throws IOException {
            FileVisitResult r = super.visitFile(file, attrs);
            //@ check r == FileVisitResult.CONTINUE;
            return r;
        }
        //@ also public behavior assignable \everything;
        public FileVisitResult preVisitDirectory(Path dir, BasicFileAttributes attrs) throws IOException {
            FileVisitResult r = super.preVisitDirectory(dir, attrs);
            //@ check r == FileVisitResult.CONTINUE;
            return r;
        }
        //@ also public behavior assignable \everything;
        public FileVisitResult visitFileFailed(Path file, IOException exc) throws IOException {
            boolean thrown = false;
            try { super.visitFileFailed(file, exc); } catch (IOException e) { thrown = true; }
            //@ check thrown;
            return FileVisitResult.TERMINATE;
        }
        //@ also public behavior assignable \everything;
        public FileVisitResult postVisitDirectory(Path dir, /*@ nullable */ IOException exc) throws IOException {
            FileVisitResult r = super.postVisitDirectory(dir, null);
            //@ check r == FileVisitResult.CONTINUE;
            return r;
        }
    }

    public static void overrides(SimpleFileVisitor<Path> v, Path p, BasicFileAttributes a) throws java.io.IOException {
        FileVisitResult r = v.visitFile(p, a);
        //@ check r != null;
        r = v.preVisitDirectory(p, a);
        //@ check r != null;
        r = v.visitFileFailed(p, new IOException());
        //@ check r != null;
        r = v.postVisitDirectory(p, null);
        //@ check r != null;
    }

    public static void wrong_overrides_1(SimpleFileVisitor<Path> v, Path p, BasicFileAttributes a) throws java.io.IOException {
        FileVisitResult r = v.visitFile(p, a);
        //@ check r == null;
    }

    public static void wrong_overrides_2(SimpleFileVisitor<Path> v, Path p, BasicFileAttributes a) throws java.io.IOException {
        FileVisitResult r = v.visitFile(p, a);
        r = v.preVisitDirectory(p, a);
        //@ check r == null;
    }

    public static void wrong_overrides_3(SimpleFileVisitor<Path> v, Path p, BasicFileAttributes a) throws java.io.IOException {
        FileVisitResult r = v.visitFile(p, a);
        r = v.preVisitDirectory(p, a);
        r = v.visitFileFailed(p, new IOException());
        //@ check r == null;
    }

    public static void wrong_overrides_4(SimpleFileVisitor<Path> v, Path p, BasicFileAttributes a) throws java.io.IOException {
        FileVisitResult r = v.visitFile(p, a);
        r = v.preVisitDirectory(p, a);
        r = v.visitFileFailed(p, new IOException());
        r = v.postVisitDirectory(p, null);
        //@ check r == null;
    }

    // The inherited methods throw the exception that they are given
    static class Rethrow extends SimpleFileVisitor<Path> {
        //@ public normal_behavior ensures true;
        //@ pure
        public Rethrow() { super(); }

        public void failures(Path p, IOException exc) {
            /*@ nullable */ IOException thrown = null;
            try { super.visitFileFailed(p, exc); } catch (IOException e) { thrown = e; }
            //@ check thrown == exc;
            thrown = null;
            try { super.postVisitDirectory(p, exc); } catch (IOException e) { thrown = e; }
            //@ check thrown == exc;
        }
    }
}
