import java.nio.file.attribute.*;
import java.nio.file.*;

public class TestUserDefinedFileAttributeView {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        view(Files.getFileAttributeView(Files.createTempFile("jml", "tmp"), UserDefinedFileAttributeView.class));
        wrong_view_1(Files.getFileAttributeView(Files.createTempFile("jml", "tmp"), UserDefinedFileAttributeView.class));
        wrong_view_2(Files.getFileAttributeView(Files.createTempFile("jml", "tmp"), UserDefinedFileAttributeView.class));
        wrong_view_3(Files.getFileAttributeView(Files.createTempFile("jml", "tmp"), UserDefinedFileAttributeView.class));
        System.out.println("DONE");
    }

    public static void view(UserDefinedFileAttributeView v) throws java.io.IOException {
        java.nio.ByteBuffer b = java.nio.ByteBuffer.wrap(new byte[]{ 1, 2 });
        int n = v.write("a", b);
        //@ check n == 2 & b.position() == 2;
        int k = v.size("a");
        //@ check k >= 0;
        java.nio.ByteBuffer c = java.nio.ByteBuffer.allocate(4);
        int m = v.read("a", c);
        //@ check c.position() == m;
        v.delete("a");
    }

    public static void wrong_view_1(UserDefinedFileAttributeView v) throws java.io.IOException {
        java.nio.ByteBuffer b = java.nio.ByteBuffer.wrap(new byte[]{ 1, 2 });
        int n = v.write("a", b);
        //@ check !(n == 2 & b.position() == 2);
    }

    public static void wrong_view_2(UserDefinedFileAttributeView v) throws java.io.IOException {
        java.nio.ByteBuffer b = java.nio.ByteBuffer.wrap(new byte[]{ 1, 2 });
        int n = v.write("a", b);
        int k = v.size("a");
        //@ check !(k >= 0);
    }

    public static void wrong_view_3(UserDefinedFileAttributeView v) throws java.io.IOException {
        java.nio.ByteBuffer b = java.nio.ByteBuffer.wrap(new byte[]{ 1, 2 });
        int n = v.write("a", b);
        int k = v.size("a");
        java.nio.ByteBuffer c = java.nio.ByteBuffer.allocate(4);
        int m = v.read("a", c);
        //@ check c.position() != m;
    }
}
