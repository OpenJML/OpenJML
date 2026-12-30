import java.nio.*;

public class TestMappedByteBuffer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        put(make());
        wrong_put_1(make());
        wrong_put_2(make());
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static MappedByteBuffer make() throws java.io.IOException {
        java.nio.file.Path p = java.nio.file.Files.createTempFile("test", null);
        try (java.nio.channels.FileChannel c = java.nio.channels.FileChannel.open(p, java.nio.file.StandardOpenOption.READ, java.nio.file.StandardOpenOption.WRITE, java.nio.file.StandardOpenOption.DELETE_ON_CLOSE)) {
            return c.map(java.nio.channels.FileChannel.MapMode.READ_WRITE, 0, 16);
        }
    }

    public static void put(MappedByteBuffer m) throws java.io.IOException {
        //@ assume !m.isReadOnly() & m.position() == 0 & m.limit() == 16;
        m.put(2, (byte)5);
        MappedByteBuffer f = m.force();
        //@ check f == m;
        byte b = m.get(2);
        //@ check b == 5;
    }

    public static void wrong_put_1(MappedByteBuffer m) throws java.io.IOException {
        //@ assume !m.isReadOnly() & m.position() == 0 & m.limit() == 16;
        m.put(2, (byte)5);
        MappedByteBuffer f = m.force();
        //@ check f != m;
    }

    public static void wrong_put_2(MappedByteBuffer m) throws java.io.IOException {
        //@ assume !m.isReadOnly() & m.position() == 0 & m.limit() == 16;
        m.put(2, (byte)5);
        MappedByteBuffer f = m.force();
        byte b = m.get(2);
        //@ check b != 5;
    }
}
