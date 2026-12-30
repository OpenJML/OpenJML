import java.nio.*;

public class TestMappedByteBuffer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        put(make());
        wrong_put_1(make());
        wrong_put_2(make());
        loadForce(make());
        wrong_loadForce_1(make());
        wrong_loadForce_2(make());
        badForce(make());
        wrong_badForce(make());
        positions(make());
        copies(make());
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

    public static void loadForce(MappedByteBuffer m) throws java.io.IOException {
        //@ assume m.limit() == 16;
        MappedByteBuffer r = m.load();
        //@ check r == m;
        boolean b = m.isLoaded();
        r = m.force(4, 8);
        //@ check r == m;
    }

    public static void badForce(MappedByteBuffer m) throws java.io.IOException {
        //@ assume m.limit() == 16;
        boolean thrown = false;
        try { m.force(10, 7); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_loadForce_1(MappedByteBuffer m) throws java.io.IOException {
        //@ assume m.limit() == 16;
        MappedByteBuffer r = m.load();
        //@ check r != m;
    }

    public static void wrong_loadForce_2(MappedByteBuffer m) throws java.io.IOException {
        //@ assume m.limit() == 16;
        MappedByteBuffer r = m.load();
        boolean b = m.isLoaded();
        r = m.force(4, 8);
        //@ check r != m;
    }

    public static void wrong_badForce(MappedByteBuffer m) throws java.io.IOException {
        //@ assume m.limit() == 16;
        boolean thrown = false;
        try { m.force(10, 7); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void positions(MappedByteBuffer b) throws java.io.IOException {
        if (b.capacity() < 4) return;
        b.clear();
        b.limit(3);
        b.position(2);
        int p = b.position(), l = b.limit();
        b.mark();
        b.position(3);
        b.reset();
        int q = b.position();
        b.flip();
        int r = b.position(), m = b.limit();
        b.position(1);
        b.rewind();
        int z = b.position();
        //@ check p == 2 & l == 3 & q == 2 & r == 0 & m == 2 & z == 0;
    }

    public static void copies(MappedByteBuffer b) throws java.io.IOException {
        if (b.capacity() < 4 || b.isReadOnly()) return;
        b.clear();
        b.position(1);
        MappedByteBuffer s = b.slice(), t = b.slice(1, 2), d = b.duplicate();
        int n = s.capacity(), m = t.capacity(), p = d.position(), c = b.capacity();
        b.compact();
        int q = b.position();
        //@ check n == c - 1 & m == 2 & p == 1 & q == c - 1;
    }
}
