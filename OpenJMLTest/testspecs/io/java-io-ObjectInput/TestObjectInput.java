import java.io.*;

public class TestObjectInput {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        read(input());
        wrong_read_1(input());
        wrong_read_2(input());
        wrong_read_3(input());
        wrong_read_4(input());
        wrong_read_5(input());
        wrong_read_6(input());
        wrong_read_7(input());
        readObject(object());
        wrong_readObject(object());
        badRange(input(), new byte[2], 1, 2);
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static ObjectInput input() throws IOException {
        ByteArrayOutputStream b = new ByteArrayOutputStream();
        ObjectOutputStream o = new ObjectOutputStream(b);
        o.writeInt(5);
        o.close();
        return new ObjectInputStream(new ByteArrayInputStream(b.toByteArray()));
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static ObjectInput object() throws IOException {
        ByteArrayOutputStream b = new ByteArrayOutputStream();
        ObjectOutputStream o = new ObjectOutputStream(b);
        o.writeObject("abc");
        o.writeByte(1);
        o.flush();
        return new ObjectInputStream(new ByteArrayInputStream(b.toByteArray()));
    }

    public static void read(ObjectInput i) throws Exception {
        int n = i.read();
        //@ check -1 <= n;
        //@ check n <= 255;
        byte[] b = { 1, 2, 3 };
        n = i.read(b, 1, 2);
        //@ check n <= 2;
        //@ check b[0] == 1;
        n = i.read(b);
        //@ check n <= 3;
        long k = i.skip(5);
        //@ check k <= 5;
        n = i.available();
        //@ check n >= 0;
        i.close();
    }

    public static void wrong_read_1(ObjectInput i) throws Exception {
        int n = i.read();
        //@ check !(-1 <= n);
    }

    public static void wrong_read_2(ObjectInput i) throws Exception {
        int n = i.read();
        //@ check !(n <= 255);
    }

    public static void wrong_read_3(ObjectInput i) throws Exception {
        int n = i.read();
        byte[] b = { 1, 2, 3 };
        n = i.read(b, 1, 2);
        //@ check !(n <= 2);
    }

    public static void wrong_read_4(ObjectInput i) throws Exception {
        int n = i.read();
        byte[] b = { 1, 2, 3 };
        n = i.read(b, 1, 2);
        //@ check b[0] != 1;
    }

    public static void wrong_read_5(ObjectInput i) throws Exception {
        int n = i.read();
        byte[] b = { 1, 2, 3 };
        n = i.read(b, 1, 2);
        n = i.read(b);
        //@ check !(n <= 3);
    }

    public static void wrong_read_6(ObjectInput i) throws Exception {
        int n = i.read();
        byte[] b = { 1, 2, 3 };
        n = i.read(b, 1, 2);
        n = i.read(b);
        long k = i.skip(5);
        //@ check !(k <= 5);
    }

    public static void wrong_read_7(ObjectInput i) throws Exception {
        int n = i.read();
        byte[] b = { 1, 2, 3 };
        n = i.read(b, 1, 2);
        n = i.read(b);
        long k = i.skip(5);
        n = i.available();
        //@ check !(n >= 0);
    }

    public static void readObject(ObjectInput i) throws Exception {
        /*@ nullable */ Object o = i.readObject();
        int n = i.read();
        //@ check n >= -1;
    }

    public static void wrong_readObject(ObjectInput i) throws Exception {
        /*@ nullable */ Object o = i.readObject();
        int n = i.read();
        //@ check !(n >= -1);
    }

    public static void badRange(ObjectInput i, byte[] b, int o, int n) throws Exception {
        if (o >= 0 && n >= 0 && n <= b.length - o) return;
        boolean t = false;
        try { int r = i.read(b, o, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }
}
