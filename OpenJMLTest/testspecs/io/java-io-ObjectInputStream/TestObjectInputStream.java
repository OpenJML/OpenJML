import java.io.*;

public class TestObjectInputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException, ClassNotFoundException {
        read(stream("abc"));
        wrong_read(stream("abc"));
        filter(stream("abc"));
        wrong_filter(stream("abc"));
        System.out.println("DONE");
    }

    // A stream with the object obj, followed by a byte
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static ObjectInputStream stream(Object obj) throws IOException {
        ByteArrayOutputStream b = new ByteArrayOutputStream();
        ObjectOutputStream o = new ObjectOutputStream(b);
        o.writeObject(obj);
        o.writeByte(7);
        o.flush();
        return new ObjectInputStream(new ByteArrayInputStream(b.toByteArray()));
    }

    public static void read(ObjectInputStream i) throws IOException, ClassNotFoundException {
        /*@ nullable */ Object o = i.readObject();
        int b = i.readUnsignedByte();
        //@ check 0 <= b <= 255;
    }

    public static void filter(ObjectInputStream i) throws IOException, ClassNotFoundException {
        /*@ nullable */ ObjectInputFilter f = i.getObjectInputFilter();
        i.setObjectInputFilter(null);
        f = i.getObjectInputFilter();
        //@ check f == null;
    }

    public static void wrong_read(ObjectInputStream i) throws IOException, ClassNotFoundException {
        /*@ nullable */ Object o = i.readObject();
        int b = i.readUnsignedByte();
        //@ check !(0 <= b <= 255);
    }

    public static void wrong_filter(ObjectInputStream i) throws IOException, ClassNotFoundException {
        /*@ nullable */ ObjectInputFilter f = i.getObjectInputFilter();
        i.setObjectInputFilter(null);
        f = i.getObjectInputFilter();
        //@ check f != null;
    }
}
