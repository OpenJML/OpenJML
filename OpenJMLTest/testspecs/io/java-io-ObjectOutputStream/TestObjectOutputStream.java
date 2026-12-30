import java.io.*;

public class TestObjectOutputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        write(new ObjectOutputStream(new ByteArrayOutputStream()));
        badVersion(new ObjectOutputStream(new ByteArrayOutputStream()));
        wrong_badVersion(new ObjectOutputStream(new ByteArrayOutputStream()));
        System.out.println("DONE");
    }

    public static void construct() throws IOException {
        ByteArrayOutputStream b = new ByteArrayOutputStream();
        ObjectOutputStream o = new ObjectOutputStream(b);
        //-RAC@ check o.isOpen;
        o.close();
        //-RAC@ check !o.isOpen;
    }

    public static void write(ObjectOutputStream o) throws IOException {
        //-RAC@ assume o.isOpen;
        o.writeInt(5);
        o.writeUTF("a");
        o.writeBoolean(true);
        o.reset();
        o.writeObject("abc");
    }

    public static void badVersion(ObjectOutputStream o) throws IOException {
        boolean thrown = false;
        try { o.useProtocolVersion(3); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_construct_1() throws IOException {
        ByteArrayOutputStream b = new ByteArrayOutputStream();
        ObjectOutputStream o = new ObjectOutputStream(b);
        //-RAC@ check !o.isOpen;
    }

    public static void wrong_construct_2() throws IOException {
        ByteArrayOutputStream b = new ByteArrayOutputStream();
        ObjectOutputStream o = new ObjectOutputStream(b);
        o.close();
        //-RAC@ check o.isOpen;
    }

    public static void wrong_badVersion(ObjectOutputStream o) throws IOException {
        boolean thrown = false;
        try { o.useProtocolVersion(3); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }
}
