import java.io.*;

public class TestOptionalDataException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException, ClassNotFoundException {
        fields(make());
        wrong_length(make());
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static OptionalDataException make() throws IOException, ClassNotFoundException {
        ByteArrayOutputStream b = new ByteArrayOutputStream();
        ObjectOutputStream o = new ObjectOutputStream(b);
        o.writeInt(5);
        o.close();
        try {
            new ObjectInputStream(new ByteArrayInputStream(b.toByteArray())).readObject();
        } catch (OptionalDataException e) {
            return e;
        }
        throw new IOException();
    }

    public static void fields(OptionalDataException e) throws IOException, ClassNotFoundException {
        int n = e.length;
        boolean b = e.eof;
        e.length = 7;
        //@ check e.length == 7 & e.eof == b;
        e.length = n;
        //@ check e.length == n;
    }

    public static void wrong_length(OptionalDataException e) throws IOException, ClassNotFoundException {
        //@ check e.length == 0;
    }
}
