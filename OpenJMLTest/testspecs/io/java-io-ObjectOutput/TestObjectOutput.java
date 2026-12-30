import java.io.*;

public class TestObjectOutput {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        write(new ObjectOutputStream(new ByteArrayOutputStream()));
        wrong_write(new ObjectOutputStream(new ByteArrayOutputStream()));
        badRange(new ObjectOutputStream(new ByteArrayOutputStream()));
        wrong_badRange(new ObjectOutputStream(new ByteArrayOutputStream()));
        object(new ObjectOutputStream(new ByteArrayOutputStream()));
        wrong_object(new ObjectOutputStream(new ByteArrayOutputStream()));
        System.out.println("DONE");
    }

    public static void write(ObjectOutput o) throws Exception {
        byte[] b = { 1, 2 };
        o.write(1);
        o.write(b);
        o.write(b, 1, 1);
        o.writeInt(5);
        o.flush();
        //@ check b[1] == 2;
        o.close();
    }

    public static void badRange(ObjectOutput o) throws Exception {
        boolean thrown = false;
        try { o.write(new byte[3], 2, 2); } catch (IndexOutOfBoundsException e) { thrown = true; } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void object(ObjectOutput o) throws Exception {
        o.writeObject("x");
        o.writeObject(null);
        //@ check o != null;
    }

    public static void wrong_write(ObjectOutput o) throws Exception {
        byte[] b = { 1, 2 };
        o.write(1);
        o.write(b);
        o.write(b, 1, 1);
        o.writeInt(5);
        o.flush();
        //@ check b[1] != 2;
        o.close();
    }

    public static void wrong_badRange(ObjectOutput o) throws Exception {
        boolean thrown = false;
        try { o.write(new byte[3], 2, 2); } catch (IndexOutOfBoundsException e) { thrown = true; } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_object(ObjectOutput o) throws Exception {
        o.writeObject("x");
        o.writeObject(null);
        //@ check o == null;
    }
}
