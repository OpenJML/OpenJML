import java.io.*;

public class TestDataOutput {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        write();
        wrong_write();
        badRange();
        wrong_badRange();
        System.out.println("DONE");
    }

    public static void write() throws IOException {
        DataOutput d = new DataOutputStream(new ByteArrayOutputStream());
        d.write(1);
        d.write(new byte[]{ 1, 2 });
        d.write(new byte[]{ 1, 2, 3 }, 1, 2);
        d.writeBoolean(true);
        d.writeByte(1);
        d.writeShort(1);
        d.writeChar('a');
        d.writeInt(1);
        d.writeLong(1L);
        d.writeFloat(1.0f);
        d.writeDouble(1.0);
        d.writeBytes("ab");
        d.writeChars("ab");
        d.writeUTF("ab");
        //@ check d != null;
    }

    public static void badRange() throws IOException {
        DataOutput d = new DataOutputStream(new ByteArrayOutputStream());
        boolean thrown = false;
        try { d.write(new byte[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_write() throws IOException {
        DataOutput d = new DataOutputStream(new ByteArrayOutputStream());
        d.write(1);
        d.write(new byte[]{ 1, 2 });
        d.write(new byte[]{ 1, 2, 3 }, 1, 2);
        d.writeBoolean(true);
        d.writeByte(1);
        d.writeShort(1);
        d.writeChar('a');
        d.writeInt(1);
        d.writeLong(1L);
        d.writeFloat(1.0f);
        d.writeDouble(1.0);
        d.writeBytes("ab");
        d.writeChars("ab");
        d.writeUTF("ab");
        //@ check d == null;
    }

    public static void wrong_badRange() throws IOException {
        DataOutput d = new DataOutputStream(new ByteArrayOutputStream());
        boolean thrown = false;
        try { d.write(new byte[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }
}
