import java.io.*;

public class TestDataInput {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        read();
        wrong_read_1();
        wrong_read_2();
        wrong_read_3();
        wrong_read_4();
        readLine();
        wrong_readLine();
        badRange();
        wrong_badRange();
        System.out.println("DONE");
    }

    public static void read() throws IOException {
        DataInput d = new DataInputStream(new ByteArrayInputStream(new byte[60]));
        d.readFully(new byte[2]);
        d.readFully(new byte[2], 1, 1);
        int n = d.skipBytes(2);
        //@ check 0 <= n <= 2;
        int b = d.readUnsignedByte();
        //@ check 0 <= b <= 255;
        int s = d.readUnsignedShort();
        //@ check 0 <= s <= 65535;
        d.readBoolean();
        d.readByte();
        d.readShort();
        d.readChar();
        d.readInt();
        d.readLong();
        d.readFloat();
        d.readDouble();
        String u = d.readUTF();
        //@ check u != null;
    }

    public static void readLine() throws IOException {
        DataInput d = new DataInputStream(new ByteArrayInputStream(new byte[0]));
        boolean thrown = false;
        /*@ nullable */ String s = null;
        s = d.readLine();
        //@ check !thrown;
    }

    public static void badRange() throws IOException {
        DataInput d = new DataInputStream(new ByteArrayInputStream(new byte[60]));
        boolean thrown = false;
        try { d.readFully(new byte[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_read_1() throws IOException {
        DataInput d = new DataInputStream(new ByteArrayInputStream(new byte[60]));
        d.readFully(new byte[2]);
        d.readFully(new byte[2], 1, 1);
        int n = d.skipBytes(2);
        //@ check !(0 <= n <= 2);
    }

    public static void wrong_read_2() throws IOException {
        DataInput d = new DataInputStream(new ByteArrayInputStream(new byte[60]));
        d.readFully(new byte[2]);
        d.readFully(new byte[2], 1, 1);
        int n = d.skipBytes(2);
        int b = d.readUnsignedByte();
        //@ check !(0 <= b <= 255);
    }

    public static void wrong_read_3() throws IOException {
        DataInput d = new DataInputStream(new ByteArrayInputStream(new byte[60]));
        d.readFully(new byte[2]);
        d.readFully(new byte[2], 1, 1);
        int n = d.skipBytes(2);
        int b = d.readUnsignedByte();
        int s = d.readUnsignedShort();
        //@ check !(0 <= s <= 65535);
    }

    public static void wrong_read_4() throws IOException {
        DataInput d = new DataInputStream(new ByteArrayInputStream(new byte[60]));
        d.readFully(new byte[2]);
        d.readFully(new byte[2], 1, 1);
        int n = d.skipBytes(2);
        int b = d.readUnsignedByte();
        int s = d.readUnsignedShort();
        d.readBoolean();
        d.readByte();
        d.readShort();
        d.readChar();
        d.readInt();
        d.readLong();
        d.readFloat();
        d.readDouble();
        String u = d.readUTF();
        //@ check u == null;
    }

    public static void wrong_readLine() throws IOException {
        DataInput d = new DataInputStream(new ByteArrayInputStream(new byte[0]));
        boolean thrown = false;
        /*@ nullable */ String s = null;
        s = d.readLine();
        //@ check thrown;
    }

    public static void wrong_badRange() throws IOException {
        DataInput d = new DataInputStream(new ByteArrayInputStream(new byte[60]));
        boolean thrown = false;
        try { d.readFully(new byte[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }
}
