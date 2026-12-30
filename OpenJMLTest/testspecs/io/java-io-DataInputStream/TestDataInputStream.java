import java.io.*;

public class TestDataInputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        bytes();
        wrong_bytes_1();
        wrong_bytes_2();
        wrong_bytes_3();
        wrong_bytes_4();
        wrong_bytes_5();
        shorts();
        wrong_shorts_1();
        wrong_shorts_2();
        wrong_shorts_3();
        ints();
        wrong_ints_1();
        wrong_ints_2();
        longs();
        wrong_longs();
        floats();
        wrong_floats();
        eof();
        wrong_eof();
        full();
        wrong_full_1();
        wrong_full_2();
        fullRange();
        wrong_fullRange_1();
        wrong_fullRange_2();
        fullEof();
        wrong_fullEof();
        fullRangeEof();
        wrong_fullRangeEof();
        skipBytes();
        wrong_skipBytes_1();
        wrong_skipBytes_2();
        read();
        wrong_read_1();
        wrong_read_2();
        text();
        wrong_text_1();
        wrong_text_2();
        utfEof();
        wrong_utfEof();
        line(new byte[]{ 'a', '\n', 'b' });
        System.out.println("DONE");
    }

    public static void bytes() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ -1, -1, 1, 0 }));
        //-RAC@ check d.isOpen;
        byte a = d.readByte();
        //@ check a == -1;
        int b = d.readUnsignedByte();
        //@ check b == 255;
        boolean c = d.readBoolean();
        //@ check c;
        boolean e = d.readBoolean();
        //@ check !e;
    }

    public static void shorts() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ -1, 2, -1, 2, 0, 97 }));
        short a = d.readShort();
        //@ check a == -254;
        int b = d.readUnsignedShort();
        //@ check b == 65282;
        char c = d.readChar();
        //@ check c == 'a';
    }

    public static void ints() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 0, 1, 2, 3, -1, -1, -1, -1 }));
        int a = d.readInt();
        //@ check a == 66051;
        int b = d.readInt();
        //@ check b == -1;
    }

    public static void longs() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 0, 0, 0, 1, 0, 0, 0, 2 }));
        long a = d.readLong();
        //@ check a == 4294967298L;
    }

    public static void floats() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[12]));
        d.readFloat();
        d.readDouble();
        boolean thrown = false;
        try { d.readByte(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void eof() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[3]));
        boolean thrown = false;
        try { d.readInt(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void full() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3, 4, 5 }));
        byte[] b = new byte[2];
        d.readFully(b);
        //@ check b[0] == 1;
        //@ check b[1] == 2;
    }

    public static void fullRange() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3, 4, 5 }));
        byte[] c = new byte[3];
        d.readFully(c, 1, 2);
        //@ check c[0] == 0;
        //@ check c[2] == 2;
    }

    public static void fullEof() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3, 4, 5 }));
        boolean thrown = false;
        try { d.readFully(new byte[6]); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void fullRangeEof() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3, 4, 5 }));
        boolean thrown = false;
        try { d.readFully(new byte[7], 1, 6); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void skipBytes() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3, 4, 5 }));
        int n = d.skipBytes(2);
        //@ check 0 <= n <= 2;
        int m = d.skipBytes(-1);
        //@ check m == 0;
    }

    public static void read() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3, 4, 5 }));
        int n = d.read(new byte[2]);
        //@ check -1 <= n <= 2;
        int m = d.read(new byte[3], 1, 1);
        //@ check -1 <= m <= 1;
    }

    public static void text() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 0, 1, 97, 98 }));
        String s = d.readUTF();
        //@ check s.length() <= 2;
        String t = DataInputStream.readUTF(new DataInputStream(new ByteArrayInputStream(new byte[]{ 0, 1, 97 })));
        //@ check t != null;
    }

    public static void utfEof() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 0 }));
        boolean thrown = false;
        try { d.readUTF(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_bytes_1() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ -1, -1, 1, 0 }));
        //-RAC@ check !d.isOpen;
    }

    public static void wrong_bytes_2() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ -1, -1, 1, 0 }));
        byte a = d.readByte();
        //@ check a != -1;
    }

    public static void wrong_bytes_3() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ -1, -1, 1, 0 }));
        byte a = d.readByte();
        int b = d.readUnsignedByte();
        //@ check b != 255;
    }

    public static void wrong_bytes_4() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ -1, -1, 1, 0 }));
        byte a = d.readByte();
        int b = d.readUnsignedByte();
        boolean c = d.readBoolean();
        //@ check !c;
    }

    public static void wrong_bytes_5() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ -1, -1, 1, 0 }));
        byte a = d.readByte();
        int b = d.readUnsignedByte();
        boolean c = d.readBoolean();
        boolean e = d.readBoolean();
        //@ check e;
    }

    public static void wrong_shorts_1() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ -1, 2, -1, 2, 0, 97 }));
        short a = d.readShort();
        //@ check a != -254;
    }

    public static void wrong_shorts_2() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ -1, 2, -1, 2, 0, 97 }));
        short a = d.readShort();
        int b = d.readUnsignedShort();
        //@ check b != 65282;
    }

    public static void wrong_shorts_3() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ -1, 2, -1, 2, 0, 97 }));
        short a = d.readShort();
        int b = d.readUnsignedShort();
        char c = d.readChar();
        //@ check !(c == 'a');
    }

    public static void wrong_ints_1() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 0, 1, 2, 3, -1, -1, -1, -1 }));
        int a = d.readInt();
        //@ check a != 66051;
    }

    public static void wrong_ints_2() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 0, 1, 2, 3, -1, -1, -1, -1 }));
        int a = d.readInt();
        int b = d.readInt();
        //@ check b != -1;
    }

    public static void wrong_longs() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 0, 0, 0, 1, 0, 0, 0, 2 }));
        long a = d.readLong();
        //@ check a != 4294967298L;
    }

    public static void wrong_floats() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[12]));
        d.readFloat();
        d.readDouble();
        boolean thrown = false;
        try { d.readByte(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_eof() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[3]));
        boolean thrown = false;
        try { d.readInt(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_full_1() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3, 4, 5 }));
        byte[] b = new byte[2];
        d.readFully(b);
        //@ check b[0] != 1;
    }

    public static void wrong_full_2() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3, 4, 5 }));
        byte[] b = new byte[2];
        d.readFully(b);
        //@ check b[1] != 2;
    }

    public static void wrong_fullRange_1() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3, 4, 5 }));
        byte[] c = new byte[3];
        d.readFully(c, 1, 2);
        //@ check c[0] != 0;
    }

    public static void wrong_fullRange_2() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3, 4, 5 }));
        byte[] c = new byte[3];
        d.readFully(c, 1, 2);
        //@ check c[2] != 2;
    }

    public static void wrong_fullEof() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3, 4, 5 }));
        boolean thrown = false;
        try { d.readFully(new byte[6]); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_fullRangeEof() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3, 4, 5 }));
        boolean thrown = false;
        try { d.readFully(new byte[7], 1, 6); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_skipBytes_1() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3, 4, 5 }));
        int n = d.skipBytes(2);
        //@ check !(0 <= n <= 2);
    }

    public static void wrong_skipBytes_2() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3, 4, 5 }));
        int n = d.skipBytes(2);
        int m = d.skipBytes(-1);
        //@ check m != 0;
    }

    public static void wrong_read_1() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3, 4, 5 }));
        int n = d.read(new byte[2]);
        //@ check !(-1 <= n <= 2);
    }

    public static void wrong_read_2() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 1, 2, 3, 4, 5 }));
        int n = d.read(new byte[2]);
        int m = d.read(new byte[3], 1, 1);
        //@ check !(-1 <= m <= 1);
    }

    public static void wrong_text_1() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 0, 1, 97, 98 }));
        String s = d.readUTF();
        //@ check !(s.length() <= 2);
    }

    public static void wrong_text_2() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 0, 1, 97, 98 }));
        String s = d.readUTF();
        String t = DataInputStream.readUTF(new DataInputStream(new ByteArrayInputStream(new byte[]{ 0, 1, 97 })));
        //@ check t == null;
    }

    public static void wrong_utfEof() throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(new byte[]{ 0 }));
        boolean thrown = false;
        try { d.readUTF(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void line(byte[] b) throws IOException {
        DataInputStream d = new DataInputStream(new ByteArrayInputStream(b));
        /*@ nullable */ String s = d.readLine();
        //+RAC@ check s.equals("a");
        /*@ nullable */ String t = d.readLine();
        //+RAC@ check t.equals("b");
        /*@ nullable */ String u = d.readLine();
        //+RAC@ check u == null;
    }
}
