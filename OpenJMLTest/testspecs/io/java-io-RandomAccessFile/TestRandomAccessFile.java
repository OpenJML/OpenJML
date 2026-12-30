import java.io.*;

public class TestRandomAccessFile {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        seek(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        wrong_seek_1(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        wrong_seek_2(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        wrong_seek_3(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        write(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        wrong_write(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        read(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        wrong_read_1(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        wrong_read_2(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        wrong_read_3(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        wrong_read_4(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        wrong_read_5(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        truncate(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        wrong_truncate(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        closed(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        wrong_closed_1(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        wrong_closed_2(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        badMode();
        wrong_badMode();
        badRange(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        wrong_badRange(new RandomAccessFile(File.createTempFile("abc", null), "rw"));
        System.out.println("DONE");
    }

    public static void seek(RandomAccessFile f) throws IOException {
        f.seek(5);
        long n = f.getFilePointer();
        //@ check n == 5;
        f.writeInt(7);
        n = f.getFilePointer();
        //@ check n == 9;
        f.seek(0);
        int k = f.skipBytes(3);
        n = f.getFilePointer();
        //@ check n == k;
        f.close();
    }

    public static void write(RandomAccessFile f) throws IOException {
        f.seek(0);
        f.write(1);
        f.write(new byte[5]);
        f.write(new byte[5], 1, 2);
        f.writeBoolean(true);
        f.writeLong(1L);
        f.writeDouble(1.0);
        f.writeShort(1);
        long n = f.getFilePointer();
        //@ check n == 27;
        f.close();
    }

    public static void read(RandomAccessFile f) throws IOException {
        f.seek(0);
        f.writeLong(5L);
        f.seek(0);
        byte[] b = new byte[4];
        f.readFully(b);
        long n = f.getFilePointer();
        //@ check n == 4;
        int i = f.readUnsignedByte();
        //@ check 0 <= i <= 255;
        int r = f.read(b, 1, 2);
        //@ check r <= 2;
        r = f.read();
        //@ check -1 <= r <= 255;
        /*@ nullable */ String s = f.readLine();
        long l = f.length();
        //@ check l >= 0;
        f.close();
    }

    public static void truncate(RandomAccessFile f) throws IOException {
        f.seek(9);
        f.setLength(4);
        long n = f.getFilePointer();
        //@ check n == 4;
        f.close();
    }

    public static void closed(RandomAccessFile f) throws IOException {
        f.close();
        boolean thrown = false;
        try { f.length(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { f.seek(0); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badMode() throws IOException {
        boolean thrown = false;
        try { new RandomAccessFile("no-such-file", "w"); } catch (IllegalArgumentException e) { thrown = true; } catch (FileNotFoundException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badRange(RandomAccessFile f) throws IOException {
        boolean thrown = false;
        try { f.write(new byte[3], 1, 3); } catch (IndexOutOfBoundsException e) { thrown = true; } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_seek_1(RandomAccessFile f) throws IOException {
        f.seek(5);
        long n = f.getFilePointer();
        //@ check n != 5;
    }

    public static void wrong_seek_2(RandomAccessFile f) throws IOException {
        f.seek(5);
        long n = f.getFilePointer();
        f.writeInt(7);
        n = f.getFilePointer();
        //@ check n != 9;
    }

    public static void wrong_seek_3(RandomAccessFile f) throws IOException {
        f.seek(5);
        long n = f.getFilePointer();
        f.writeInt(7);
        n = f.getFilePointer();
        f.seek(0);
        int k = f.skipBytes(3);
        n = f.getFilePointer();
        //@ check n != k;
    }

    public static void wrong_write(RandomAccessFile f) throws IOException {
        f.seek(0);
        f.write(1);
        f.write(new byte[5]);
        f.write(new byte[5], 1, 2);
        f.writeBoolean(true);
        f.writeLong(1L);
        f.writeDouble(1.0);
        f.writeShort(1);
        long n = f.getFilePointer();
        //@ check n != 27;
        f.close();
    }

    public static void wrong_read_1(RandomAccessFile f) throws IOException {
        f.seek(0);
        f.writeLong(5L);
        f.seek(0);
        byte[] b = new byte[4];
        f.readFully(b);
        long n = f.getFilePointer();
        //@ check n != 4;
    }

    public static void wrong_read_2(RandomAccessFile f) throws IOException {
        f.seek(0);
        f.writeLong(5L);
        f.seek(0);
        byte[] b = new byte[4];
        f.readFully(b);
        long n = f.getFilePointer();
        int i = f.readUnsignedByte();
        //@ check !(0 <= i <= 255);
    }

    public static void wrong_read_3(RandomAccessFile f) throws IOException {
        f.seek(0);
        f.writeLong(5L);
        f.seek(0);
        byte[] b = new byte[4];
        f.readFully(b);
        long n = f.getFilePointer();
        int i = f.readUnsignedByte();
        int r = f.read(b, 1, 2);
        //@ check !(r <= 2);
    }

    public static void wrong_read_4(RandomAccessFile f) throws IOException {
        f.seek(0);
        f.writeLong(5L);
        f.seek(0);
        byte[] b = new byte[4];
        f.readFully(b);
        long n = f.getFilePointer();
        int i = f.readUnsignedByte();
        int r = f.read(b, 1, 2);
        r = f.read();
        //@ check !(-1 <= r <= 255);
    }

    public static void wrong_read_5(RandomAccessFile f) throws IOException {
        f.seek(0);
        f.writeLong(5L);
        f.seek(0);
        byte[] b = new byte[4];
        f.readFully(b);
        long n = f.getFilePointer();
        int i = f.readUnsignedByte();
        int r = f.read(b, 1, 2);
        r = f.read();
        /*@ nullable */ String s = f.readLine();
        long l = f.length();
        //@ check !(l >= 0);
    }

    public static void wrong_truncate(RandomAccessFile f) throws IOException {
        f.seek(9);
        f.setLength(4);
        long n = f.getFilePointer();
        //@ check n != 4;
        f.close();
    }

    public static void wrong_closed_1(RandomAccessFile f) throws IOException {
        f.close();
        boolean thrown = false;
        try { f.length(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_closed_2(RandomAccessFile f) throws IOException {
        f.close();
        boolean thrown = false;
        try { f.length(); } catch (IOException e) { thrown = true; }
        thrown = false;
        try { f.seek(0); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badMode() throws IOException {
        boolean thrown = false;
        try { new RandomAccessFile("no-such-file", "w"); } catch (IllegalArgumentException e) { thrown = true; } catch (FileNotFoundException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badRange(RandomAccessFile f) throws IOException {
        boolean thrown = false;
        try { f.write(new byte[3], 1, 3); } catch (IndexOutOfBoundsException e) { thrown = true; } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }
}
