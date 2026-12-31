import java.io.*;

public class TestDataOutputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        start();
        wrong_start_1();
        wrong_start_2();
        sizes(5, 6L);
        wrong_sizes_1(5, 6L);
        wrong_sizes_2(5, 6L);
        wrong_sizes_3(5, 6L);
        wrong_sizes_4(5, 6L);
        wrong_sizes_5(5, 6L);
        floats(1.5f, 2.5);
        wrong_floats_1(1.5f, 2.5);
        wrong_floats_2(1.5f, 2.5);
        arrays();
        wrong_arrays_1();
        wrong_arrays_2();
        strings();
        wrong_strings_1();
        wrong_strings_2();
        wrong_strings_3();
        symbolicString("hello");
        wrong_symbolicString("hello");
        close();
        wrong_close();
        System.out.println("DONE");
    }

    public static void start() throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        //-RAC@ check d.isOpen;
        //@ check d.size() == 0;
    }

    public static void sizes(int i, long j) throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.write(i);
        //@ check d.size() == 1;
        d.writeBoolean(true);
        d.writeByte(i);
        //@ check d.size() == 3;
        d.writeShort(i);
        d.writeChar(i);
        //@ check d.size() == 7;
        d.writeInt(i);
        //@ check d.size() == 11;
        d.writeLong(j);
        //@ check d.size() == 19;
    }

    public static void floats(float f, double g) throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.writeFloat(f);
        //@ check d.size() == 4;
        d.writeDouble(g);
        //@ check d.size() == 12;
    }

    public static void arrays() throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.write(new byte[]{ 1, 2, 3 }, 1, 2);
        //@ check d.size() == 2;
        d.flush();
        //@ check d.size() == 2;
    }

    public static void strings() throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.writeBytes("abc");
        //@ check d.size() == 3;
        d.writeChars("abc");
        //@ check d.size() == 9;
        d.writeUTF("abc");
        int n = d.size();
        //@ check 14 <= n <= 20;
    }

    public static void symbolicString(String s) throws IOException {
        //@ assume s.length() <= 1000;
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.writeChars(s);
        //@ check d.size() == 2 * s.length();
    }

    public static void close() throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.writeInt(1);
        d.close();
        //-RAC@ check !d.isOpen;
    }

    public static void wrong_start_1() throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        //-RAC@ check !d.isOpen;
    }

    public static void wrong_start_2() throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        //@ check d.size() != 0;
    }

    public static void wrong_sizes_1(int i, long j) throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.write(i);
        //@ check d.size() != 1;
    }

    public static void wrong_sizes_2(int i, long j) throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.write(i);
        d.writeBoolean(true);
        d.writeByte(i);
        //@ check d.size() != 3;
    }

    public static void wrong_sizes_3(int i, long j) throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.write(i);
        d.writeBoolean(true);
        d.writeByte(i);
        d.writeShort(i);
        d.writeChar(i);
        //@ check d.size() != 7;
    }

    public static void wrong_sizes_4(int i, long j) throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.write(i);
        d.writeBoolean(true);
        d.writeByte(i);
        d.writeShort(i);
        d.writeChar(i);
        d.writeInt(i);
        //@ check d.size() != 11;
    }

    public static void wrong_sizes_5(int i, long j) throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.write(i);
        d.writeBoolean(true);
        d.writeByte(i);
        d.writeShort(i);
        d.writeChar(i);
        d.writeInt(i);
        d.writeLong(j);
        //@ check d.size() != 19;
    }

    public static void wrong_floats_1(float f, double g) throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.writeFloat(f);
        //@ check d.size() != 4;
    }

    public static void wrong_floats_2(float f, double g) throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.writeFloat(f);
        d.writeDouble(g);
        //@ check d.size() != 12;
    }

    public static void wrong_arrays_1() throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.write(new byte[]{ 1, 2, 3 }, 1, 2);
        //@ check d.size() != 2;
    }

    public static void wrong_arrays_2() throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.write(new byte[]{ 1, 2, 3 }, 1, 2);
        d.flush();
        //@ check d.size() != 2;
    }

    public static void wrong_strings_1() throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.writeBytes("abc");
        //@ check d.size() != 3;
    }

    public static void wrong_strings_2() throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.writeBytes("abc");
        d.writeChars("abc");
        //@ check d.size() != 9;
    }

    public static void wrong_strings_3() throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.writeBytes("abc");
        d.writeChars("abc");
        d.writeUTF("abc");
        int n = d.size();
        //@ check !(14 <= n <= 20);
    }

    public static void wrong_symbolicString(String s) throws IOException {
        //@ assume s.length() <= 1000;
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.writeChars(s);
        //@ check !(d.size() == 2 * s.length());
    }

    public static void wrong_close() throws IOException {
        DataOutputStream d = new DataOutputStream(new ByteArrayOutputStream());
        d.writeInt(1);
        d.close();
        //-RAC@ check d.isOpen;
    }
}
