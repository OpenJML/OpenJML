import java.io.*;

public class TestCharArrayWriter {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        empty();
        wrong_empty_1();
        wrong_empty_2();
        write();
        wrong_write_1();
        wrong_write_2();
        wrong_write_3();
        wrong_write_4();
        wrong_write_5();
        writeSymbolic('x', 'y');
        wrong_writeSymbolic('x', 'y');
        writeArray();
        wrong_writeArray_1();
        wrong_writeArray_2();
        wrong_writeArray_3();
        writeString();
        wrong_writeString_1();
        wrong_writeString_2();
        wrong_writeString_3();
        badRange();
        wrong_badRange();
        badSize();
        wrong_badSize();
        append();
        wrong_append_1();
        wrong_append_2();
        wrong_append_3();
        wrong_append_4();
        wrong_append_5();
        appendBadRange();
        wrong_appendBadRange();
        string();
        wrong_string_1();
        wrong_string_2();
        reset();
        wrong_reset_1();
        wrong_reset_2();
        writeTo();
        wrong_writeTo();
        closed();
        wrong_closed_1();
        wrong_closed_2();
        wrong_closed_3();
        System.out.println("DONE");
    }

    public static void empty() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        //@ check w.size() == 0;
        char[] a = w.toCharArray();
        //@ check a.length == 0;
    }

    public static void write() throws IOException {
        CharArrayWriter w = new CharArrayWriter(1);
        w.write('a');
        w.write('b');
        //@ check w.size() == 2;
        char[] a = w.toCharArray();
        //@ check a.length == 2;
        //@ check a[0] == 'a';
        //@ check a[1] == 'b';
        char[] b = w.toCharArray();
        //@ check a != b;
    }

    public static void writeSymbolic(char c, char d) throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.append(c).append(d);
        char[] a = w.toCharArray();
        //@ check a[0] == c && a[1] == d;
    }

    public static void writeArray() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write(new char[]{ 'a', 'b', 'c', 'd' }, 1, 2);
        //@ check w.size() == 2;
        char[] a = w.toCharArray();
        //@ check a[0] == 'b';
        //@ check a[1] == 'c';
    }

    public static void writeString() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write("abcd", 1, 2);
        //@ check w.size() == 2;
        char[] a = w.toCharArray();
        //@ check a[0] == 'b';
        //@ check a[1] == 'c';
    }

    public static void badRange() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        boolean thrown = false;
        try { w.write(new char[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badSize() throws IOException {
        boolean thrown = false;
        try { new CharArrayWriter(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void append() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        CharArrayWriter r = w.append("abc");
        //@ check r == w;
        //@ check w.size() == 3;
        w.append(null);
        //@ check w.size() == 7;
        w.append("abcd", 1, 3);
        //@ check w.size() == 9;
        w.append(null, 0, 2);
        //@ check w.size() == 11;
    }

    public static void appendBadRange() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        boolean thrown = false;
        try { w.append("abc", 1, 4); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void string() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write('a');
        w.write('b');
        String s = w.toString();
        //@ check s.length() == 2;
        //@ check s.charAt(0) == 'a';
    }

    public static void reset() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write('a');
        w.reset();
        //@ check w.size() == 0;
        w.write('b');
        char[] a = w.toCharArray();
        //@ check a[0] == 'b';
    }

    public static void writeTo() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write('a');
        CharArrayWriter v = new CharArrayWriter();
        w.writeTo(v);
        //@ check w.size() == 1;
    }

    public static void closed() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write('a');
        w.flush();
        //-RAC@ check w.isOpen;
        w.close();
        //-RAC@ check !w.isOpen;
        w.write('b');
        //@ check w.size() == 2;
    }

    public static void wrong_empty_1() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        //@ check w.size() != 0;
    }

    public static void wrong_empty_2() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        char[] a = w.toCharArray();
        //@ check a.length != 0;
    }

    public static void wrong_write_1() throws IOException {
        CharArrayWriter w = new CharArrayWriter(1);
        w.write('a');
        w.write('b');
        //@ check w.size() != 2;
    }

    public static void wrong_write_2() throws IOException {
        CharArrayWriter w = new CharArrayWriter(1);
        w.write('a');
        w.write('b');
        char[] a = w.toCharArray();
        //@ check a.length != 2;
    }

    public static void wrong_write_3() throws IOException {
        CharArrayWriter w = new CharArrayWriter(1);
        w.write('a');
        w.write('b');
        char[] a = w.toCharArray();
        //@ check !(a[0] == 'a');
    }

    public static void wrong_write_4() throws IOException {
        CharArrayWriter w = new CharArrayWriter(1);
        w.write('a');
        w.write('b');
        char[] a = w.toCharArray();
        //@ check !(a[1] == 'b');
    }

    public static void wrong_write_5() throws IOException {
        CharArrayWriter w = new CharArrayWriter(1);
        w.write('a');
        w.write('b');
        char[] a = w.toCharArray();
        char[] b = w.toCharArray();
        //@ check a == b;
    }

    public static void wrong_writeSymbolic(char c, char d) throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.append(c).append(d);
        char[] a = w.toCharArray();
        //@ check !(a[0] == c && a[1] == d);
    }

    public static void wrong_writeArray_1() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write(new char[]{ 'a', 'b', 'c', 'd' }, 1, 2);
        //@ check w.size() != 2;
    }

    public static void wrong_writeArray_2() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write(new char[]{ 'a', 'b', 'c', 'd' }, 1, 2);
        char[] a = w.toCharArray();
        //@ check !(a[0] == 'b');
    }

    public static void wrong_writeArray_3() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write(new char[]{ 'a', 'b', 'c', 'd' }, 1, 2);
        char[] a = w.toCharArray();
        //@ check !(a[1] == 'c');
    }

    public static void wrong_writeString_1() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write("abcd", 1, 2);
        //@ check w.size() != 2;
    }

    public static void wrong_writeString_2() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write("abcd", 1, 2);
        char[] a = w.toCharArray();
        //@ check !(a[0] == 'b');
    }

    public static void wrong_writeString_3() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write("abcd", 1, 2);
        char[] a = w.toCharArray();
        //@ check !(a[1] == 'c');
    }

    public static void wrong_badRange() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        boolean thrown = false;
        try { w.write(new char[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badSize() throws IOException {
        boolean thrown = false;
        try { new CharArrayWriter(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_append_1() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        CharArrayWriter r = w.append("abc");
        //@ check r != w;
    }

    public static void wrong_append_2() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        CharArrayWriter r = w.append("abc");
        //@ check w.size() != 3;
    }

    public static void wrong_append_3() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        CharArrayWriter r = w.append("abc");
        w.append(null);
        //@ check w.size() != 7;
    }

    public static void wrong_append_4() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        CharArrayWriter r = w.append("abc");
        w.append(null);
        w.append("abcd", 1, 3);
        //@ check w.size() != 9;
    }

    public static void wrong_append_5() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        CharArrayWriter r = w.append("abc");
        w.append(null);
        w.append("abcd", 1, 3);
        w.append(null, 0, 2);
        //@ check w.size() != 11;
    }

    public static void wrong_appendBadRange() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        boolean thrown = false;
        try { w.append("abc", 1, 4); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_string_1() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write('a');
        w.write('b');
        String s = w.toString();
        //@ check s.length() != 2;
    }

    public static void wrong_string_2() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write('a');
        w.write('b');
        String s = w.toString();
        //@ check !(s.charAt(0) == 'a');
    }

    public static void wrong_reset_1() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write('a');
        w.reset();
        //@ check w.size() != 0;
    }

    public static void wrong_reset_2() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write('a');
        w.reset();
        w.write('b');
        char[] a = w.toCharArray();
        //@ check !(a[0] == 'b');
    }

    public static void wrong_writeTo() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write('a');
        CharArrayWriter v = new CharArrayWriter();
        w.writeTo(v);
        //@ check w.size() != 1;
    }

    public static void wrong_closed_1() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write('a');
        w.flush();
        //-RAC@ check !w.isOpen;
    }

    public static void wrong_closed_2() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write('a');
        w.flush();
        w.close();
        //-RAC@ check w.isOpen;
    }

    public static void wrong_closed_3() throws IOException {
        CharArrayWriter w = new CharArrayWriter();
        w.write('a');
        w.flush();
        w.close();
        w.write('b');
        //@ check w.size() != 2;
    }
}
