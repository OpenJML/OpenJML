import java.io.*;

public class TestStringWriter {

    public static void open() throws IOException {
        StringWriter s = new StringWriter();
        //-RAC@ check s.isOpen;
        s.write(65);
        s.write(new char[2], 0, 2);
        s.write("abc");
        s.append('x');
        //-RAC@ check s.isOpen;
        s.flush();
        //-RAC@ check s.isOpen;
        s.close();
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_openIsOpen() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        //-RAC@ check s.isOpen;
    }

    public static void badSize() throws IOException {
        boolean thrown = false;
        try { new StringWriter(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_appendResult() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        var r = s.append("abc");
        //@ check r == s;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendResult() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        var r = s.append("abc");
        //@ check !(r == s);
    }

    public static void closed_write() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write(65); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_write() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write(65); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_writeRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 0, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 0, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_writeString() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write("abc"); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeString() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write("abc"); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_writeStringRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write("abc", 0, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeStringRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write("abc", 0, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_append() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.append("abc"); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_append() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.append("abc"); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_appendNull() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.append(null); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendNull() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.append(null); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_appendRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.append("abc", 0, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.append("abc", 0, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_appendChar() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.append('x'); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendChar() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.append('x'); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_flush() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_flush() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_writeEmptyRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_writeEmptyString() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write(""); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyString() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write(""); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_writeEmptyStringRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write("abc", 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyStringRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write("abc", 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_appendEmpty() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.append(""); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendEmpty() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.append(""); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_appendEmptyRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.append("abc", 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendEmptyRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.append("abc", 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_toString() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.toString(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_toString() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.toString(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_getBuffer() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.getBuffer(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_getBuffer() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.getBuffer(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_writeArray() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write(new char[2]); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeArray_throws() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write(new char[2]); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeArray_works() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write(new char[2]); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeEmptyArray() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write(new char[0]); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyArray_throws() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write(new char[0]); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeEmptyArray_works() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write(new char[0]); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeBadRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeBadRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeStringBadRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write("abc", 2, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeStringBadRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.write("abc", 2, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_appendBadRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.append("abc", 2, 9); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendBadRange() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.append("abc", 2, 9); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_close() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_close() throws IOException {
        StringWriter s = new StringWriter();
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void main(String... args) throws IOException {
        open();
        wrong_openIsOpen();
        badSize();
        closed_appendResult();
        wrong_closed_appendResult();
        closed_write();
        wrong_closed_write();
        closed_writeRange();
        wrong_closed_writeRange();
        closed_writeString();
        wrong_closed_writeString();
        closed_writeStringRange();
        wrong_closed_writeStringRange();
        closed_append();
        wrong_closed_append();
        closed_appendNull();
        wrong_closed_appendNull();
        closed_appendRange();
        wrong_closed_appendRange();
        closed_appendChar();
        wrong_closed_appendChar();
        closed_flush();
        wrong_closed_flush();
        closed_writeEmptyRange();
        wrong_closed_writeEmptyRange();
        closed_writeEmptyString();
        wrong_closed_writeEmptyString();
        closed_writeEmptyStringRange();
        wrong_closed_writeEmptyStringRange();
        closed_appendEmpty();
        wrong_closed_appendEmpty();
        closed_appendEmptyRange();
        wrong_closed_appendEmptyRange();
        closed_toString();
        wrong_closed_toString();
        closed_getBuffer();
        wrong_closed_getBuffer();
        closed_writeArray();
        wrong_closed_writeArray_throws();
        wrong_closed_writeArray_works();
        closed_writeEmptyArray();
        wrong_closed_writeEmptyArray_throws();
        wrong_closed_writeEmptyArray_works();
        closed_writeBadRange();
        wrong_closed_writeBadRange();
        closed_writeStringBadRange();
        wrong_closed_writeStringBadRange();
        closed_appendBadRange();
        wrong_closed_appendBadRange();
        closed_close();
        wrong_closed_close();
        contents();
        contentsChar('q');
        contentsArray('a', 'b');
        contentsNull();
        buffer();
        wrong_contents(new StringWriter());
        System.out.println("END");
    }

    public static void contents() throws IOException {
        StringWriter s = new StringWriter();
        s.write("ab");
        s.append('c').append("de", 1, 2);
        s.write("xyz", 1, 1);
        String t = s.toString();
        //@ check t.length() == 5;
        //@ check t.charAt(0) == 'a' & t.charAt(1) == 'b' & t.charAt(2) == 'c' & t.charAt(3) == 'e' & t.charAt(4) == 'y';
    }

    public static void contentsChar(char c) throws IOException {
        StringWriter s = new StringWriter();
        String e = s.toString();
        s.write(c);
        String t = s.toString();
        //@ check e.length() == 0 & t.length() == 1;
        //@ check t.charAt(0) == c;
    }

    public static void contentsArray(char a, char b) throws IOException {
        StringWriter s = new StringWriter();
        s.write(new char[]{ a, b }, 1, 1);
        String t = s.toString();
        //@ check t.length() == 1;
        //@ check t.charAt(0) == b;
    }

    public static void contentsNull() throws IOException {
        StringWriter s = new StringWriter();
        s.append(null);
        String t = s.toString();
        //@ check t.length() == 4;
        //@ check t.charAt(0) == 'n';
    }

    public static void buffer() throws IOException {
        StringWriter s = new StringWriter();
        s.write("ab");
        StringBuffer b = s.getBuffer();
        b.append('c'); // also written to s
        String t = s.toString();
        StringBuffer c = s.getBuffer();
        //@ check b == c & t.length() == 3;
        //@ check t.charAt(2) == 'c';
    }

    public static void wrong_contents(StringWriter s) throws IOException {
        s.write("ab");
        String t = s.toString();
        //@ check t.length() == 3;
    }
}
