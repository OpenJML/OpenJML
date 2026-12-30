import java.io.*;

public class TestOutputStreamWriter {

    public static void open() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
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
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        //-RAC@ check s.isOpen;
    }

    //-RAC@ requires out.isOpen;
    public static void closesUnderlying(FileOutputStream out) throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(out);
        s.close();
        boolean thrown = false;
        try { out.write(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    //-RAC@ requires out.isOpen;
    public static void wrong_closesUnderlying(FileOutputStream out) throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(out);
        s.close();
        boolean thrown = false;
        try { out.write(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_write() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write(65); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_write() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write(65); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeArray() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write(new char[2]); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeArray() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write(new char[2]); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeRange() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeRange() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeString() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write("abc"); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeString() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write("abc"); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeStringRange() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write("abc", 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeStringRange() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write("abc", 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_append() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append("abc"); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_append() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append("abc"); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_appendNull() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append(null); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendNull() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append(null); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_appendRange() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append("abc", 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendRange() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append("abc", 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_appendChar() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append('x'); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendChar() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append('x'); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_flush() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_flush() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeEmptyArray() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write(new char[0]); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyArray_throws() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write(new char[0]); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeEmptyArray_works() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write(new char[0]); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeEmptyRange() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyRange_throws() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeEmptyRange_works() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeEmptyString() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write(""); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyString_throws() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write(""); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeEmptyString_works() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write(""); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeEmptyStringRange() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write("abc", 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyStringRange_throws() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write("abc", 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeEmptyStringRange_works() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write("abc", 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_appendEmpty() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append(""); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendEmpty_throws() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append(""); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_appendEmpty_works() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append(""); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_appendEmptyRange() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append("abc", 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendEmptyRange_throws() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append("abc", 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_appendEmptyRange_works() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append("abc", 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeStringBadRange() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write("abc", 2, 2); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeStringBadRange_throws() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write("abc", 2, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeStringBadRange_works() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write("abc", 2, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeBadRange() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeBadRange() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_appendBadRange() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append("abc", 2, 9); } catch (Exception e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendBadRange() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append("abc", 2, 9); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_close() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_close() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_getEncoding() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        /*@ nullable */ String r = s.getEncoding();
        //@ check r == null;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_getEncoding() throws IOException {
        OutputStreamWriter s = new OutputStreamWriter(new ByteArrayOutputStream());
        s.close();
        /*@ nullable */ String r = s.getEncoding();
        //@ check !(r == null);
    }

    public static void main(String... args) throws IOException {
        File f = File.createTempFile("TestOutputStreamWriter", null);
        f.deleteOnExit();
        try (FileOutputStream w = new FileOutputStream(f)) { w.write(65); w.write(66); }
        open();
        wrong_openIsOpen();
        closesUnderlying(new FileOutputStream(f));
        wrong_closesUnderlying(new FileOutputStream(f));
        closed_write();
        wrong_closed_write();
        closed_writeArray();
        wrong_closed_writeArray();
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
        closed_writeEmptyArray();
        wrong_closed_writeEmptyArray_throws();
        wrong_closed_writeEmptyArray_works();
        closed_writeEmptyRange();
        wrong_closed_writeEmptyRange_throws();
        wrong_closed_writeEmptyRange_works();
        closed_writeEmptyString();
        wrong_closed_writeEmptyString_throws();
        wrong_closed_writeEmptyString_works();
        closed_writeEmptyStringRange();
        wrong_closed_writeEmptyStringRange_throws();
        wrong_closed_writeEmptyStringRange_works();
        closed_appendEmpty();
        wrong_closed_appendEmpty_throws();
        wrong_closed_appendEmpty_works();
        closed_appendEmptyRange();
        wrong_closed_appendEmptyRange_throws();
        wrong_closed_appendEmptyRange_works();
        closed_writeStringBadRange();
        wrong_closed_writeStringBadRange_throws();
        wrong_closed_writeStringBadRange_works();
        closed_writeBadRange();
        wrong_closed_writeBadRange();
        closed_appendBadRange();
        wrong_closed_appendBadRange();
        closed_close();
        wrong_closed_close();
        closed_getEncoding();
        wrong_closed_getEncoding();
        openCharsets(new ByteArrayOutputStream(), java.nio.charset.StandardCharsets.UTF_8);
        openName(new ByteArrayOutputStream(), "UTF-8");
        System.out.println("END");
    }

    public static void openCharsets(OutputStream o, java.nio.charset.Charset c) throws IOException {
        OutputStreamWriter w = new OutputStreamWriter(o, c), x = new OutputStreamWriter(o, c.newEncoder());
        //-RAC@ check w.isOpen & w.underlyingStream == o;
        //-RAC@ check x.isOpen & x.underlyingStream == o;
    }

    public static void openName(OutputStream o, String n) throws IOException {
        OutputStreamWriter w = new OutputStreamWriter(o, n);
        //-RAC@ check w.isOpen & w.underlyingStream == o;
    }
}
