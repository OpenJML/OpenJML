import java.io.*;

public class TestFileWriter {

    public static void open(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        //-RAC@ check s.isOpen;
        s.write(65);
        s.close();
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_open(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        //-RAC@ check !s.isOpen;
    }

    public static void closed_write(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write(65); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_write(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write(65); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeArray(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write(new char[2]); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeArray(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write(new char[2]); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeRange(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeRange(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeString(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write("abc"); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeString(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write("abc"); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeStringRange(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write("abc", 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeStringRange(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write("abc", 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_append(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.append("abc"); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_append(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.append("abc"); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_appendNull(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.append(null); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendNull(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.append(null); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_appendRange(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.append("abc", 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendRange(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.append("abc", 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_appendChar(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.append('x'); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendChar(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.append('x'); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_flush(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_flush(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeEmptyArray(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write(new char[0]); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyArray_throws(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write(new char[0]); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeEmptyArray_works(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write(new char[0]); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeEmptyRange(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyRange_throws(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeEmptyRange_works(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeEmptyString(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write(""); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyString_throws(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write(""); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeEmptyString_works(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write(""); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeEmptyStringRange(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write("abc", 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyStringRange_throws(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write("abc", 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeEmptyStringRange_works(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write("abc", 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_appendEmpty(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.append(""); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendEmpty_throws(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.append(""); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_appendEmpty_works(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.append(""); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_appendEmptyRange(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.append("abc", 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendEmptyRange_throws(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.append("abc", 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_appendEmptyRange_works(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.append("abc", 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeStringBadRange(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write("abc", 2, 2); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeStringBadRange_throws(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write("abc", 2, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeStringBadRange_works(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write("abc", 2, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeBadRange(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeBadRange(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.write(new char[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_appendBadRange(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.append("abc", 2, 9); } catch (Exception e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendBadRange(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.append("abc", 2, 9); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_close(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_close(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_getEncoding(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        /*@ nullable */ String r = s.getEncoding();
        //@ check r == null;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_getEncoding(File f) throws IOException {
        FileWriter s = new FileWriter(f);
        s.close();
        /*@ nullable */ String r = s.getEncoding();
        //@ check !(r == null);
    }

    public static void main(String... args) throws IOException {
        File f = File.createTempFile("TestFileWriter", null);
        f.deleteOnExit();
        try (FileOutputStream w = new FileOutputStream(f)) { w.write(65); w.write(66); }
        open(f);
        wrong_open(f);
        closed_write(f);
        wrong_closed_write(f);
        closed_writeArray(f);
        wrong_closed_writeArray(f);
        closed_writeRange(f);
        wrong_closed_writeRange(f);
        closed_writeString(f);
        wrong_closed_writeString(f);
        closed_writeStringRange(f);
        wrong_closed_writeStringRange(f);
        closed_append(f);
        wrong_closed_append(f);
        closed_appendNull(f);
        wrong_closed_appendNull(f);
        closed_appendRange(f);
        wrong_closed_appendRange(f);
        closed_appendChar(f);
        wrong_closed_appendChar(f);
        closed_flush(f);
        wrong_closed_flush(f);
        closed_writeEmptyArray(f);
        wrong_closed_writeEmptyArray_throws(f);
        wrong_closed_writeEmptyArray_works(f);
        closed_writeEmptyRange(f);
        wrong_closed_writeEmptyRange_throws(f);
        wrong_closed_writeEmptyRange_works(f);
        closed_writeEmptyString(f);
        wrong_closed_writeEmptyString_throws(f);
        wrong_closed_writeEmptyString_works(f);
        closed_writeEmptyStringRange(f);
        wrong_closed_writeEmptyStringRange_throws(f);
        wrong_closed_writeEmptyStringRange_works(f);
        closed_appendEmpty(f);
        wrong_closed_appendEmpty_throws(f);
        wrong_closed_appendEmpty_works(f);
        closed_appendEmptyRange(f);
        wrong_closed_appendEmptyRange_throws(f);
        wrong_closed_appendEmptyRange_works(f);
        closed_writeStringBadRange(f);
        wrong_closed_writeStringBadRange_throws(f);
        wrong_closed_writeStringBadRange_works(f);
        closed_writeBadRange(f);
        wrong_closed_writeBadRange(f);
        closed_appendBadRange(f);
        wrong_closed_appendBadRange(f);
        closed_close(f);
        wrong_closed_close(f);
        closed_getEncoding(f);
        wrong_closed_getEncoding(f);
        openNames(temp().getPath(), java.nio.charset.StandardCharsets.UTF_8);
        openFiles(temp(), java.nio.charset.StandardCharsets.UTF_8);
        openDescriptor(new FileDescriptor());
        System.out.println("END");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static File temp() throws IOException {
        File f = File.createTempFile("TestFileWriter", null);
        f.deleteOnExit();
        return f;
    }

    public static void openNames(String n, java.nio.charset.Charset c) throws IOException {
        FileWriter r = new FileWriter(n), s = new FileWriter(n, true), t = new FileWriter(n, c), u = new FileWriter(n, c, true);
        //-RAC@ check r.isOpen & s.isOpen & t.isOpen & u.isOpen;
        r.close();
        //-RAC@ check !r.isOpen & s.isOpen;
        s.close();
        t.close();
        u.close();
    }

    public static void openFiles(File f, java.nio.charset.Charset c) throws IOException {
        FileWriter s = new FileWriter(f, true), t = new FileWriter(f, c), u = new FileWriter(f, c, true);
        //-RAC@ check s.isOpen & t.isOpen & u.isOpen;
        s.close();
        t.close();
        u.close();
        //-RAC@ check !s.isOpen & !t.isOpen & !u.isOpen;
    }

    public static void openDescriptor(FileDescriptor d) throws IOException {
        FileWriter s = new FileWriter(d);
        //-RAC@ check s.isOpen;
    }
}
