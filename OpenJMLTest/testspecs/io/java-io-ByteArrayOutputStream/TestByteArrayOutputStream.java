import java.io.*;

@SuppressWarnings("deprecation") // toString(int)
public class TestByteArrayOutputStream {

    public static int[] open() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        //-RAC@ check s.isOpen & !s.wasClosed;
        s.write(1);
        s.write(new byte[2], 0, 2);
        int n = s.size();
        //@ check n >= 0;
        byte[] b = s.toByteArray();
        //@ check b != null;
        return new int[]{ n, b.length };
    }

    public static int[] closed() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.write(1);
        boolean thrown = false;
        try { s.close(); s.write(2); s.write(new byte[2], 0, 2); s.close(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen & s.wasClosed;
        int n = s.size();
        s.reset();
        return new int[]{ n, s.toByteArray().length };
    }

    public static void wrong_closedSize() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        s.write(2);
        int n = s.size();
        //@ check n < 0;
    }

    public static void closed_write() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(1); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_write() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(1); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_writeRange() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeRange() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_writeEmptyRange() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyRange() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_writeBytes() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.writeBytes(new byte[2]); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeBytes() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.writeBytes(new byte[2]); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_reset() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.reset(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_reset() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.reset(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_toByteArray() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.toByteArray(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_toByteArray() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.toByteArray(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_toString() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.toString(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_toString() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.toString(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_toStringHibyte() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.toString(0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_toStringHibyte() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.toString(0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_toStringCharset(java.nio.charset.Charset cs) throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.toString(cs); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_toStringCharset(java.nio.charset.Charset cs) throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.toString(cs); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_toStringName() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.toString("UTF-8"); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_toStringName_throws() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.toString("UTF-8"); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_toStringName_works() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.toString("UTF-8"); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeArray() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2]); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeArray_throws() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2]); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeArray_works() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2]); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_flush() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_flush_throws() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_flush_works() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.flush(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeTo() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.writeTo(new ByteArrayOutputStream()); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeTo_throws() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.writeTo(new ByteArrayOutputStream()); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_writeTo_works() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.writeTo(new ByteArrayOutputStream()); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_writeBadRange() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeBadRange() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.write(new byte[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_size() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        var r = s.size();
        //@ check r >= 0;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_size() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        var r = s.size();
        //@ check !(r >= 0);
    }

    public static void closed_close() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_close() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void main(String... args) throws IOException {
        System.out.println(java.util.Arrays.toString(open()));
        System.out.println(java.util.Arrays.toString(closed()));
        wrong_closedSize();
        closed_write();
        wrong_closed_write();
        closed_writeRange();
        wrong_closed_writeRange();
        closed_writeEmptyRange();
        wrong_closed_writeEmptyRange();
        closed_writeBytes();
        wrong_closed_writeBytes();
        closed_reset();
        wrong_closed_reset();
        closed_toByteArray();
        wrong_closed_toByteArray();
        closed_toString();
        wrong_closed_toString();
        closed_toStringHibyte();
        wrong_closed_toStringHibyte();
        closed_toStringCharset(java.nio.charset.StandardCharsets.UTF_8);
        wrong_closed_toStringCharset(java.nio.charset.StandardCharsets.UTF_8);
        closed_toStringName();
        wrong_closed_toStringName_throws();
        wrong_closed_toStringName_works();
        closed_writeArray();
        wrong_closed_writeArray_throws();
        wrong_closed_writeArray_works();
        closed_flush();
        wrong_closed_flush_throws();
        wrong_closed_flush_works();
        closed_writeTo();
        wrong_closed_writeTo_throws();
        wrong_closed_writeTo_works();
        closed_writeBadRange();
        wrong_closed_writeBadRange();
        closed_size();
        wrong_closed_size();
        closed_close();
        wrong_closed_close();
        System.out.println("END");
    }
}
