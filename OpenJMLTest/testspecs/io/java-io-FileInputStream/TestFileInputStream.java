import java.io.*;

public class TestFileInputStream {

    public static int[] reads(File f) throws IOException {
        FileInputStream in = new FileInputStream(f.getPath());
        int b = in.read();
        //@ check -1 <= b <= 255;
        byte[] d = new byte[3];
        int n = in.read(d);
        //@ check -1 <= n <= 3;
        int k = in.read(d, 1, 2);
        //@ check -1 <= k <= 2;
        byte[] r = in.readAllBytes();
        //@ check r != null;
        in.close();
        //-RAC@ check !in.isOpen;
        return new int[]{ b, n, k, r.length };
    }

    public static void wrong_read(File f) throws IOException {
        FileInputStream in = new FileInputStream(f.getPath());
        int n = in.read(new byte[3]);
        //@ check n > 3;
        in.close();
    }

    public static void wrong_readRange(File f) throws IOException {
        FileInputStream in = new FileInputStream(f.getPath());
        int k = in.read(new byte[3], 0, 3);
        //@ check k > 3;
        in.close();
    }

    public static void closed_read(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_read(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.read(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readArray(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2]); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readArray(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2]); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readRange(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readRange(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readAll(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.readAllBytes(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readAll(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.readAllBytes(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readN(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.readNBytes(2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readN(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.readNBytes(2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readNRange(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readNRange(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skip(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.skip(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skip(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.skip(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skip0(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.skip(0); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skip0(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.skip(0); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skipN(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skipN(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_available(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.available(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_available(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.available(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_reset(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.reset(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_reset(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.reset(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_transferTo(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.transferTo(new ByteArrayOutputStream()); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_transferTo(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.transferTo(new ByteArrayOutputStream()); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readEmptyArray(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.read(new byte[0]); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readEmptyArray_throws(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.read(new byte[0]); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readEmptyArray_works(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.read(new byte[0]); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readEmptyRange(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readEmptyRange_throws(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readEmptyRange_works(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readN0(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.readNBytes(0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readN0_throws(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.readNBytes(0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readN0_works(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.readNBytes(0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readNEmptyRange(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readNEmptyRange_throws(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_readNEmptyRange_works(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 0, 0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_skipN0(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(0); } catch (Exception e) { thrown = true; }
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_skipN0_throws(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(0); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closed_skipN0_works(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.skipNBytes(0); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readBadRange(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readBadRange(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.read(new byte[2], 1, 2); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readNNegative(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.readNBytes(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readNNegative(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.readNBytes(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_readNBadRange(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_readNBadRange(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.readNBytes(new byte[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_mark(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.mark(5); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_mark(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.mark(5); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_close(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_close(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_markSupported(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        var r = s.markSupported();
        //@ check !r;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_markSupported(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        var r = s.markSupported();
        //@ check !(!r);
    }

    public static void closed_getFD(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.getFD(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_getFD(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.getFD(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_getChannel(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.getChannel(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_getChannel(File f) throws IOException {
        FileInputStream s = new FileInputStream(f);
        s.close();
        boolean thrown = false;
        try { s.getChannel(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void main(String... args) throws IOException {
        File f = File.createTempFile("TestFileInputStream", null);
        f.deleteOnExit();
        try (FileOutputStream out = new FileOutputStream(f)) {
            for (int i = 0; i < 9; i++) out.write(200 + i);
        }
        System.out.println(java.util.Arrays.toString(reads(f)));
        wrong_read(f);
        wrong_readRange(f);
        closed_read(f);
        wrong_closed_read(f);
        closed_readArray(f);
        wrong_closed_readArray(f);
        closed_readRange(f);
        wrong_closed_readRange(f);
        closed_readAll(f);
        wrong_closed_readAll(f);
        closed_readN(f);
        wrong_closed_readN(f);
        closed_readNRange(f);
        wrong_closed_readNRange(f);
        closed_skip(f);
        wrong_closed_skip(f);
        closed_skip0(f);
        wrong_closed_skip0(f);
        closed_skipN(f);
        wrong_closed_skipN(f);
        closed_available(f);
        wrong_closed_available(f);
        closed_reset(f);
        wrong_closed_reset(f);
        closed_transferTo(f);
        wrong_closed_transferTo(f);
        closed_readEmptyArray(f);
        wrong_closed_readEmptyArray_throws(f);
        wrong_closed_readEmptyArray_works(f);
        closed_readEmptyRange(f);
        wrong_closed_readEmptyRange_throws(f);
        wrong_closed_readEmptyRange_works(f);
        closed_readN0(f);
        wrong_closed_readN0_throws(f);
        wrong_closed_readN0_works(f);
        closed_readNEmptyRange(f);
        wrong_closed_readNEmptyRange_throws(f);
        wrong_closed_readNEmptyRange_works(f);
        closed_skipN0(f);
        wrong_closed_skipN0_throws(f);
        wrong_closed_skipN0_works(f);
        closed_readBadRange(f);
        wrong_closed_readBadRange(f);
        closed_readNNegative(f);
        wrong_closed_readNNegative(f);
        closed_readNBadRange(f);
        wrong_closed_readNBadRange(f);
        closed_mark(f);
        wrong_closed_mark(f);
        closed_close(f);
        wrong_closed_close(f);
        closed_markSupported(f);
        wrong_closed_markSupported(f);
        closed_getFD(f);
        wrong_closed_getFD(f);
        closed_getChannel(f);
        wrong_closed_getChannel(f);
        openDescriptor(new FileDescriptor());
        System.out.println("END");
    }

    public static void openDescriptor(FileDescriptor d) throws IOException {
        FileInputStream s = new FileInputStream(d);
        //-RAC@ check s.isOpen;
        boolean m = s.markSupported();
        //@ check !m;
        FileDescriptor e = s.getFD();
        //@ check e == d;
    }
}
