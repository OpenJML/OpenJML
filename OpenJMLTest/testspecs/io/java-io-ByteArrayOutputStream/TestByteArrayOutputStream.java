import java.io.*;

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

    public static void wrong_closedThrows() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        boolean thrown = false;
        try { s.close(); s.write(2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closedSize() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        s.write(2);
        int n = s.size();
        //@ check n < 0;
    }

    public static void main(String... args) throws IOException {
        System.out.println(java.util.Arrays.toString(open()));
        System.out.println(java.util.Arrays.toString(closed()));
        wrong_closedThrows();
        wrong_closedSize();
        System.out.println("END");
    }
}
