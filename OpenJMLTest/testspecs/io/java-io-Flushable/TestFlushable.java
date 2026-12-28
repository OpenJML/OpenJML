import java.io.*;

public class TestFlushable {

    // flush() may change the state of the Flushable, but of nothing else
    public static int flush(Flushable f, int[] a) throws IOException {
        int k = a.length > 0 ? a[0] : 0;
        f.flush();
        //@ check a.length > 0 ==> a[0] == k;
        return k;
    }

    // The only checked exception is an IOException
    public static void exception(Flushable f) {
        boolean thrown = false;
        try { f.flush(); } catch (IOException e) { thrown = true; }
    }

    public static void wrong_closed_neverThrows(Flushable f) {
        boolean thrown = false;
        try { f.flush(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_open_alwaysThrows(Flushable f) {
        boolean thrown = false;
        try { f.flush(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void main(String... args) throws IOException {
        System.out.println(flush(new StringWriter(), new int[]{ 5 }));
        Writer w = Writer.nullWriter();
        w.close();
        exception(w);
        wrong_closed_neverThrows(w);
        wrong_open_alwaysThrows(new StringWriter());
        System.out.println("END");
    }
}
