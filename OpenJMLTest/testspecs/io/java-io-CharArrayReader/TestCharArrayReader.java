import java.io.*;

public class TestCharArrayReader {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        read();
        wrong_read_1();
        wrong_read_2();
        wrong_read_3();
        readSymbolic(new char[]{ 'x', 'y', 'z' });
        wrong_readSymbolic(new char[]{ 'x', 'y', 'z' });
        range();
        wrong_range_1();
        wrong_range_2();
        wrong_range_3();
        longRange();
        wrong_longRange();
        readArray();
        wrong_readArray_1();
        wrong_readArray_2();
        wrong_readArray_3();
        wrong_readArray_4();
        wrong_readArray_5();
        wrong_readArray_6();
        readArrayBadRange();
        wrong_readArrayBadRange();
        readBuffer(java.nio.CharBuffer.allocate(2));
        wrong_readBuffer(java.nio.CharBuffer.allocate(2));
        skip(2);
        wrong_skip_1(2);
        wrong_skip_2(2);
        wrong_skip_3(2);
        ready();
        wrong_ready_1();
        wrong_ready_2();
        markReset();
        wrong_markReset_1();
        wrong_markReset_2();
        resetToStart();
        wrong_resetToStart();
        badOffset();
        wrong_badOffset();
        badLength();
        wrong_badLength();
        closed();
        wrong_closed_1();
        wrong_closed_2();
        wrong_closed_3();
        closed_ready();
        wrong_closed_ready();
        System.out.println("DONE");
    }

    public static void read() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b' });
        int a = r.read(), b = r.read(), c = r.read();
        //@ check a == 'a';
        //@ check b == 'b';
        //@ check c == -1;
    }

    public static void readSymbolic(char[] data) throws IOException {
        //@ assume data.length > 2;
        CharArrayReader r = new CharArrayReader(data);
        r.skip(1);
        int c = r.read();
        //@ check c == data[1];
    }

    public static void range() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c', 'd' }, 1, 2);
        int a = r.read(), b = r.read(), c = r.read();
        //@ check a == 'b';
        //@ check b == 'c';
        //@ check c == -1;
    }

    public static void longRange() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b' }, 1, 100);
        r.read();
        int c = r.read();
        //@ check c == -1;
    }

    public static void readArray() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        char[] buf = new char[5];
        int n = r.read(buf, 1, 4);
        //@ check n == 3;
        //@ check buf[0] == 0;
        //@ check buf[1] == 'a';
        //@ check buf[3] == 'c';
        int m = r.read(buf, 0, 1);
        //@ check m == -1;
        int z = r.read(buf, 0, 0);
        //@ check z == 0;
    }

    public static void readArrayBadRange() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        boolean thrown = false;
        try { r.read(new char[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void readBuffer(java.nio.CharBuffer cb) throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        int n = r.read(cb);
        //@ check n >= -1;
    }

    public static void skip(long n) throws IOException {
        //@ assume 0 <= n <= 3;
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        long k = r.skip(n);
        //@ check k == n;
        long rest = r.skip(10);
        //@ check rest == 3 - n;
        long none = r.skip(-1);
        //@ check none == 0;
    }

    public static void ready() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a' });
        boolean before = r.ready();
        //@ check before;
        r.read();
        boolean after = r.ready();
        //@ check !after;
    }

    public static void markReset() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        boolean s = r.markSupported();
        //@ check s;
        r.read();
        r.mark(-1);
        r.read();
        r.reset();
        int c = r.read();
        //@ check c == 'b';
    }

    public static void resetToStart() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' }, 1, 2);
        r.read();
        r.reset();
        int c = r.read();
        //@ check c == 'b';
    }

    public static void badOffset() throws IOException {
        boolean thrown = false;
        try { new CharArrayReader(new char[2], 3, 0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badLength() throws IOException {
        boolean thrown = false;
        try { new CharArrayReader(new char[2], 0, -1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a' });
        //-RAC@ check r.isOpen;
        r.close();
        //-RAC@ check !r.isOpen;
        boolean thrown = false;
        try { r.read(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_ready() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a' });
        r.close();
        r.close();
        boolean thrown = false;
        try { r.ready(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_read_1() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b' });
        int a = r.read(), b = r.read(), c = r.read();
        //@ check !(a == 'a');
    }

    public static void wrong_read_2() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b' });
        int a = r.read(), b = r.read(), c = r.read();
        //@ check !(b == 'b');
    }

    public static void wrong_read_3() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b' });
        int a = r.read(), b = r.read(), c = r.read();
        //@ check c != -1;
    }

    public static void wrong_readSymbolic(char[] data) throws IOException {
        //@ assume data.length > 2;
        CharArrayReader r = new CharArrayReader(data);
        r.skip(1);
        int c = r.read();
        //@ check c != data[1];
    }

    public static void wrong_range_1() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c', 'd' }, 1, 2);
        int a = r.read(), b = r.read(), c = r.read();
        //@ check !(a == 'b');
    }

    public static void wrong_range_2() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c', 'd' }, 1, 2);
        int a = r.read(), b = r.read(), c = r.read();
        //@ check !(b == 'c');
    }

    public static void wrong_range_3() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c', 'd' }, 1, 2);
        int a = r.read(), b = r.read(), c = r.read();
        //@ check c != -1;
    }

    public static void wrong_longRange() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b' }, 1, 100);
        r.read();
        int c = r.read();
        //@ check c != -1;
    }

    public static void wrong_readArray_1() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        char[] buf = new char[5];
        int n = r.read(buf, 1, 4);
        //@ check n != 3;
    }

    public static void wrong_readArray_2() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        char[] buf = new char[5];
        int n = r.read(buf, 1, 4);
        //@ check buf[0] != 0;
    }

    public static void wrong_readArray_3() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        char[] buf = new char[5];
        int n = r.read(buf, 1, 4);
        //@ check !(buf[1] == 'a');
    }

    public static void wrong_readArray_4() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        char[] buf = new char[5];
        int n = r.read(buf, 1, 4);
        //@ check !(buf[3] == 'c');
    }

    public static void wrong_readArray_5() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        char[] buf = new char[5];
        int n = r.read(buf, 1, 4);
        int m = r.read(buf, 0, 1);
        //@ check m != -1;
    }

    public static void wrong_readArray_6() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        char[] buf = new char[5];
        int n = r.read(buf, 1, 4);
        int m = r.read(buf, 0, 1);
        int z = r.read(buf, 0, 0);
        //@ check z != 0;
    }

    public static void wrong_readArrayBadRange() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        boolean thrown = false;
        try { r.read(new char[2], 1, 2); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_readBuffer(java.nio.CharBuffer cb) throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        int n = r.read(cb);
        //@ check !(n >= -1);
    }

    public static void wrong_skip_1(long n) throws IOException {
        //@ assume 0 <= n <= 3;
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        long k = r.skip(n);
        //@ check k != n;
    }

    public static void wrong_skip_2(long n) throws IOException {
        //@ assume 0 <= n <= 3;
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        long k = r.skip(n);
        long rest = r.skip(10);
        //@ check !(rest == 3 - n);
    }

    public static void wrong_skip_3(long n) throws IOException {
        //@ assume 0 <= n <= 3;
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        long k = r.skip(n);
        long rest = r.skip(10);
        long none = r.skip(-1);
        //@ check none != 0;
    }

    public static void wrong_ready_1() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a' });
        boolean before = r.ready();
        //@ check !before;
    }

    public static void wrong_ready_2() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a' });
        boolean before = r.ready();
        r.read();
        boolean after = r.ready();
        //@ check after;
    }

    public static void wrong_markReset_1() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        boolean s = r.markSupported();
        //@ check !s;
    }

    public static void wrong_markReset_2() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' });
        boolean s = r.markSupported();
        r.read();
        r.mark(-1);
        r.read();
        r.reset();
        int c = r.read();
        //@ check !(c == 'b');
    }

    public static void wrong_resetToStart() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a', 'b', 'c' }, 1, 2);
        r.read();
        r.reset();
        int c = r.read();
        //@ check !(c == 'b');
    }

    public static void wrong_badOffset() throws IOException {
        boolean thrown = false;
        try { new CharArrayReader(new char[2], 3, 0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badLength() throws IOException {
        boolean thrown = false;
        try { new CharArrayReader(new char[2], 0, -1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_closed_1() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a' });
        //-RAC@ check !r.isOpen;
    }

    public static void wrong_closed_2() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a' });
        r.close();
        //-RAC@ check r.isOpen;
    }

    public static void wrong_closed_3() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a' });
        r.close();
        boolean thrown = false;
        try { r.read(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_closed_ready() throws IOException {
        CharArrayReader r = new CharArrayReader(new char[]{ 'a' });
        r.close();
        r.close();
        boolean thrown = false;
        try { r.ready(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }
}
