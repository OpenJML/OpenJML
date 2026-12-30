import java.io.*;

public class TestPushbackReader {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        unread('x');
        wrong_unread_1('x');
        wrong_unread_2('x');
        wrong_unread_3('x');
        unreadTwo();
        wrong_unreadTwo_1();
        wrong_unreadTwo_2();
        full();
        wrong_full();
        unreadArray();
        wrong_unreadArray_1();
        wrong_unreadArray_2();
        wrong_unreadArray_3();
        unreadArrayFull();
        wrong_unreadArrayFull_1();
        wrong_unreadArrayFull_2();
        skip();
        wrong_skip_1();
        wrong_skip_2();
        wrong_skip_3();
        badSize();
        wrong_badSize();
        mark();
        wrong_mark_1();
        wrong_mark_2();
        wrong_mark_3();
        closed();
        wrong_closed_1();
        wrong_closed_2();
        wrong_closed_3();
        wrong_closed_4();
        badRange(new PushbackReader(new StringReader("a")), new char[2], 1, 2);
        System.out.println("DONE");
    }

    public static void unread(char c) throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"));
        r.unread(c);
        boolean y = r.ready();
        //@ check y;
        int d = r.read();
        //@ check d == c;
        int e = r.read();
        //@ check -1 <= e <= 65535;
    }

    public static void unreadTwo() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"), 2);
        r.unread('x');
        r.unread('y');
        int a = r.read(), b = r.read();
        //@ check a == 'y';
        //@ check b == 'x';
    }

    public static void full() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"));
        r.unread('x');
        boolean thrown = false;
        try { r.unread('y'); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void unreadArray() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"), 3);
        r.unread(new char[]{ 'x', 'y' });
        r.unread(new char[]{ 'v', 'w' }, 1, 1);
        char[] buf = new char[3];
        int n = r.read(buf, 0, 3);
        //@ check n == 3;
        //@ check buf[0] == 'w';
        //@ check buf[2] == 'y';
    }

    public static void unreadArrayFull() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"), 1);
        boolean thrown = false;
        try { r.unread(new char[2]); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { r.unread(new char[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void skip() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"), 3);
        r.unread(new char[]{ 'x', 'y', 'z' });
        long n = r.skip(2);
        //@ check n == 2;
        int c = r.read();
        //@ check c == 'z';
        boolean thrown = false;
        try { r.skip(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badSize() throws IOException {
        boolean thrown = false;
        try { new PushbackReader(new StringReader("ab"), 0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void mark() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"));
        boolean s = r.markSupported();
        //@ check !s;
        boolean thrown = false;
        try { r.mark(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { r.reset(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"));
        //-RAC@ check r.isOpen;
        r.close();
        //-RAC@ check !r.isOpen;
        boolean thrown = false;
        try { r.read(); } catch (IOException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { r.unread('a'); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_unread_1(char c) throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"));
        r.unread(c);
        boolean y = r.ready();
        //@ check !y;
    }

    public static void wrong_unread_2(char c) throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"));
        r.unread(c);
        boolean y = r.ready();
        int d = r.read();
        //@ check d != c;
    }

    public static void wrong_unread_3(char c) throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"));
        r.unread(c);
        boolean y = r.ready();
        int d = r.read();
        int e = r.read();
        //@ check !(-1 <= e <= 65535);
    }

    public static void wrong_unreadTwo_1() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"), 2);
        r.unread('x');
        r.unread('y');
        int a = r.read(), b = r.read();
        //@ check !(a == 'y');
    }

    public static void wrong_unreadTwo_2() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"), 2);
        r.unread('x');
        r.unread('y');
        int a = r.read(), b = r.read();
        //@ check !(b == 'x');
    }

    public static void wrong_full() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"));
        r.unread('x');
        boolean thrown = false;
        try { r.unread('y'); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_unreadArray_1() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"), 3);
        r.unread(new char[]{ 'x', 'y' });
        r.unread(new char[]{ 'v', 'w' }, 1, 1);
        char[] buf = new char[3];
        int n = r.read(buf, 0, 3);
        //@ check n != 3;
    }

    public static void wrong_unreadArray_2() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"), 3);
        r.unread(new char[]{ 'x', 'y' });
        r.unread(new char[]{ 'v', 'w' }, 1, 1);
        char[] buf = new char[3];
        int n = r.read(buf, 0, 3);
        //@ check !(buf[0] == 'w');
    }

    public static void wrong_unreadArray_3() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"), 3);
        r.unread(new char[]{ 'x', 'y' });
        r.unread(new char[]{ 'v', 'w' }, 1, 1);
        char[] buf = new char[3];
        int n = r.read(buf, 0, 3);
        //@ check !(buf[2] == 'y');
    }

    public static void wrong_unreadArrayFull_1() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"), 1);
        boolean thrown = false;
        try { r.unread(new char[2]); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_unreadArrayFull_2() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"), 1);
        boolean thrown = false;
        try { r.unread(new char[2]); } catch (IOException e) { thrown = true; }
        thrown = false;
        try { r.unread(new char[2], 0, 2); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_skip_1() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"), 3);
        r.unread(new char[]{ 'x', 'y', 'z' });
        long n = r.skip(2);
        //@ check n != 2;
    }

    public static void wrong_skip_2() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"), 3);
        r.unread(new char[]{ 'x', 'y', 'z' });
        long n = r.skip(2);
        int c = r.read();
        //@ check !(c == 'z');
    }

    public static void wrong_skip_3() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"), 3);
        r.unread(new char[]{ 'x', 'y', 'z' });
        long n = r.skip(2);
        int c = r.read();
        boolean thrown = false;
        try { r.skip(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badSize() throws IOException {
        boolean thrown = false;
        try { new PushbackReader(new StringReader("ab"), 0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_mark_1() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"));
        boolean s = r.markSupported();
        //@ check s;
    }

    public static void wrong_mark_2() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"));
        boolean s = r.markSupported();
        boolean thrown = false;
        try { r.mark(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_mark_3() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"));
        boolean s = r.markSupported();
        boolean thrown = false;
        try { r.mark(1); } catch (IOException e) { thrown = true; }
        thrown = false;
        try { r.reset(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_closed_1() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"));
        //-RAC@ check !r.isOpen;
    }

    public static void wrong_closed_2() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"));
        r.close();
        //-RAC@ check r.isOpen;
    }

    public static void wrong_closed_3() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"));
        r.close();
        boolean thrown = false;
        try { r.read(); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_closed_4() throws IOException {
        PushbackReader r = new PushbackReader(new StringReader("ab"));
        r.close();
        boolean thrown = false;
        try { r.read(); } catch (IOException e) { thrown = true; }
        thrown = false;
        try { r.unread('a'); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void badRange(PushbackReader r, char[] b, int o, int n) throws IOException {
        if (o >= 0 && n >= 0 && n <= b.length - o) return;
        //-RAC@ assume r.isOpen;
        boolean t = false;
        try { int i = r.read(b, o, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }
}
