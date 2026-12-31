import java.io.*;

public class TestPrintStream {

    public static void open() {
        PrintStream p = new PrintStream(new ByteArrayOutputStream());
        p.print(1); p.println(true);
        //-RAC@ check p.isOpen & p.endsInNewLine;
        boolean e = p.checkError();
        //-RAC@ check e == p.error;
        p.flush();
        //-RAC@ check p.isOpen;
    }

    public static void text() {
        PrintStream p = new PrintStream(new ByteArrayOutputStream());
        p.print("ab");
        //-RAC@ check p.outputText == "ab".chars;
    }

    public static void chained() {
        PrintStream p = new PrintStream(new ByteArrayOutputStream());
        PrintStream q = p.printf("a");
        //@ check q == p;
    }

    public static void closed() {
        PrintStream p = new PrintStream(new ByteArrayOutputStream());
        p.close();
        p.close();
        //-RAC@ check !p.isOpen;
        p.print("a");
        p.println(1);
        p.write(1);
        PrintStream q = p.printf("a");
        p.flush();
        boolean e = p.checkError();
        //@ check e & q == p;
        //-RAC@ check !p.isOpen;
        //-RAC@ check p.outputText.isEmpty();
    }

    public static void wrong_closedError() {
        PrintStream p = new PrintStream(new ByteArrayOutputStream());
        p.close();
        p.print("a");
        boolean e = p.checkError();
        //@ check !e;
    }

    public static void wrong_closedIsOpen() {
        PrintStream p = new PrintStream(new ByteArrayOutputStream());
        p.close();
        p.print("a");
        //-RAC@ check p.isOpen;
    }

    //-RAC@ requires out.isOpen;
    public static void closesUnderlying(FileOutputStream out) throws IOException {
        PrintStream p = new PrintStream(out);
        p.close();
        boolean thrown = false;
        try { out.write(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    //-RAC@ requires out.isOpen;
    public static void wrong_underlying(FileOutputStream out) throws IOException {
        PrintStream p = new PrintStream(out);
        p.close();
        boolean thrown = false;
        try { out.write(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    static class Sub extends PrintStream {
        //@ public normal_behavior
        //-RAC@ ensures isOpen;
        //@ pure
        public Sub() { super(new ByteArrayOutputStream()); }
        //-RAC@ assigns error;
        //-RAC@ ensures error;
        public void set() { setError(); }
        //-RAC@ assigns error;
        //-RAC@ ensures !error;
        public void clear() { clearError(); }
    }

    public static void closed_setError() throws IOException {
        Sub s = new Sub();
        s.close();
        s.set();
        boolean e = s.checkError();
        //@ check e;
    }

    public static void wrong_closed_setError() throws IOException {
        Sub s = new Sub();
        s.close();
        s.set();
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_clearError() throws IOException {
        Sub s = new Sub();
        s.close();
        s.set();
        s.clear();
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void wrong_closed_clearError() throws IOException {
        Sub s = new Sub();
        s.close();
        s.set();
        s.clear();
        boolean e = s.checkError();
        //@ check e;
    }

    public static void closed_printBoolean() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print(true);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printBoolean() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print(true);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printChar() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print('c');
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printChar() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print('c');
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printInt() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print(1);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printInt() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print(1);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printLong() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print(1L);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printLong() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print(1L);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printFloat() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print(1.5f);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printFloat() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print(1.5f);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printDouble() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print(1.5);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printDouble() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print(1.5);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printChars() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print(new char[2]);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printChars() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print(new char[2]);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printString() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print("abc");
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printString() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print("abc");
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printNullString() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print((String)null);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printNullString() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print((String)null);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printObject() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print((Object)"abc");
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printObject() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print((Object)"abc");
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printNullObject() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print((Object)null);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printNullObject() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.print((Object)null);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_println() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println();
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_println() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println();
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnBoolean() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println(true);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnBoolean() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println(true);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnChar() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println('c');
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnChar() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println('c');
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnInt() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println(1);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnInt() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println(1);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnLong() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println(1L);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnLong() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println(1L);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnFloat() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println(1.5f);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnFloat() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println(1.5f);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnDouble() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println(1.5);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnDouble() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println(1.5);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnChars() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println(new char[2]);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnChars() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println(new char[2]);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnString() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println("abc");
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnString() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println("abc");
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnNullString() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println((String)null);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnNullString() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println((String)null);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnObject() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println((Object)"abc");
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnObject() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println((Object)"abc");
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnNullObject() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println((Object)null);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnNullObject() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.println((Object)null);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printf() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.printf("%d", 1);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printf() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.printf("%d", 1);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printfLocale() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.printf(java.util.Locale.US, "%d", 1);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printfLocale() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.printf(java.util.Locale.US, "%d", 1);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_format() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.format("%d", 1);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_format() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.format("%d", 1);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_formatLocale() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.format(java.util.Locale.US, "%d", 1);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_formatLocale() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.format(java.util.Locale.US, "%d", 1);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printfBad() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.printf("%q", 1);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printfBad() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.printf("%q", 1);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_formatBad() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.format("%q", 1);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_formatBad() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.format("%q", 1);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_append() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.append("abc");
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_append() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.append("abc");
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_appendNull() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.append(null);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendNull() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.append(null);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_appendRange() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.append("abc", 0, 2);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendRange() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.append("abc", 0, 2);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_appendChar() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.append('x');
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendChar() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.append('x');
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_appendEmpty() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.append("");
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendEmpty() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.append("");
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_appendEmptyRange() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.append("abc", 0, 0);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendEmptyRange() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.append("abc", 0, 0);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_flush() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.flush();
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_flush() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.flush();
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printfResult() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        var r = s.printf("%d", 1);
        //@ check r == s;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printfResult() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        var r = s.printf("%d", 1);
        //@ check !(r == s);
    }

    public static void closed_formatResult() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        var r = s.format("%d", 1);
        //@ check r == s;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_formatResult() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        var r = s.format("%d", 1);
        //@ check !(r == s);
    }

    public static void closed_appendResult() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        var r = s.append("abc");
        //@ check r == s;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendResult() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        var r = s.append("abc");
        //@ check !(r == s);
    }

    public static void closed_appendBadRange() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append("abc", 2, 9); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendBadRange() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.append("abc", 2, 9); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_checkError() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        boolean r = s.checkError();
        //-RAC@ check r == s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_checkError() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        boolean r = s.checkError();
        //@ check r;
    }

    public static void closed_close() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_close() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_write() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.write(1);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_write() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.write(1);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_writeArray() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.write(new byte[2]);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeArray() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.write(new byte[2]);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_writeRange() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.write(new byte[2], 0, 2);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeRange() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.write(new byte[2], 0, 2);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_writeBytes() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.writeBytes(new byte[2]);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeBytes() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.writeBytes(new byte[2]);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_writeEmptyArray() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.write(new byte[0]);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyArray() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.write(new byte[0]);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_writeBadRange() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.write(new byte[2], 1, 2);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeBadRange() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        s.write(new byte[2], 1, 2);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_charset() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.charset(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_charset() throws IOException {
        PrintStream s = new PrintStream(new ByteArrayOutputStream());
        s.close();
        boolean thrown = false;
        try { s.charset(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void main(String... args) throws IOException {
        open(); text(); chained(); closed();
        wrong_closedError(); wrong_closedIsOpen();
        File f = File.createTempFile("TestPrintStream", null);
        f.deleteOnExit();
        closesUnderlying(new FileOutputStream(f)); wrong_underlying(new FileOutputStream(f));
        closed_setError();
        wrong_closed_setError();
        closed_clearError();
        wrong_closed_clearError();
        closed_printBoolean();
        wrong_closed_printBoolean();
        closed_printChar();
        wrong_closed_printChar();
        closed_printInt();
        wrong_closed_printInt();
        closed_printLong();
        wrong_closed_printLong();
        closed_printFloat();
        wrong_closed_printFloat();
        closed_printDouble();
        wrong_closed_printDouble();
        closed_printChars();
        wrong_closed_printChars();
        closed_printString();
        wrong_closed_printString();
        closed_printNullString();
        wrong_closed_printNullString();
        closed_printObject();
        wrong_closed_printObject();
        closed_printNullObject();
        wrong_closed_printNullObject();
        closed_println();
        wrong_closed_println();
        closed_printlnBoolean();
        wrong_closed_printlnBoolean();
        closed_printlnChar();
        wrong_closed_printlnChar();
        closed_printlnInt();
        wrong_closed_printlnInt();
        closed_printlnLong();
        wrong_closed_printlnLong();
        closed_printlnFloat();
        wrong_closed_printlnFloat();
        closed_printlnDouble();
        wrong_closed_printlnDouble();
        closed_printlnChars();
        wrong_closed_printlnChars();
        closed_printlnString();
        wrong_closed_printlnString();
        closed_printlnNullString();
        wrong_closed_printlnNullString();
        closed_printlnObject();
        wrong_closed_printlnObject();
        closed_printlnNullObject();
        wrong_closed_printlnNullObject();
        closed_printf();
        wrong_closed_printf();
        closed_printfLocale();
        wrong_closed_printfLocale();
        closed_format();
        wrong_closed_format();
        closed_formatLocale();
        wrong_closed_formatLocale();
        closed_printfBad();
        wrong_closed_printfBad();
        closed_formatBad();
        wrong_closed_formatBad();
        closed_append();
        wrong_closed_append();
        closed_appendNull();
        wrong_closed_appendNull();
        closed_appendRange();
        wrong_closed_appendRange();
        closed_appendChar();
        wrong_closed_appendChar();
        closed_appendEmpty();
        wrong_closed_appendEmpty();
        closed_appendEmptyRange();
        wrong_closed_appendEmptyRange();
        closed_flush();
        wrong_closed_flush();
        closed_printfResult();
        wrong_closed_printfResult();
        closed_formatResult();
        wrong_closed_formatResult();
        closed_appendResult();
        wrong_closed_appendResult();
        closed_appendBadRange();
        wrong_closed_appendBadRange();
        closed_checkError();
        wrong_closed_checkError();
        closed_close();
        wrong_closed_close();
        closed_write();
        wrong_closed_write();
        closed_writeArray();
        wrong_closed_writeArray();
        closed_writeRange();
        wrong_closed_writeRange();
        closed_writeBytes();
        wrong_closed_writeBytes();
        closed_writeEmptyArray();
        wrong_closed_writeEmptyArray();
        closed_writeBadRange();
        wrong_closed_writeBadRange();
        closed_charset();
        wrong_closed_charset();
        openStreams(new ByteArrayOutputStream(), true, java.nio.charset.StandardCharsets.UTF_8);
        openEncoding(new ByteArrayOutputStream(), true, "UTF-8");
        openName(temp().getPath());
        openNameEncoding(temp().getPath(), "UTF-8");
        openNameCharset(temp().getPath(), java.nio.charset.StandardCharsets.UTF_8);
        openFile(temp());
        openFileEncoding(temp(), "UTF-8");
        openFileCharset(temp(), java.nio.charset.StandardCharsets.UTF_8);
        System.out.println("END");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static File temp() throws IOException {
        File f = File.createTempFile("TestPrintStream", null);
        f.deleteOnExit();
        return f;
    }

    public static void openStreams(OutputStream o, boolean b, java.nio.charset.Charset c) throws IOException {
        PrintStream p = new PrintStream(o, b), q = new PrintStream(o, b, c);
        //-RAC@ check p.outputText.isEmpty() & q.outputText.isEmpty();
        //-RAC@ check p.underlyingStream == o & q.underlyingStream == o;
    }

    public static void openEncoding(OutputStream o, boolean b, String n) throws IOException {
        PrintStream p = new PrintStream(o, b, n);
        //-RAC@ check p.outputText.isEmpty() & p.underlyingStream == o;
    }

    public static void openName(String n) throws IOException {
        PrintStream p = new PrintStream(n);
        //-RAC@ check p.isOpen;
        p.close();
        //-RAC@ check !p.isOpen;
    }

    public static void openNameEncoding(String n, String s) throws IOException {
        PrintStream p = new PrintStream(n, s);
        //-RAC@ check p.isOpen;
        p.close();
        //-RAC@ check !p.isOpen;
    }

    public static void openNameCharset(String n, java.nio.charset.Charset c) throws IOException {
        PrintStream p = new PrintStream(n, c);
        //-RAC@ check p.isOpen;
        p.close();
        //-RAC@ check !p.isOpen;
    }

    public static void openFile(File f) throws IOException {
        PrintStream p = new PrintStream(f);
        //-RAC@ check p.isOpen;
        p.close();
        //-RAC@ check !p.isOpen;
    }

    public static void openFileEncoding(File f, String s) throws IOException {
        PrintStream p = new PrintStream(f, s);
        //-RAC@ check p.isOpen;
        p.close();
        //-RAC@ check !p.isOpen;
    }

    public static void openFileCharset(File f, java.nio.charset.Charset c) throws IOException {
        PrintStream p = new PrintStream(f, c);
        //-RAC@ check p.isOpen;
        p.close();
        //-RAC@ check !p.isOpen;
    }
}
