import java.io.*;

public class TestPrintWriter {

    public static void open() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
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
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        //-RAC@ check s.isOpen;
    }

    public static void closesUnderlying() throws IOException {
        Writer out = Writer.nullWriter();
        PrintWriter s = new PrintWriter(out);
        s.close();
        boolean thrown = false;
        try { out.write(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_closesUnderlying() throws IOException {
        Writer out = Writer.nullWriter();
        PrintWriter s = new PrintWriter(out);
        s.close();
        boolean thrown = false;
        try { out.write(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    //-RAC@ requires out.isOpen;
    public static void closesUnderlyingStream(FileOutputStream out) throws IOException {
        PrintWriter s = new PrintWriter(out);
        s.close();
        boolean thrown = false;
        try { out.write(1); } catch (IOException e) { thrown = true; }
        //@ check thrown;
    }

    //-RAC@ requires out.isOpen;
    public static void wrong_closesUnderlyingStream(FileOutputStream out) throws IOException {
        PrintWriter s = new PrintWriter(out);
        s.close();
        boolean thrown = false;
        try { out.write(1); } catch (IOException e) { thrown = true; }
        //@ check !thrown;
    }

    static class Sub extends PrintWriter {
        //@ public normal_behavior
        //-RAC@ ensures isOpen & underlyingStream == null;
        //@ pure
        public Sub() { super(new StringWriter()); }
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

    public static void open_printf() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        //-RAC@ assume String.validFormat("%d".chars);
        var r = s.printf("%d", 1);
        //@ check r == s;
    }

    public static void closed_printBoolean() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print(true);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printBoolean() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print(true);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printChar() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print('c');
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printChar() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print('c');
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printInt() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print(1);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printInt() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print(1);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printLong() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print(1L);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printLong() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print(1L);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printFloat() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print(1.5f);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printFloat() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print(1.5f);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printDouble() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print(1.5);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printDouble() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print(1.5);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printChars() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print(new char[2]);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printChars() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print(new char[2]);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printString() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print("abc");
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printString() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print("abc");
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printNullString() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print((String)null);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printNullString() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print((String)null);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printObject() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print((Object)"abc");
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printObject() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print((Object)"abc");
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printNullObject() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print((Object)null);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printNullObject() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.print((Object)null);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_println() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println();
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_println() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println();
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnBoolean() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println(true);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnBoolean() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println(true);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnChar() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println('c');
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnChar() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println('c');
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnInt() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println(1);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnInt() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println(1);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnLong() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println(1L);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnLong() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println(1L);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnFloat() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println(1.5f);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnFloat() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println(1.5f);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnDouble() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println(1.5);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnDouble() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println(1.5);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnChars() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println(new char[2]);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnChars() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println(new char[2]);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnString() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println("abc");
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnString() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println("abc");
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnNullString() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println((String)null);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnNullString() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println((String)null);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnObject() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println((Object)"abc");
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnObject() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println((Object)"abc");
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printlnNullObject() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println((Object)null);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printlnNullObject() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.println((Object)null);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printf() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.printf("%d", 1);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printf() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.printf("%d", 1);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printfLocale() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.printf(java.util.Locale.US, "%d", 1);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printfLocale() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.printf(java.util.Locale.US, "%d", 1);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_format() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.format("%d", 1);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_format() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.format("%d", 1);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_formatLocale() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.format(java.util.Locale.US, "%d", 1);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_formatLocale() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.format(java.util.Locale.US, "%d", 1);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printfBad() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.printf("%q", 1);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printfBad() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.printf("%q", 1);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_formatBad() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.format("%q", 1);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_formatBad() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.format("%q", 1);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_append() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.append("abc");
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_append() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.append("abc");
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_appendNull() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.append(null);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendNull() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.append(null);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_appendRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.append("abc", 0, 2);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.append("abc", 0, 2);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_appendChar() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.append('x');
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendChar() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.append('x');
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_appendEmpty() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.append("");
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendEmpty() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.append("");
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_appendEmptyRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.append("abc", 0, 0);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendEmptyRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.append("abc", 0, 0);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_flush() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.flush();
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_flush() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.flush();
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_printfResult() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        var r = s.printf("%d", 1);
        //@ check r == s;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_printfResult() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        var r = s.printf("%d", 1);
        //@ check !(r == s);
    }

    public static void closed_formatResult() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        var r = s.format("%d", 1);
        //@ check r == s;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_formatResult() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        var r = s.format("%d", 1);
        //@ check !(r == s);
    }

    public static void closed_appendResult() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        var r = s.append("abc");
        //@ check r == s;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendResult() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        var r = s.append("abc");
        //@ check !(r == s);
    }

    public static void closed_appendBadRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        boolean thrown = false;
        try { s.append("abc", 2, 9); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_appendBadRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        boolean thrown = false;
        try { s.append("abc", 2, 9); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void closed_checkError() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        boolean r = s.checkError();
        //-RAC@ check r == s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_checkError() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        boolean r = s.checkError();
        //@ check r;
    }

    public static void closed_close() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check !thrown;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_close() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        boolean thrown = false;
        try { s.close(); } catch (Exception e) { thrown = true; }
        //@ check thrown;
    }

    public static void closed_write() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write(65);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_write() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write(65);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_writeArray() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write(new char[2]);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeArray() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write(new char[2]);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_writeRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write(new char[2], 0, 2);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write(new char[2], 0, 2);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_writeString() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write("abc");
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeString() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write("abc");
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_writeStringRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write("abc", 0, 2);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeStringRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write("abc", 0, 2);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_writeEmptyArray() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write(new char[0]);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyArray() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write(new char[0]);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_writeEmptyRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write(new char[2], 0, 0);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write(new char[2], 0, 0);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_writeEmptyString() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write("");
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyString() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write("");
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_writeEmptyStringRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write("abc", 0, 0);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeEmptyStringRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write("abc", 0, 0);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_writeBadRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write(new char[2], 1, 2);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeBadRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write(new char[2], 1, 2);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void closed_writeStringBadRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write("abc", 2, 2);
        boolean e = s.checkError();
        //@ check e;
        //-RAC@ check s.error;
        //-RAC@ check !s.isOpen;
    }

    public static void wrong_closed_writeStringBadRange() throws IOException {
        PrintWriter s = new PrintWriter(new StringWriter());
        s.close();
        s.write("abc", 2, 2);
        boolean e = s.checkError();
        //@ check !e;
    }

    public static void main(String... args) throws IOException {
        File f = File.createTempFile("TestPrintWriter", null);
        f.deleteOnExit();
        try (FileOutputStream w = new FileOutputStream(f)) { w.write(65); w.write(66); }
        open();
        wrong_openIsOpen();
        closesUnderlying();
        wrong_closesUnderlying();
        closesUnderlyingStream(new FileOutputStream(f));
        wrong_closesUnderlyingStream(new FileOutputStream(f));
        closed_setError();
        wrong_closed_setError();
        closed_clearError();
        wrong_closed_clearError();
        open_printf();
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
        closed_writeString();
        wrong_closed_writeString();
        closed_writeStringRange();
        wrong_closed_writeStringRange();
        closed_writeEmptyArray();
        wrong_closed_writeEmptyArray();
        closed_writeEmptyRange();
        wrong_closed_writeEmptyRange();
        closed_writeEmptyString();
        wrong_closed_writeEmptyString();
        closed_writeEmptyStringRange();
        wrong_closed_writeEmptyStringRange();
        closed_writeBadRange();
        wrong_closed_writeBadRange();
        closed_writeStringBadRange();
        wrong_closed_writeStringBadRange();
        openStreams(new ByteArrayOutputStream(), true, java.nio.charset.StandardCharsets.UTF_8);
        openWriter(new StringWriter(), true);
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
        File f = File.createTempFile("TestPrintWriter", null);
        f.deleteOnExit();
        return f;
    }

    public static void openStreams(OutputStream o, boolean b, java.nio.charset.Charset c) throws IOException {
        PrintWriter p = new PrintWriter(o, b), q = new PrintWriter(o, b, c);
        //-RAC@ check p.isOpen & q.isOpen & p.underlyingStream == o & q.underlyingStream == o;
    }

    public static void openWriter(Writer w, boolean b) throws IOException {
        PrintWriter p = new PrintWriter(w, b);
        //-RAC@ check p.isOpen & p.out == w;
    }

    public static void openName(String n) throws IOException {
        PrintWriter p = new PrintWriter(n);
        //-RAC@ check p.isOpen;
        p.close();
        //-RAC@ check !p.isOpen;
    }

    public static void openNameEncoding(String n, String s) throws IOException {
        PrintWriter p = new PrintWriter(n, s);
        //-RAC@ check p.isOpen;
        p.close();
        //-RAC@ check !p.isOpen;
    }

    public static void openNameCharset(String n, java.nio.charset.Charset c) throws IOException {
        PrintWriter p = new PrintWriter(n, c);
        //-RAC@ check p.isOpen;
        p.close();
        //-RAC@ check !p.isOpen;
    }

    public static void openFile(File f) throws IOException {
        PrintWriter p = new PrintWriter(f);
        //-RAC@ check p.isOpen;
        p.close();
        //-RAC@ check !p.isOpen;
    }

    public static void openFileEncoding(File f, String s) throws IOException {
        PrintWriter p = new PrintWriter(f, s);
        //-RAC@ check p.isOpen;
        p.close();
        //-RAC@ check !p.isOpen;
    }

    public static void openFileCharset(File f, java.nio.charset.Charset c) throws IOException {
        PrintWriter p = new PrintWriter(f, c);
        //-RAC@ check p.isOpen;
        p.close();
        //-RAC@ check !p.isOpen;
    }
}
