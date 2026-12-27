import java.io.*;

// Output to a closed PrintStream is legal: it returns normally, writes nothing and sets the error state (#1349).
// Each method named wrong_... states something false, which must be reported; no other method has a warning.
public class Closed {
  //@ requires !p.isOpen;
  static void print(PrintStream p) { p.print("a"); boolean b = p.checkError(); /*@ check b & !p.isOpen & p.outputText == \old(p.outputText); */ }
  //@ requires !p.isOpen;
  static void println(PrintStream p) { p.println(1); boolean b = p.checkError(); /*@ check b & !p.isOpen & p.outputText == \old(p.outputText); */ }
  //@ requires !p.isOpen;
  static void printf(PrintStream p) { var q = p.printf("a"); boolean b = p.checkError(); /*@ check q == p & b & !p.isOpen; */ }
  //@ requires !p.isOpen;
  static void write(PrintStream p) { p.write(new byte[2], 0, 2); boolean b = p.checkError(); /*@ check b & !p.isOpen; */ }
  //@ requires !p.isOpen;
  static void flush(PrintStream p) { p.flush(); boolean b = p.checkError(); /*@ check b & !p.isOpen; */ }
  //@ requires !p.isOpen;
  static void stackTrace(PrintStream p, Exception e) { e.printStackTrace(p); boolean b = p.checkError(); /*@ check b & !p.isOpen & p.outputText == \old(p.outputText); */ }
  //@ requires !p.isOpen & !p.error;
  static void close(PrintStream p) { p.close(); boolean b = p.checkError(); /*@ check !b & !p.isOpen; */ }
  //@ requires p.isOpen;
  static void open(PrintStream p) { p.print("a"); p.checkError(); p.flush(); /*@ check p.isOpen & p.outputText == \old(p.outputText) + "a".chars; */ }
  static void openCheck() { new PrintStream(new ByteArrayOutputStream()).checkError(); }

  //@ requires !p.isOpen;
  static void wrong_print(PrintStream p) { p.print("a"); /*@ check false; */ }
  //@ requires !p.isOpen;
  static void wrong_println(PrintStream p) { p.println(1); /*@ check false; */ }
  //@ requires !p.isOpen;
  static void wrong_printf(PrintStream p) { p.printf("a"); /*@ check false; */ }
  //@ requires !p.isOpen;
  static void wrong_writeByte(PrintStream p) { p.write(1); /*@ check false; */ }
  //@ requires !p.isOpen;
  static void wrong_write(PrintStream p) { p.write(new byte[2], 0, 2); /*@ check false; */ }
  //@ requires !p.isOpen;
  static void wrong_stackTrace(PrintStream p, Exception e) { e.printStackTrace(p); /*@ check false; */ }
  //@ requires !p.isOpen;
  static void wrong_flush(PrintStream p) { p.flush(); /*@ check false; */ }
  //@ requires !p.isOpen;
  static void wrong_close(PrintStream p) { p.close(); /*@ check false; */ }
  //@ requires p.isOpen;
  static void wrong_openPrint(PrintStream p) { p.print(1); /*@ check p.endsInNewLine; */ }
  //@ requires p.isOpen & !p.error;
  static void wrong_openError(PrintStream p) { p.print("a"); /*@ check !p.error; */ }
  static void wrong_newFlush() { new PrintStream(new ByteArrayOutputStream()).flush(); /*@ check false; */ }
  static void wrong_newClose() { new PrintStream(new ByteArrayOutputStream()).close(); /*@ check false; */ }
  static void wrong_newCloseTwice() { var p = new PrintStream(new ByteArrayOutputStream()); p.close(); p.close(); /*@ check false; */ }
  static void wrong_checkError(PrintStream p) { boolean b = p.checkError(); /*@ check b; */ }
}
