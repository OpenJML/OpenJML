import java.io.*;
import java.util.IllegalFormatException;
import java.util.Locale;

// printf and String.format throw an IllegalFormatException unless String.validFormat(format) (#1349)
// Each method named wrong_... has a warning; no other method does.
public class Format {
  //@ public normal_behavior
  //@   requires true;
  public static void assumed() {
    //@ assume String.validFormat("%d");
    System.out.printf("%d", 1); System.out.println("x"); System.out.printf("%d", 2);
  }
  //@ public normal_behavior
  //@   requires String.validFormat(f);
  public static void required(String f) { System.out.printf(f, 1); }
  //@ public normal_behavior
  //@   requires String.validFormat(f);
  public static void locale(Locale l, String f) { System.out.printf(l, f, 1); }
  //@ public normal_behavior
  //@   requires String.validFormat(f);
  public static void string(String f) { String s = String.format(f, 1); }
  //@ public normal_behavior
  //@   requires String.validFormat(f) & f.equals(g);
  public static void sameContents(String f, String g) { System.out.printf(g, 1); }
  //@ public behavior
  //@   requires true;
  //@   signals_only IllegalFormatException;
  public static void declared(String f) { System.out.printf(f, 1); }
  public static void noSpec(String f) { System.out.printf(f, 1); }
  //@ public normal_behavior
  //@   requires !p.isOpen;
  //@   ensures p.error;
  public static void closed(PrintStream p, String f) { p.printf(f, 1); }

  //@ public normal_behavior
  //@   requires true;
  public static void wrong_printf(String f) { System.out.printf(f, 1); }
  //@ public normal_behavior
  //@   requires true;
  public static void wrong_string(String f) { String s = String.format(f, 1); }
  //@ public normal_behavior
  //@   requires String.validFormat("%d");
  public static void wrong_otherFormat() { System.out.printf("%s", 1); }
  //@ requires p.isOpen;
  static void wrong_catch(PrintStream p, String f) { try { p.printf(f, 1); } catch (IllegalFormatException e) { /*@ check false; */ } }
  //@ requires p.isOpen & String.validFormat(f);
  static void wrong_after(PrintStream p, String f) { p.printf(f, 1); /*@ check false; */ }
}
