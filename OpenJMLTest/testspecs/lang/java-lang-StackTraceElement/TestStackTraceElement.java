
// Tests of java.lang.StackTraceElement
public class TestStackTraceElement {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        constructFull("app", "mod", null);
        nullClass();
        wrong_className();
        wrong_lineNumber();
        wrong_native();
        try {
            wrong_nullMethod();
        } catch (RuntimeException e) {
            System.out.println("CAUGHT " + e.getClass().getSimpleName());
        }
        wrong_fileName(new StackTraceElement("C", "m", null, 1));
        System.out.println("DONE");
    }

    public static void construct() {
        StackTraceElement e = new StackTraceElement("C", "m", "C.java", 7);
        //@ check e.getClassName() == "C" && e.getMethodName() == "m";
        //@ check e.getFileName() == "C.java" && e.getLineNumber() == 7;
        //@ check e.getModuleName() == null && e.getModuleVersion() == null && e.getClassLoaderName() == null;
        //@ check !e.isNativeMethod();
    }

    public static void constructFull(/*@ nullable */ String loader, /*@ nullable */ String module, /*@ nullable */ String version) {
        StackTraceElement e = new StackTraceElement(loader, module, version, "C", "m", null, -2);
        //@ check e.getClassLoaderName() == loader && e.getModuleName() == module && e.getModuleVersion() == version;
        //@ check e.getClassName() == "C" && e.getMethodName() == "m";
        //@ check e.getFileName() == null;
        //@ check e.isNativeMethod();
    }

    public static void nullClass() {
        try {
            new StackTraceElement(null, "m", null, 1);
            //@ unreachable;
        } catch (NullPointerException x) {
        }
        try {
            new StackTraceElement("C", null, null, 1);
            //@ unreachable;
        } catch (NullPointerException x) {
        }
    }

    public static void wrong_className() {
        StackTraceElement e = new StackTraceElement("C", "m", "C.java", 7);
        //@ check e.getClassName() == "m";
    }

    public static void wrong_lineNumber() {
        StackTraceElement e = new StackTraceElement("C", "m", "C.java", 7);
        //@ check e.getLineNumber() == 8;
    }

    public static void wrong_native() {
        StackTraceElement e = new StackTraceElement("C", "m", "C.java", 7);
        //@ check e.isNativeMethod();
    }

    public static void wrong_nullMethod() {
        new StackTraceElement("C", null, null, 1);
    }

    public static void wrong_fileName(StackTraceElement e) {
        //@ check e.getFileName() != null; // it may be unknown
    }
}
