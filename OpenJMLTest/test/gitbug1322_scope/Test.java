// skipesc and @Options on a method apply to the classes declared in it (#1322).
// Only the assert in 'checked' may be reported.
import org.jmlspecs.annotation.Options;

public class Test {
    //@ skipesc
    void skipped() {
        class Loc { void a() { //@ assert false;
        } }
        Object o = new Object() { int z = 0; int w = 1/z; void b() { //@ assert false;
        } };
        Runnable r = () -> { Object p = new Object() { void c() { //@ assert false;
        } }; };
    }

    @Options("--exclude=excluded")
    void options() {
        class Loc { void excluded() { //@ assert false;
        } }
        Object o = new Object() { void excluded() { //@ assert false;
        } };
    }

    enum X {
        A {
            //@ skipesc
            void d() { Object o = new Object() { void e() { //@ assert false;
            } }; }
            void checked() { //@ assert false;
            }
        }
    }
}
