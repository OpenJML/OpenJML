// Compiled with plain javac by racfiles.gitbug1218, so p.A is a binary class; its specs are in specs/p/A.jml
package p;

public class A {
    protected Object f;
    private Object g;
    Object h;
    public Object pub;

    public A(Object f) { this.f = f; this.g = f; this.h = f; this.pub = f; }

    public Object m() { return f; }

    public Object p() { return f; }

    public Object n() { return null; }
}
