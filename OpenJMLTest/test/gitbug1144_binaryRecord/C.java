// p/Rec.class is compiled from: package p; public record Rec(Object a) {}
// Only the class file is on the classpath, so Rec has no source declaration (accessor default specs crashed)
public class C {
    public static Object m(p.Rec r) {
        Object x = r.a();
        //@ assert x == r.a();
        return x;
    }
}
