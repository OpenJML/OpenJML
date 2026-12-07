// Floating-point predicates and Math methods inside a quantifier use the FloatingPoint theory, as outside (#1209)
public class Q {
    public void m1(double[] g) {
        //@ assume g.length == 1 && g[0] == 1.0;
        //@ check (\forall int i; 0 <= i < g.length; !Double.isNaN(g[i]) && Double.isFinite(g[i]));
    }

    public void m2(double[] g) {
        //@ assume g.length == 1 && g[0] == 1.0;
        //@ check (\forall int i; 0 <= i < g.length; Math.abs(-g[i]) == 1.0);
    }

    public void m3(float[] g) {
        //@ assume g.length == 1 && Float.isNaN(g[0]);
        //@ check (\forall int i; 0 <= i < g.length; !Float.isFinite(g[i]) && !Float.isInfinite(g[i]));
    }

    public void m4(double[] g) {
        //@ assume g.length == 1 && g[0] == 1.0;
        //@ check (\exists int i; 0 <= i < g.length; Double.isInfinite(g[i])); // ERROR
    }
}
