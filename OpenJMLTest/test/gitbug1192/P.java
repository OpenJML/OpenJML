// <clinit> diagnostics name the .java even though the static_initializer clause is in P.jml (#1192)
public class P {
    public final int v;




    public static final P ONE = make(1);

    private P(int v) { this.v = v; }

    public static P make(int v) { return new P(v); }
}
