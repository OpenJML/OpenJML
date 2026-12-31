import java.net.spi.*;

public class TestInetAddressResolverProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        name(new Provider());
        System.out.println("DONE");
    }

    static class Provider extends InetAddressResolverProvider {
        public Provider() { }
        public InetAddressResolver get(Configuration c) { return c.builtinResolver(); }
        public String name() { return "p"; }
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() {
        get(null, null);
    }

    public static void name(InetAddressResolverProvider p) {
        String s = p.name();
        //@ check s != null;
    }

    public static void get(InetAddressResolverProvider p, InetAddressResolverProvider.Configuration c) {
        InetAddressResolver r = p.get(c), b = c.builtinResolver();
        String h = c.lookupLocalHostName();
        //@ check r != null & b != null & h != null;
    }
}
