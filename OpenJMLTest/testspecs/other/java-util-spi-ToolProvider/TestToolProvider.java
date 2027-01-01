import java.util.spi.*;
import java.util.*;
import java.io.*;

public class TestToolProvider {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        use(sample());
        find();
        System.out.println("DONE");
    }

    static ToolProvider sample() {
        return new ToolProvider() {
            public String name() { return "t"; }
            public int run(PrintWriter o, PrintWriter e, String... a) { return 0; }
        };
    }

    public static void use(ToolProvider p) {
        try {
            String n = p.name();
            Optional<String> d = p.description();
            int i = p.run(System.out, System.err, "x");
            int j = p.run(new PrintWriter(System.out), new PrintWriter(System.err), "x");
            boolean c = n.length() >= 0;
            //@ check c && d != null;
        } catch (RuntimeException e) {
        }
    }

    public static void find() {
        try {
            Optional<ToolProvider> t = ToolProvider.findFirst("none");
            //@ check t != null;
        } catch (RuntimeException | ServiceConfigurationError e) {
        }
    }
}
