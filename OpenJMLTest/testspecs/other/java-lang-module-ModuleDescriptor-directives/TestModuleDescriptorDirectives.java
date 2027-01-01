import java.lang.module.*;
import java.util.*;
import java.io.*;
import java.net.URI;
import java.nio.ByteBuffer;

public class TestModuleDescriptorDirectives {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        requires(full().requires().iterator().next());
        exports(full().exports().iterator().next());
        opens(full().opens().iterator().next());
        provides(full().provides().iterator().next());
        version();
        nullVersion(null);
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc
    static ModuleDescriptor full() {
        return ModuleDescriptor.newModule("n").requires("a").exports("b").opens("c", Set.of("d")).provides("e.F", List.of("g.H")).build();
    }

    public static void requires(ModuleDescriptor.Requires r) {
        Object a = r.modifiers();
        Object b = r.accessFlags();
        String n = r.name();
        Object c = r.compiledVersion();
        Object d = r.rawCompiledVersion();
        int k = r.compareTo(r);
        boolean e = r.equals(null);
        int h = r.hashCode();
        String s = r.toString();
        //@ check n != null && a != null && c != null && !e;
    }

    public static void exports(ModuleDescriptor.Exports r) {
        Object a = r.modifiers();
        Object b = r.accessFlags();
        String n = r.source();
        boolean q = r.isQualified();
        boolean x = r.targets().isEmpty();
        int k = r.compareTo(r);
        boolean e = r.equals(null);
        int h = r.hashCode();
        String s = r.toString();
        //@ check n != null && q == !x && !e;
    }

    public static void opens(ModuleDescriptor.Opens r) {
        Object a = r.modifiers();
        Object b = r.accessFlags();
        String n = r.source();
        boolean q = r.isQualified();
        boolean x = r.targets().isEmpty();
        int k = r.compareTo(r);
        boolean e = r.equals(null);
        int h = r.hashCode();
        String s = r.toString();
        //@ check n != null && q == !x && !e;
    }

    public static void provides(ModuleDescriptor.Provides r) {
        String n = r.service();
        List<String> p = r.providers();
        int k = r.compareTo(r);
        boolean e = r.equals(null);
        int h = r.hashCode();
        String s = r.toString();
        //@ check n != null && p != null && !e;
    }

    public static void version() {
        try {
            ModuleDescriptor.Version v = ModuleDescriptor.Version.parse("1.2");
            int k = v.compareTo(v);
            boolean e = v.equals(null);
            int h = v.hashCode();
            String s = v.toString();
            //@ check !e;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullVersion(/*@ nullable */ String z) {
        //@ assume z == null;
        try {
            ModuleDescriptor.Version.parse(z);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }
}
