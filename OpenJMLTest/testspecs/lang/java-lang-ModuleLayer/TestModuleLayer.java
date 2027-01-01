import java.lang.*;
import java.util.*;
import java.lang.module.*;

public class TestModuleLayer {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(ModuleLayer.boot());
        loader(ModuleLayer.boot());
        nullModule(ModuleLayer.boot(), null);
        define(ModuleLayer.boot());
        nullConfiguration(ModuleLayer.boot(), null);
        System.out.println("DONE");
    }

    public static void query(ModuleLayer m) {
        Object c = m.configuration();
        List<ModuleLayer> p = m.parents();
        Set<Module> s = m.modules();
        Optional<Module> f = m.findModule("java.base");
        String t = m.toString();
        ModuleLayer e = ModuleLayer.empty();
        //@ check c != null && p != null && s != null && e != null;
    }

    public static void loader(ModuleLayer m) {
        try {
            /*@ nullable */ ClassLoader l = m.findLoader("java.base");
            boolean b = l == null || l != null;
            //@ check b;
        } catch (IllegalArgumentException | NullPointerException e) {
        }
    }

    public static void nullModule(ModuleLayer m, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            m.findModule(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void define(ModuleLayer m) {
        try {
            Configuration c = m.configuration().resolve(ModuleFinder.of(), ModuleFinder.of(), Set.of());
            ModuleLayer a = m.defineModulesWithOneLoader(c, null);
            ModuleLayer b = m.defineModulesWithManyLoaders(c, null);
            ModuleLayer d = m.defineModules(c, x -> null);
            ModuleLayer.Controller k = ModuleLayer.defineModulesWithOneLoader(c, List.of(m), null);
            ModuleLayer q = k.layer();
            ModuleLayer r = k.layer();
            //@ check q == r;
        } catch (RuntimeException e) {
        }
    }

    public static void nullConfiguration(ModuleLayer m, /*@ nullable */ Configuration z) {
        //@ assume z == null;
        try {
            m.defineModulesWithOneLoader(z, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
