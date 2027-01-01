import java.util.*;

public class TestServiceLoader {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        load();
        first(ServiceLoader.load(Service.class));
        loadNull(null);
        layerNull();
        System.out.println("DONE");
    }

    interface Service {}

    public static void load() {
        try {
            ServiceLoader<Service> s = ServiceLoader.load(Service.class);
            ServiceLoader<Service> r = ServiceLoader.load(Service.class, null);
            ServiceLoader<Service> q = ServiceLoader.loadInstalled(Service.class);
            //@ check s != r && r != q;
            s.reload();
            Iterator<Service> i = s.iterator();
            Iterator<Service> j = s.iterator();
            //@ check i != j;
        } catch (ServiceConfigurationError e) {
        }
    }

    public static void first(ServiceLoader<Service> s) {
        try {
            Optional<Service> r = s.findFirst();
            //@ check r != null;
        } catch (ServiceConfigurationError e) {
        }
    }

    public static void loadNull(/*@ nullable */ Class<Service> c) {
        //@ assume c == null;
        try {
            ServiceLoader.load(c);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void layerNull() {
        try {
            ServiceLoader.load((ModuleLayer)null, Service.class);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
