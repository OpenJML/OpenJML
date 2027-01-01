import java.util.*;
import java.io.*;

public class TestPropertiesIo {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        make();
        badCapacity(-1);
        set(sample(), "b");
        setNew();
        setNullKey(sample());
        setNullValue(sample());
        load(sample());
        store(sample());
        loadReaderNull(sample());
        loadStreamNull(sample());
        loadXMLNull(sample());
        storeStreamNull(sample());
        storeWriterNull(sample());
        storeXMLNull(sample());
        storeEncodingNull(sample());
        listNull(sample());
        names(sample());
        mapOperations(sample());
        copy(sample());
        System.out.println("DONE");
    }

    static Properties sample() {
        Properties p = new Properties();
        p.setProperty("a", "x");
        return p;
    }

    public static void make() {
        Properties p = new Properties();
        Properties q = new Properties(10);
        /*@ nullable */ String s = p.getProperty("a");
        int n = q.size();
        //@ check s == null && n == 0;
    }

    public static void badCapacity(int n) {
        //@ assume n < 0;
        try {
            new Properties(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void set(Properties p, String v) {
        /*@ nullable */ Object o = p.setProperty("k", v);
        /*@ nullable */ String s = p.getProperty("k");
        int n = p.size();
        //@ check s == v && n > 0;
    }

    public static void setNew() {
        Properties p = new Properties();
        /*@ nullable */ Object o = p.setProperty("k", "a");
        /*@ nullable */ Object q = p.setProperty("k", "b");
        int n = p.size();
        //@ check o == null && q == "a" && n == 1;
    }

    public static void setNullKey(Properties p) {
        try {
            p.setProperty(null, "a");
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void setNullValue(Properties p) {
        try {
            p.setProperty("a", null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void load(Properties p) {
        try {
            p.load(new StringReader("b=y"));
            p.load(new ByteArrayInputStream(new byte[]{65}));
        } catch (IOException | IllegalArgumentException e) {
        }
        int n = p.size();
        //@ check n >= 0;
    }

    public static void store(Properties p) {
        int n = p.size();
        try {
            p.store(new StringWriter(), null);
            p.store(new ByteArrayOutputStream(), "c");
            p.storeToXML(new ByteArrayOutputStream(), "c");
            p.storeToXML(new ByteArrayOutputStream(), "c", "UTF-8");
        } catch (IOException | ClassCastException e) {
        }
        int m = p.size();
        //@ check m == n;
    }

    public static void loadReaderNull(Properties p) {
        try {
            p.load((Reader)null);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException | IllegalArgumentException e) {
            //@ unreachable;
        }
    }

    public static void loadStreamNull(Properties p) {
        try {
            p.load((InputStream)null);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException | IllegalArgumentException e) {
            //@ unreachable;
        }
    }

    public static void loadXMLNull(Properties p) {
        try {
            p.loadFromXML(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException e) {
            //@ unreachable;
        }
    }

    public static void storeStreamNull(Properties p) {
        try {
            p.store((OutputStream)null, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException | ClassCastException e) {
            //@ unreachable;
        }
    }

    public static void storeWriterNull(Properties p) {
        try {
            p.store((Writer)null, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException | ClassCastException e) {
            //@ unreachable;
        }
    }

    public static void storeXMLNull(Properties p) {
        try {
            p.storeToXML(null, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException | ClassCastException e) {
            //@ unreachable;
        }
    }

    public static void storeEncodingNull(Properties p) {
        try {
            p.storeToXML(new ByteArrayOutputStream(), null, (String)null);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException | ClassCastException e) {
            //@ unreachable;
        }
    }

    public static void listNull(Properties p) {
        try {
            p.list((PrintStream)null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void names(Properties p) {
        Set<String> s = p.stringPropertyNames();
        Set<String> r = p.stringPropertyNames();
        //@ check s != r;
        try {
            Enumeration<?> e = p.propertyNames();
            //@ check e != null;
        } catch (ClassCastException e) {
        }
    }

    public static void mapOperations(Properties p) {
        p.clear();
        boolean b = p.isEmpty();
        /*@ nullable */ Object q = p.getOrDefault("c", "d");
        /*@ nullable */ Object o = p.putIfAbsent("a", "z");
        boolean c = p.containsKey("a");
        int n = p.size();
        //@ check b && o == null && q == "d" && c && n == 1;
    }

    public static void copy(Properties p) {
        Properties c = (Properties)p.clone();
        int n = p.size();
        c.clear();
        int m = p.size();
        //@ check n == m && c != p;
    }
}
