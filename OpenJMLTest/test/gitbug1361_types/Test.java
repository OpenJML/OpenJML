// The argument of \fresh and \isAllocated must be a reference; values of JML primitive types are not
public class Test {
    //@ ensures \fresh(q);
    //@ model public static void seq(\seq<Object> q);
    //@ ensures \fresh(q);
    //@ model public static void set(\set<Object> q);
    //@ ensures \fresh(q);
    //@ model public static void map(\map<Object,Object> q);
    //@ ensures \fresh(q);
    //@ model public static void array(\array<Object> q);
    //@ ensures \fresh(q);
    //@ model public static void string(\string q);
    //@ ensures \fresh(q);
    //@ model public static void bigint(\bigint q);
    //@ ensures \isAllocated(q);
    //@ model public static void alloc(\seq<Object> q);
    //@ ensures \isAllocated(q);
    //@ model public static void allocInt(int q);
    //@ ensures \fresh(q) && \isAllocated(q); // OK
    //@ model public static void object(Object q);
}
