// \nonnullelements of the built-in types \seq, \array, \set and \map. Each wrong_ method has one failing check.
public class Test {

    //@ requires \nonnullelements(s) && 0 <= i < s.length;
    //@ model public static void seqUse(\seq<nullable Object> s, \bigint i) { check s[i] != null; }

    //@ requires 0 <= i < s.length;
    //@ model public static void wrong_seqUse(\seq<nullable Object> s, \bigint i) { check s[i] != null; }

    //@ model public static void seqShow(Object o) { check \nonnullelements(\seq.<nullable Object>empty().append(o)); }

    //@ model public static void wrong_seqShow(nullable Object o) { check \nonnullelements(\seq.<nullable Object>empty().append(o)); }

    //@ requires \nonnullelements(s) && 0 <= i < s.length;
    //@ model public static void arrayUse(\array<nullable String> s, \bigint i) { check s[i] != null; }

    //@ requires 0 <= i < s.length;
    //@ model public static void wrong_arrayUse(\array<nullable String> s, \bigint i) { check s[i] != null; }

    //@ requires \nonnullelements(s) && s.contains(o);
    //@ model public static void setUse(\set<nullable Object> s, nullable Object o) { check o != null; }

    //@ requires s.contains(o);
    //@ model public static void wrong_setUse(\set<nullable Object> s, nullable Object o) { check o != null; }

    //@ model public static void setShow(String o) { check \nonnullelements(\set.<nullable String>empty().add(o)); }

    //@ model public static void wrong_setShow(nullable String o) { check \nonnullelements(\set.<nullable String>empty().add(o)); }

    // Both the keys and the values of a map are its elements

    //@ requires \nonnullelements(m) && m.has(k);
    //@ model public static void mapUse(\map<nullable Object,nullable String> m, nullable Object k) { check k != null; check m[k] != null; }

    //@ requires m.has(k);
    //@ model public static void wrong_mapKey(\map<nullable Object,nullable String> m, nullable Object k) { check k != null; }

    //@ requires m.has(k);
    //@ model public static void wrong_mapValue(\map<nullable Object,nullable String> m, Object k) { check m[k] != null; }

    //@ requires m.has(k) && m[k] == null;
    //@ model public static void wrong_mapNullValue(\map<Object,nullable String> m, Object k) { check \nonnullelements(m); }

    //@ requires m.has(null) && \nonnullelements(m.remove(null));
    //@ model public static void wrong_mapNullKey(\map<nullable Object,nullable String> m) { check \nonnullelements(m); }

    //@ model public static void mapShow(Object k, String v) { check \nonnullelements(\map.<nullable Object,nullable String>empty().put(k,v)); }

    // Elements of a JML primitive type are values, which are not null

    //@ requires m.has(k) && m[k] == null;
    //@ model public static void wrong_mapBigintKey(\map<\bigint,nullable String> m, \bigint k) { check \nonnullelements(m); }

    //@ model public static void bigints(\seq<\bigint> s, \set<\bigint> t, \map<\bigint,\bigint> m) {
    //@     check \nonnullelements(s); check \nonnullelements(t); check \nonnullelements(m);
    //@ }

    //@ requires \nonnullelements(m) && m.has(k);
    //@ model public static void mapBigintValue(\map<nullable String,\bigint> m, nullable String k) { check k != null; }

    //@ requires \nonnullelements(s) && s.length > 0;
    //@ model public static <T> void typeVariable(\seq<nullable T> s) { check s[0] != null; }

    // The argument must be well-defined

    static class C {
        //@ public model \seq<Object> values;
    }

    //@ requires \nonnullelements(c.values);
    public static void wrong_undefined(/*@ nullable */ C c) {}
}
