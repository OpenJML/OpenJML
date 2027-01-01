// Model fields of a value whose type is a type variable bounded by another type variable (#1534)
public class Test {

    static class E<K> {
        //@ public model nullable K key; in objectState;
    }

    //@ requires e.key != null;
    public static <K> void variable(E<K> e) {
        //@ check e.key.uniqueHash() == e.key.uniqueHash();
        //@ check e.key.uniqueHash() == 0; // ERROR
    }

    //@ requires e.key != null;
    public static <K> void wildcard(E<? extends K> e) {
        //@ check e.key.uniqueHash() == e.key.uniqueHash();
        //@ check e.key.uniqueHash() == 0; // ERROR
    }

    //@ requires e.key != null;
    public static <K, L extends K> void bounded(E<? extends L> e) {
        //@ check e.key.uniqueHash() == e.key.uniqueHash();
        //@ check e.key.uniqueHash() == 0; // ERROR
    }
}
