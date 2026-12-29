import java.util.*;
// #1093, #1380: null keys and values. A query with a null argument may throw NullPointerException
// (e.g. Hashtable) unless the map permits that null or does not throw, so these uses in specifications
// are reported as undefined; a successful put of a null shows the map permits it.
public class M {
    public void cvNull(Map<String,Integer> map) {
        //@ assert !map.containsValue(null) || map.containsValue(null); // reported
    }
    public void ckNull(Map<String,Integer> map) {
        map.clear();
        //@ assert !map.containsKey(null); // reported
    }
    public void abstractMapGetNull(AbstractMap<String,Integer> map) {
        //@ assert map.get(null) == null || map.get(null) != null; // reported
    }
    public void afterPutNullValue(Map<String,Integer> map, String k) {
        map.put(k, null); //@ allow NullPointerException;
        //@ assert map.containsValue(null);
    }
    public void afterPutNullKey(Map<String,Integer> map, Integer v) {
        map.put(null, v); //@ allow NullPointerException;
        //@ assert map.containsKey(null) && map.get(null) == v;
    }
    public void noQueryThrow(Map<String,Integer> map) {
        //@ assume !map.nullQueryThrows;
        map.clear();
        //@ assert !map.containsKey(null);
    }
    // put of a null: a Map or a Hashtable may throw, a HashMap does not, an EnumMap throws for a null key
    public void mapPutNull(Map<String,Integer> map, Integer v) {
        try { map.put(null, v); } catch (NullPointerException e) { /*@ assert false; @*/ } // reported
    }
    public void hashtablePutNullKey(Hashtable<String,Integer> map, Integer v) {
        try { map.put(null, v); /*@ assert false; @*/ } catch (NullPointerException e) { }
    }
    public void hashtablePutNullValue(Hashtable<String,Integer> map, String k) {
        try { map.put(k, null); /*@ assert false; @*/ } catch (NullPointerException e) { }
    }
    public void hashtablePutNullThrows(Hashtable<String,Integer> map, Integer v) {
        try { map.put(null, v); } catch (NullPointerException e) { /*@ assert false; @*/ } // reported
    }
    public void hashMapPutNull(HashMap<String,Integer> map) {
        try { map.put(null, null); } catch (NullPointerException e) { /*@ assert false; @*/ }
    }
    enum E { A }
    public void enumMapPutNullKey(EnumMap<E,Integer> map, Integer v) {
        try { map.put(null, v); /*@ assert false; @*/ } catch (NullPointerException e) { }
    }
    public void enumMapQueries(EnumMap<E,Integer> map) {
        //@ assert !map.containsKey(null) && map.get(null) == null;
    }
    public void putNullNotAllowed(Map<String,Integer> map, String k) {
        map.put(k, null); // reported: the map may not permit null values
    }
}
