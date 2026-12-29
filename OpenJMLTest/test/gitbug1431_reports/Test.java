// Calls, without a line annotation, that may violate a recommends clause of a library spec: each is reported.
// They are the original forms of calls in gitbug682, gitbug702, gitbug1093, gitbug1433 and the Types demo.
import java.security.*;
import java.util.*;
import javax.crypto.*;

class Test {
  // PriorityQueue has no spec file: the clause is inherited from Queue
  static void queue(PriorityQueue<Object> q) { q.add(null); }
  static void mapKey(Map<String,Integer> m, Integer v) { m.put(null, v); }
  static void mapQuery(Map<String,Integer> m) { boolean b = m.containsValue(null); }
  static void mapRemove(Map<String,Integer> m) { m.remove(null); }
  static void list(List<Integer> l) { /*@ nullable */ Integer i = l.get(0); }
  static <T> void generic(List<T> l) { /*@ nullable */ Integer i = (Integer)l.get(0); } // and a possible bad cast
  static void cipher(Cipher c, byte[] b) throws GeneralSecurityException { byte[] r = c.doFinal(b); }
  static void otherCatch(Cipher c, byte[] b) { try { c.doFinal(b); } catch (GeneralSecurityException e) {} }
}
