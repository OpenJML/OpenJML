// ESC's static initialization knows the default values of ghost static fields of JML types (#1399)
public class TestJava {
    //@ ghost public static \bigint zint;
    //@ public static invariant zint == 0;
    //@ ghost public static \string zstring;
    //@ public static invariant zstring.isEmpty();
    //@ ghost public static \seq<Object> zseq;
    //@ public static invariant zseq.isEmpty();
    //@ ghost public static \set<Object> zset;
    //@ public static invariant zset.isEmpty();
    //@ ghost public static \map<Object,Integer> zmap;
    //@ public static invariant zmap.isEmpty();
    //@ ghost public static \array<Object> zarray;
    //@ public static invariant zarray.length == 0;
    //@ ghost public static \range zrange;
    //@ public static invariant zrange.isEmpty();
}
