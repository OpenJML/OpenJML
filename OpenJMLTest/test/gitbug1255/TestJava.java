// A container's equality follows the state of its elements; theHashCode agrees with isEqualTo (#1255)
import java.util.*;
import java.text.*;
import java.time.*;

public class TestJava {

    public static final class Elem {
        public int k; //@ in equalityState;

        //@ also public normal_behavior
        //@   reads this.equalityState, obj.equalityState;
        //@   ensures \result <==> (obj instanceof Elem && k == ((Elem)obj).k);
        //@ public model pure boolean isEqualTo(nullable Object obj);
    }

    // May change the state equality depends on
    //@ public normal_behavior
    //@   assignable o.equalityState;
    public static void touch(Object o) {}

    //@ public normal_behavior
    //@   assignable c.zone.equalityState;
    public static void touchZone(Calendar c) {}

    public static void listElement(List<Elem> a, List<Elem> b, Elem e) {
        //@ assume a.values.length > 0 && a.values[0] == e;
        //@ ghost boolean r = a.isEqualTo(b);
        touch(e);
        //@ check r == a.isEqualTo(b); // ERROR (not reported: #1386)
    }

    public static void listOther(List<Elem> a, List<Elem> b, Elem e) {
        //@ assume (\forall \bigint i; 0 <= i < a.values.length; a.values[i] != e);
        //@ assume (\forall \bigint i; 0 <= i < b.values.length; b.values[i] != e);
        //@ ghost boolean r = a.isEqualTo(b);
        touch(e);
        //@ check r == a.isEqualTo(b);
    }

    public static void entryKey(Map.Entry<Elem,Elem> a, Map.Entry<Elem,Elem> b) {
        //@ ghost boolean r = a.isEqualTo(b);
        //@ assume a.abstractKey != null;
        touch(a.getKey());
        //@ check r == a.isEqualTo(b); // ERROR (not reported: #1386)
    }

    public static void entryOther(Map.Entry<Elem,Elem> a, Map.Entry<Elem,Elem> b, Elem e) {
        //@ assume e != a.abstractKey && e != a.abstractValue && e != b.abstractKey && e != b.abstractValue;
        //@ ghost boolean r = a.isEqualTo(b);
        touch(e);
        //@ check r == a.isEqualTo(b);
    }

    public static void calendarOther(Calendar a, Calendar b, TimeZone z) {
        //@ assume z != a.zone && z != b.zone;
        //@ ghost boolean r = a.isEqualTo(b);
        touch(z);
        //@ check r == a.isEqualTo(b);
    }

    public static void calendarZone(Calendar a, Calendar b) {
        //@ ghost boolean r = a.isEqualTo(b);
        touchZone(a);
        //@ check r == a.isEqualTo(b); // ERROR
    }

    // Equal objects have equal hash codes; and equality is satisfiable (else the specs would be inconsistent)
    public static void year(Year a, Year b) {
        //@ assume a.isEqualTo(b) && a != b;
        int ha = a.hashCode();
        int hb = b.hashCode();
        //@ check ha == hb;
        //@ check false; // ERROR
    }

    public static void duration(Duration a, Duration b) {
        //@ assume a.isEqualTo(b) && a != b;
        int ha = a.hashCode();
        int hb = b.hashCode();
        //@ check ha == hb;
        //@ check false; // ERROR
    }

    public static void instant(Instant a, Instant b) {
        //@ assume a.isEqualTo(b) && a != b;
        int ha = a.hashCode();
        int hb = b.hashCode();
        //@ check ha == hb;
        //@ check false; // ERROR
    }

    public static void localDate(LocalDate a, LocalDate b) {
        //@ assume a.isEqualTo(b) && a != b;
        int ha = a.hashCode();
        int hb = b.hashCode();
        //@ check ha == hb;
        //@ check false; // ERROR
    }

    public static void optionalInt(OptionalInt a, OptionalInt b) {
        //@ assume a.isEqualTo(b) && a != b;
        int ha = a.hashCode();
        int hb = b.hashCode();
        //@ check ha == hb;
        //@ check false; // ERROR
    }

    public static void optionalLong(OptionalLong a, OptionalLong b) {
        //@ assume a.isEqualTo(b) && a != b;
        int ha = a.hashCode();
        int hb = b.hashCode();
        //@ check ha == hb;
        //@ check false; // ERROR
    }

    public static void fieldPosition(FieldPosition a, FieldPosition b) {
        //@ assume a.isEqualTo(b) && a != b;
        int ha = a.hashCode();
        int hb = b.hashCode();
        //@ check ha == hb;
        //@ check false; // ERROR
    }

    public static void parsePosition(ParsePosition a, ParsePosition b) {
        //@ assume a.isEqualTo(b) && a != b;
        int ha = a.hashCode();
        int hb = b.hashCode();
        //@ check ha == hb;
        //@ check false; // ERROR
    }

    // Values of different types are not equal, though their values agree
    public static void shortInteger() {
        Short s = Short.valueOf((short)42); // 'Short s = 42' is tested in gitbug1377
        Integer i = Integer.valueOf(42);
        //@ check !s.isEqualTo(i);
        //@ check s.uniqueHash != i.uniqueHash;
    }
}
