import org.jmlspecs.annotation.Nullable;
import java.util.Vector;

// Vector client tests that ESC does not yet verify (time out or fail), kept for RAC and as ESC known failures (#1374).
// Each wrong_ method negates every check of its twin, so each of its checks is reported (#1347).
// An exception test catches RuntimeException and checks the exception type and that the state is unchanged.
public class TestVectorEscFail {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        setHigh();
        wrong_setHigh();
        addAtHigh();
        wrong_addAtHigh();
        removeAt();
        wrong_removeAt();
        removeAtHigh();
        wrong_removeAtHigh();
        removeObject();
        wrong_removeObject();
        removeObjectAbsent();
        wrong_removeObjectAbsent();
        removeElementFound();
        wrong_removeElementFound();
        elements();
        wrong_elements();
        cloneTest();
        wrong_cloneTest();
        containsAll();
        wrong_containsAll();
        addAll();
        wrong_addAll();
        addAllAt();
        wrong_addAllAt();
        addAllAtHigh();
        wrong_addAllAtHigh();
        addAllAtNull();
        wrong_addAllAtNull();
        removeAllColl();
        wrong_removeAllColl();
        retainAll();
        wrong_retainAll();
        equalsTest();
        wrong_equalsTest();
        setSize();
        wrong_setSize();
    }

    public static void setHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.set(1, 5);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof ArrayIndexOutOfBoundsException;
            //@ check a.size() == 1;
            //@ check a.get(0) == 1;
        }
    }

    public static void wrong_setHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.set(1, 5);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
            //@ check !(a.size() == 1);
            //@ check !(a.get(0) == 1);
        }
    }

    public static void addAtHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.add(2, 5);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof ArrayIndexOutOfBoundsException;
            //@ check a.size() == 1;
            //@ check a.get(0) == 1;
        }
    }

    public static void wrong_addAtHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.add(2, 5);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
            //@ check !(a.size() == 1);
            //@ check !(a.get(0) == 1);
        }
    }

    public static void removeAt() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        Integer r = a.remove(0);
        //@ check r == 1;
        //@ check a.size() == 1;
        //@ check a.get(0) == 2;
    }

    public static void wrong_removeAt() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        Integer r = a.remove(0);
        //@ check !(r == 1);
        //@ check !(a.size() == 1);
        //@ check !(a.get(0) == 2);
    }

    public static void removeAtHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.remove(1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof ArrayIndexOutOfBoundsException;
            //@ check a.size() == 1;
            //@ check a.get(0) == 1;
        }
    }

    public static void wrong_removeAtHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.remove(1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
            //@ check !(a.size() == 1);
            //@ check !(a.get(0) == 1);
        }
    }

    public static void removeObject() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        boolean b = a.remove(one);
        //@ check b;
        //@ check a.isEmpty();
    }

    public static void wrong_removeObject() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        boolean b = a.remove(one);
        //@ check !(b);
        //@ check !(a.isEmpty());
    }

    public static void removeObjectAbsent() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        boolean b = a.remove(one);
        //@ check !b;
        //@ check a.isEmpty();
    }

    public static void wrong_removeObjectAbsent() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        boolean b = a.remove(one);
        //@ check !(!b);
        //@ check !(a.isEmpty());
    }

    public static void removeElementFound() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        boolean b = a.removeElement(one);
        //@ check b;
        //@ check a.isEmpty();
    }

    public static void wrong_removeElementFound() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        boolean b = a.removeElement(one);
        //@ check !(b);
        //@ check !(a.isEmpty());
    }

    public static void elements() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        java.util.Enumeration<Integer> en = a.elements();
        boolean h = en.hasMoreElements();
        //@ check h;
        Integer x = en.nextElement();
        //@ check x == 1;
        //@ check a.size() == 1;
    }

    public static void wrong_elements() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        java.util.Enumeration<Integer> en = a.elements();
        boolean h = en.hasMoreElements();
        //@ check !(h);
        Integer x = en.nextElement();
        //@ check !(x == 1);
        //@ check !(a.size() == 1);
    }

    public static void cloneTest() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Object o = a.clone();
        //@ check o != a;
        //@ check o instanceof Vector;
        //@ check ((Vector<?>)o).size() == 1;
        //@ check ((Vector<?>)o).get(0) == a.get(0);
    }

    public static void wrong_cloneTest() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Object o = a.clone();
        //@ check !(o != a);
        //@ check !(o instanceof Vector);
        //@ check !(((Vector<?>)o).size() == 1);
        //@ check !(((Vector<?>)o).get(0) == a.get(0));
    }

    public static void containsAll() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        b.addElement(one);
        boolean r = a.containsAll(b);
        //@ check r;
        //@ check a.size() == 1;
    }

    public static void wrong_containsAll() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        b.addElement(one);
        boolean r = a.containsAll(b);
        //@ check !(r);
        //@ check !(a.size() == 1);
    }

    public static void addAll() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        a.addElement(1);
        b.addElement(2);
        boolean r = a.addAll(b);
        //@ check r;
        //@ check a.size() == 2;
        //@ check a.get(0) == 1;
        //@ check a.get(1) == 2;
    }

    public static void wrong_addAll() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        a.addElement(1);
        b.addElement(2);
        boolean r = a.addAll(b);
        //@ check !(r);
        //@ check !(a.size() == 2);
        //@ check !(a.get(0) == 1);
        //@ check !(a.get(1) == 2);
    }

    public static void addAllAt() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        a.addElement(1);
        b.addElement(2);
        boolean r = a.addAll(0, b);
        //@ check r;
        //@ check a.size() == 2;
        //@ check a.get(0) == 2;
        //@ check a.get(1) == 1;
    }

    public static void wrong_addAllAt() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        a.addElement(1);
        b.addElement(2);
        boolean r = a.addAll(0, b);
        //@ check !(r);
        //@ check !(a.size() == 2);
        //@ check !(a.get(0) == 2);
        //@ check !(a.get(1) == 1);
    }

    public static void addAllAtHigh() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        b.addElement(2);
        try {
            a.addAll(1, b);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof IndexOutOfBoundsException;
            //@ check a.isEmpty();
        }
    }

    public static void wrong_addAllAtHigh() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        b.addElement(2);
        try {
            a.addAll(1, b);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof IndexOutOfBoundsException);
            //@ check !(a.isEmpty());
        }
    }

    public static void addAllAtNull() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.addAll(0, c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof NullPointerException;
            //@ check a.isEmpty();
        }
    }

    public static void wrong_addAllAtNull() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.addAll(0, c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof NullPointerException);
            //@ check !(a.isEmpty());
        }
    }

    public static void removeAllColl() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        b.addElement(one);
        boolean r = a.removeAll(b);
        //@ check r;
        //@ check a.isEmpty();
    }

    public static void wrong_removeAllColl() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        b.addElement(one);
        boolean r = a.removeAll(b);
        //@ check !(r);
        //@ check !(a.isEmpty());
    }

    public static void retainAll() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        a.addElement(1);
        boolean r = a.retainAll(b);
        //@ check r;
        //@ check a.isEmpty();
    }

    public static void wrong_retainAll() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        a.addElement(1);
        boolean r = a.retainAll(b);
        //@ check !(r);
        //@ check !(a.isEmpty());
    }

    public static void equalsTest() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        b.addElement(one);
        boolean q = a.equals(b);
        //@ check q;
        //@ check a.hashCode() == b.hashCode();
        b.addElement(one);
        q = a.equals(b);
        //@ check !q;
    }

    public static void wrong_equalsTest() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        b.addElement(one);
        boolean q = a.equals(b);
        //@ check !(q);
        //@ check !(a.hashCode() == b.hashCode());
        b.addElement(one);
        q = a.equals(b);
        //@ check !(!q);
    }

    public static void setSize() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        a.setSize(1);
        //@ check a.size() == 1;
        //@ check a.get(0) == 1;
    }

    public static void wrong_setSize() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        a.setSize(1);
        //@ check !(a.size() == 1);
        //@ check !(a.get(0) == 1);
    }
}
