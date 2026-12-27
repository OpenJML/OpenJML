import org.jmlspecs.annotation.Nullable;
import java.util.Vector;

// Vector client tests that ESC does not yet verify (time out or fail), kept for RAC and as ESC known failures (#1374).
// Each wrong_ method negates every check of its twin, so each of its checks is reported (#1347).
// An exception test catches RuntimeException and checks the exception type and that the state is unchanged.
public class TestVectorEscFail {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        setHigh();
        wrong_setHigh_1();
        wrong_setHigh_2();
        wrong_setHigh_3();
        addAtHigh();
        wrong_addAtHigh_1();
        wrong_addAtHigh_2();
        wrong_addAtHigh_3();
        removeAtHigh();
        wrong_removeAtHigh_1();
        wrong_removeAtHigh_2();
        wrong_removeAtHigh_3();
        removeObject();
        wrong_removeObject_1();
        wrong_removeObject_2();
        removeObjectAbsent();
        wrong_removeObjectAbsent_1();
        wrong_removeObjectAbsent_2();
        removeElementFound();
        wrong_removeElementFound_1();
        wrong_removeElementFound_2();
        elements();
        wrong_elements_1();
        wrong_elements_2();
        wrong_elements_3();
        cloneTest();
        wrong_cloneTest_1();
        wrong_cloneTest_2();
        wrong_cloneTest_3();
        wrong_cloneTest_4();
        containsAll();
        wrong_containsAll_1();
        wrong_containsAll_2();
        addAll();
        wrong_addAll_1();
        wrong_addAll_2();
        wrong_addAll_3();
        wrong_addAll_4();
        addAllAt();
        wrong_addAllAt_1();
        wrong_addAllAt_2();
        wrong_addAllAt_3();
        wrong_addAllAt_4();
        addAllAtHigh();
        wrong_addAllAtHigh_1();
        wrong_addAllAtHigh_2();
        addAllAtNull();
        wrong_addAllAtNull_1();
        wrong_addAllAtNull_2();
        removeAllColl();
        wrong_removeAllColl_1();
        wrong_removeAllColl_2();
        retainAll();
        wrong_retainAll_1();
        wrong_retainAll_2();
        equalsTest();
        wrong_equalsTest_1();
        wrong_equalsTest_2();
        wrong_equalsTest_3();
        setSize();
        wrong_setSize_1();
        wrong_setSize_2();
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

    public static void wrong_setHigh_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.set(1, 5);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
        }
    }

    public static void wrong_setHigh_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.set(1, 5);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(a.size() == 1);
        }
    }

    public static void wrong_setHigh_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.set(1, 5);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_addAtHigh_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.add(2, 5);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
        }
    }

    public static void wrong_addAtHigh_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.add(2, 5);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(a.size() == 1);
        }
    }

    public static void wrong_addAtHigh_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.add(2, 5);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(a.get(0) == 1);
        }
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

    public static void wrong_removeAtHigh_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.remove(1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
        }
    }

    public static void wrong_removeAtHigh_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.remove(1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(a.size() == 1);
        }
    }

    public static void wrong_removeAtHigh_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.remove(1);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_removeObject_1() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        boolean b = a.remove(one);
        //@ check !(b);
    }

    public static void wrong_removeObject_2() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        boolean b = a.remove(one);
        //@ check !(a.isEmpty());
    }

    public static void removeObjectAbsent() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        boolean b = a.remove(one);
        //@ check !b;
        //@ check a.isEmpty();
    }

    public static void wrong_removeObjectAbsent_1() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        boolean b = a.remove(one);
        //@ check !(!b);
    }

    public static void wrong_removeObjectAbsent_2() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        boolean b = a.remove(one);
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

    public static void wrong_removeElementFound_1() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        boolean b = a.removeElement(one);
        //@ check !(b);
    }

    public static void wrong_removeElementFound_2() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        boolean b = a.removeElement(one);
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

    public static void wrong_elements_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        java.util.Enumeration<Integer> en = a.elements();
        boolean h = en.hasMoreElements();
        //@ check !(h);
    }

    public static void wrong_elements_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        java.util.Enumeration<Integer> en = a.elements();
        boolean h = en.hasMoreElements();
        Integer x = en.nextElement();
        //@ check !(x == 1);
    }

    public static void wrong_elements_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        java.util.Enumeration<Integer> en = a.elements();
        boolean h = en.hasMoreElements();
        Integer x = en.nextElement();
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

    public static void wrong_cloneTest_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Object o = a.clone();
        //@ check !(o != a);
    }

    public static void wrong_cloneTest_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Object o = a.clone();
        //@ check !(o instanceof Vector);
    }

    public static void wrong_cloneTest_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Object o = a.clone();
        //@ check !(((Vector<?>)o).size() == 1);
    }

    public static void wrong_cloneTest_4() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Object o = a.clone();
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

    public static void wrong_containsAll_1() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        b.addElement(one);
        boolean r = a.containsAll(b);
        //@ check !(r);
    }

    public static void wrong_containsAll_2() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        b.addElement(one);
        boolean r = a.containsAll(b);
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

    public static void wrong_addAll_1() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        a.addElement(1);
        b.addElement(2);
        boolean r = a.addAll(b);
        //@ check !(r);
    }

    public static void wrong_addAll_2() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        a.addElement(1);
        b.addElement(2);
        boolean r = a.addAll(b);
        //@ check !(a.size() == 2);
    }

    public static void wrong_addAll_3() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        a.addElement(1);
        b.addElement(2);
        boolean r = a.addAll(b);
        //@ check !(a.get(0) == 1);
    }

    public static void wrong_addAll_4() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        a.addElement(1);
        b.addElement(2);
        boolean r = a.addAll(b);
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

    public static void wrong_addAllAt_1() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        a.addElement(1);
        b.addElement(2);
        boolean r = a.addAll(0, b);
        //@ check !(r);
    }

    public static void wrong_addAllAt_2() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        a.addElement(1);
        b.addElement(2);
        boolean r = a.addAll(0, b);
        //@ check !(a.size() == 2);
    }

    public static void wrong_addAllAt_3() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        a.addElement(1);
        b.addElement(2);
        boolean r = a.addAll(0, b);
        //@ check !(a.get(0) == 2);
    }

    public static void wrong_addAllAt_4() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        a.addElement(1);
        b.addElement(2);
        boolean r = a.addAll(0, b);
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

    public static void wrong_addAllAtHigh_1() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        b.addElement(2);
        try {
            a.addAll(1, b);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof IndexOutOfBoundsException);
        }
    }

    public static void wrong_addAllAtHigh_2() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        b.addElement(2);
        try {
            a.addAll(1, b);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_addAllAtNull_1() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.addAll(0, c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof NullPointerException);
        }
    }

    public static void wrong_addAllAtNull_2() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.addAll(0, c);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_removeAllColl_1() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        b.addElement(one);
        boolean r = a.removeAll(b);
        //@ check !(r);
    }

    public static void wrong_removeAllColl_2() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        b.addElement(one);
        boolean r = a.removeAll(b);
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

    public static void wrong_retainAll_1() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        a.addElement(1);
        boolean r = a.retainAll(b);
        //@ check !(r);
    }

    public static void wrong_retainAll_2() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        a.addElement(1);
        boolean r = a.retainAll(b);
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

    public static void wrong_equalsTest_1() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        b.addElement(one);
        boolean q = a.equals(b);
        //@ check !(q);
    }

    public static void wrong_equalsTest_2() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        b.addElement(one);
        boolean q = a.equals(b);
        //@ check !(a.hashCode() == b.hashCode());
    }

    public static void wrong_equalsTest_3() {
        Vector<Integer> a = new Vector<Integer>();
        Vector<Integer> b = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        b.addElement(one);
        boolean q = a.equals(b);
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

    public static void wrong_setSize_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        a.setSize(1);
        //@ check !(a.size() == 1);
    }

    public static void wrong_setSize_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        a.setSize(1);
        //@ check !(a.get(0) == 1);
    }
}
