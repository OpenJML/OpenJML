import org.jmlspecs.annotation.Nullable;
import java.util.Vector;

// Each wrong_ method negates every check of its twin, so each of its checks is reported (#1347).
// An exception test catches RuntimeException and checks the exception type and that the state is unchanged.
public class TestVector {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        wrong_empty_1();
        wrong_empty_2();
        wrong_empty_3();
        addElement();
        wrong_addElement_1();
        wrong_addElement_2();
        wrong_addElement_3();
        wrong_addElement_4();
        wrong_addElement_5();
        wrong_addElement_6();
        add();
        wrong_add_1();
        wrong_add_2();
        wrong_add_3();
        set();
        wrong_set_1();
        wrong_set_2();
        wrong_set_3();
        insertAtEnd();
        wrong_insertAtEnd_1();
        wrong_insertAtEnd_2();
        wrong_insertAtEnd_3();
        insertAtFront();
        wrong_insertAtFront_1();
        wrong_insertAtFront_2();
        wrong_insertAtFront_3();
        setElementAt();
        wrong_setElementAt_1();
        wrong_setElementAt_2();
        wrong_setElementAt_3();
        removeElementAt();
        wrong_removeElementAt_1();
        wrong_removeElementAt_2();
        removeAll();
        wrong_removeAll();
        ensureCapacity();
        wrong_ensureCapacity_1();
        wrong_ensureCapacity_2();
        trimToSize();
        wrong_trimToSize_1();
        wrong_trimToSize_2();
        wrong_trimToSize_3();
        indexFrom();
        wrong_indexFrom_1();
        wrong_indexFrom_2();
        wrong_indexFrom_3();
        nulls();
        wrong_nulls_1();
        wrong_nulls_2();
        copyInto();
        wrong_copyInto_1();
        wrong_copyInto_2();
        wrong_copyInto_3();
        addAt();
        wrong_addAt_1();
        wrong_addAt_2();
        wrong_addAt_3();
        clear();
        wrong_clear_1();
        wrong_clear_2();
        elementsEmpty();
        wrong_elementsEmpty();
        toArray();
        wrong_toArray_1();
        wrong_toArray_2();
        toArrayT();
        wrong_toArrayT_1();
        wrong_toArrayT_2();
        toStringTest();
        wrong_toStringTest_1();
        wrong_toStringTest_2();
        subList();
        wrong_subList_1();
        wrong_subList_2();
        removeAt();
        wrong_removeAt_1();
        wrong_removeAt_2();
        wrong_removeAt_3();
    }

    public static void empty() {
        Vector<Integer> a = new Vector<Integer>();
        //@ check a.isEmpty();
        //@ check a.size() == 0;
        int k = a.indexOf(1);
        //@ check k == -1;
    }

    public static void wrong_empty_1() {
        Vector<Integer> a = new Vector<Integer>();
        //@ check !(a.isEmpty());
    }

    public static void wrong_empty_2() {
        Vector<Integer> a = new Vector<Integer>();
        //@ check !(a.size() == 0);
    }

    public static void wrong_empty_3() {
        Vector<Integer> a = new Vector<Integer>();
        int k = a.indexOf(1);
        //@ check !(k == -1);
    }

    public static void addElement() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        //@ check a.size() == 2;
        //@ check !a.isEmpty();
        //@ check a.elementAt(0) == 1;
        //@ check a.elementAt(1) == 2;
        Integer f = a.firstElement();
        //@ check f == 1;
        Integer l = a.lastElement();
        //@ check l == 2;
    }

    public static void wrong_addElement_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        //@ check !(a.size() == 2);
    }

    public static void wrong_addElement_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        //@ check !(!a.isEmpty());
    }

    public static void wrong_addElement_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        //@ check !(a.elementAt(0) == 1);
    }

    public static void wrong_addElement_4() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        //@ check !(a.elementAt(1) == 2);
    }

    public static void wrong_addElement_5() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        Integer f = a.firstElement();
        //@ check !(f == 1);
    }

    public static void wrong_addElement_6() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        Integer f = a.firstElement();
        Integer l = a.lastElement();
        //@ check !(l == 2);
    }

    public static void add() {
        Vector<Integer> a = new Vector<Integer>();
        boolean b = a.add(3);
        //@ check b;
        //@ check a.size() == 1;
        //@ check a.get(0) == 3;
    }

    public static void wrong_add_1() {
        Vector<Integer> a = new Vector<Integer>();
        boolean b = a.add(3);
        //@ check !(b);
    }

    public static void wrong_add_2() {
        Vector<Integer> a = new Vector<Integer>();
        boolean b = a.add(3);
        //@ check !(a.size() == 1);
    }

    public static void wrong_add_3() {
        Vector<Integer> a = new Vector<Integer>();
        boolean b = a.add(3);
        //@ check !(a.get(0) == 3);
    }

    public static void set() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(3);
        Integer old = a.set(0, 4);
        //@ check old == 3;
        //@ check a.size() == 1;
        //@ check a.get(0) == 4;
    }

    public static void wrong_set_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(3);
        Integer old = a.set(0, 4);
        //@ check !(old == 3);
    }

    public static void wrong_set_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(3);
        Integer old = a.set(0, 4);
        //@ check !(a.size() == 1);
    }

    public static void wrong_set_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(3);
        Integer old = a.set(0, 4);
        //@ check !(a.get(0) == 4);
    }

    public static void insertAtEnd() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.insertElementAt(2, a.size());
        //@ check a.size() == 2;
        //@ check a.get(0) == 1;
        //@ check a.get(1) == 2;
    }

    public static void wrong_insertAtEnd_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.insertElementAt(2, a.size());
        //@ check !(a.size() == 2);
    }

    public static void wrong_insertAtEnd_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.insertElementAt(2, a.size());
        //@ check !(a.get(0) == 1);
    }

    public static void wrong_insertAtEnd_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.insertElementAt(2, a.size());
        //@ check !(a.get(1) == 2);
    }

    public static void insertAtFront() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.insertElementAt(2, 0);
        //@ check a.size() == 2;
        //@ check a.get(0) == 2;
        //@ check a.get(1) == 1;
    }

    public static void wrong_insertAtFront_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.insertElementAt(2, 0);
        //@ check !(a.size() == 2);
    }

    public static void wrong_insertAtFront_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.insertElementAt(2, 0);
        //@ check !(a.get(0) == 2);
    }

    public static void wrong_insertAtFront_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.insertElementAt(2, 0);
        //@ check !(a.get(1) == 1);
    }

    public static void setElementAt() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        a.setElementAt(5, 1);
        //@ check a.size() == 2;
        //@ check a.get(0) == 1;
        //@ check a.get(1) == 5;
    }

    public static void wrong_setElementAt_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        a.setElementAt(5, 1);
        //@ check !(a.size() == 2);
    }

    public static void wrong_setElementAt_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        a.setElementAt(5, 1);
        //@ check !(a.get(0) == 1);
    }

    public static void wrong_setElementAt_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        a.setElementAt(5, 1);
        //@ check !(a.get(1) == 5);
    }

    public static void removeElementAt() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        a.removeElementAt(0);
        //@ check a.size() == 1;
        //@ check a.get(0) == 2;
    }

    public static void wrong_removeElementAt_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        a.removeElementAt(0);
        //@ check !(a.size() == 1);
    }

    public static void wrong_removeElementAt_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        a.removeElementAt(0);
        //@ check !(a.get(0) == 2);
    }

    public static void removeAll() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.removeAllElements();
        //@ check a.isEmpty();
    }

    public static void wrong_removeAll() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.removeAllElements();
        //@ check !(a.isEmpty());
    }

    public static void ensureCapacity() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.ensureCapacity(20);
        //@ check a.size() == 1;
        //@ check a.get(0) == 1;
    }

    public static void wrong_ensureCapacity_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.ensureCapacity(20);
        //@ check !(a.size() == 1);
    }

    public static void wrong_ensureCapacity_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.ensureCapacity(20);
        //@ check !(a.get(0) == 1);
    }

    public static void trimToSize() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.trimToSize();
        //@ check a.size() == 1;
        //@ check a.get(0) == 1;
        //@ check a.capacity() == 1;
    }

    public static void wrong_trimToSize_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.trimToSize();
        //@ check !(a.size() == 1);
    }

    public static void wrong_trimToSize_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.trimToSize();
        //@ check !(a.get(0) == 1);
    }

    public static void wrong_trimToSize_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.trimToSize();
        //@ check !(a.capacity() == 1);
    }

    public static void indexFrom() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        int k = a.indexOf(one, 5);
        //@ check k == -1;
        k = a.lastIndexOf(one, -1);
        //@ check k == -1;
        k = a.indexOf(one, 0);
        //@ check k == 0;
    }

    public static void wrong_indexFrom_1() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        int k = a.indexOf(one, 5);
        //@ check !(k == -1);
    }

    public static void wrong_indexFrom_2() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        int k = a.indexOf(one, 5);
        k = a.lastIndexOf(one, -1);
        //@ check !(k == -1);
    }

    public static void wrong_indexFrom_3() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        int k = a.indexOf(one, 5);
        k = a.lastIndexOf(one, -1);
        k = a.indexOf(one, 0);
        //@ check !(k == 0);
    }

    public static void nulls() {
        Vector<@Nullable Integer> a = new Vector<@Nullable Integer>();
        boolean b = a.contains(null);
        //@ check b == a.contains(null);
        int k = a.indexOf(null);
        //@ check k >= -1;
    }

    public static void wrong_nulls_1() {
        Vector<@Nullable Integer> a = new Vector<@Nullable Integer>();
        boolean b = a.contains(null);
        //@ check !(b == a.contains(null));
    }

    public static void wrong_nulls_2() {
        Vector<@Nullable Integer> a = new Vector<@Nullable Integer>();
        boolean b = a.contains(null);
        int k = a.indexOf(null);
        //@ check !(k >= -1);
    }

    public static void copyInto() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        @Nullable Integer[] t = new Integer[3];
        a.copyInto(t);
        //@ check t[0] == 1;
        //@ check t[1] == 2;
        //@ check t[2] == null;
    }

    public static void wrong_copyInto_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        @Nullable Integer[] t = new Integer[3];
        a.copyInto(t);
        //@ check !(t[0] == 1);
    }

    public static void wrong_copyInto_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        @Nullable Integer[] t = new Integer[3];
        a.copyInto(t);
        //@ check !(t[1] == 2);
    }

    public static void wrong_copyInto_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        @Nullable Integer[] t = new Integer[3];
        a.copyInto(t);
        //@ check !(t[2] == null);
    }

    public static void addAt() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.add(0, 2);
        //@ check a.size() == 2;
        //@ check a.get(0) == 2;
        //@ check a.get(1) == 1;
    }

    public static void wrong_addAt_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.add(0, 2);
        //@ check !(a.size() == 2);
    }

    public static void wrong_addAt_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.add(0, 2);
        //@ check !(a.get(0) == 2);
    }

    public static void wrong_addAt_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.add(0, 2);
        //@ check !(a.get(1) == 1);
    }

    public static void clear() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.clear();
        //@ check a.isEmpty();
        //@ check a.size() == 0;
    }

    public static void wrong_clear_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.clear();
        //@ check !(a.isEmpty());
    }

    public static void wrong_clear_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.clear();
        //@ check !(a.size() == 0);
    }

    public static void elementsEmpty() {
        Vector<Integer> a = new Vector<Integer>();
        java.util.Enumeration<Integer> en = a.elements();
        boolean h = en.hasMoreElements();
        //@ check !h;
    }

    public static void wrong_elementsEmpty() {
        Vector<Integer> a = new Vector<Integer>();
        java.util.Enumeration<Integer> en = a.elements();
        boolean h = en.hasMoreElements();
        //@ check !(!h);
    }

    public static void toArray() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Object[] t = a.toArray();
        //@ check t.length == 1;
        //@ check t[0] == a.get(0);
    }

    public static void wrong_toArray_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Object[] t = a.toArray();
        //@ check !(t.length == 1);
    }

    public static void wrong_toArray_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Object[] t = a.toArray();
        //@ check !(t[0] == a.get(0));
    }

    public static void toArrayT() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Integer[] t = a.toArray(new Integer[0]);
        //@ check t.length == 1;
        //@ check t[0] == a.get(0);
    }

    public static void wrong_toArrayT_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Integer[] t = a.toArray(new Integer[0]);
        //@ check !(t.length == 1);
    }

    public static void wrong_toArrayT_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Integer[] t = a.toArray(new Integer[0]);
        //@ check !(t[0] == a.get(0));
    }

    public static void toStringTest() {
        Vector<Integer> a = new Vector<Integer>();
        String s = a.toString();
        //@ check s != null;
        //@ check a.isEmpty();
    }

    public static void wrong_toStringTest_1() {
        Vector<Integer> a = new Vector<Integer>();
        String s = a.toString();
        //@ check !(s != null);
    }

    public static void wrong_toStringTest_2() {
        Vector<Integer> a = new Vector<Integer>();
        String s = a.toString();
        //@ check !(a.isEmpty());
    }

    public static void subList() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        java.util.List<Integer> s = a.subList(1, 2);
        //@ check s.size() == 1;
        //@ check s.get(0) == 2;
    }

    public static void wrong_subList_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        java.util.List<Integer> s = a.subList(1, 2);
        //@ check !(s.size() == 1);
    }

    public static void wrong_subList_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        java.util.List<Integer> s = a.subList(1, 2);
        //@ check !(s.get(0) == 2);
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

    public static void wrong_removeAt_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        Integer r = a.remove(0);
        //@ check !(r == 1);
    }

    public static void wrong_removeAt_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        Integer r = a.remove(0);
        //@ check !(a.size() == 1);
    }

    public static void wrong_removeAt_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        Integer r = a.remove(0);
        //@ check !(a.get(0) == 2);
    }
}
