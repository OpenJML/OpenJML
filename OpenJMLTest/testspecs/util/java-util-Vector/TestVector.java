import org.jmlspecs.annotation.Nullable;
import java.util.Vector;

// Each wrong_ method negates every check of its twin, so each of its checks is reported (#1347).
// An exception test catches RuntimeException and checks the exception type and that the state is unchanged.
public class TestVector {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        wrong_empty();
        addElement();
        wrong_addElement();
        add();
        wrong_add();
        set();
        wrong_set();
        insertAtEnd();
        wrong_insertAtEnd();
        insertAtFront();
        wrong_insertAtFront();
        setElementAt();
        wrong_setElementAt();
        removeElementAt();
        wrong_removeElementAt();
        removeAll();
        wrong_removeAll();
        setSize();
        wrong_setSize();
        ensureCapacity();
        wrong_ensureCapacity();
        trimToSize();
        wrong_trimToSize();
        indexFrom();
        wrong_indexFrom();
        nulls();
        wrong_nulls();
        ctorNegative();
        wrong_ctorNegative();
        ctorNegative2();
        wrong_ctorNegative2();
        negativeIncrement();
        wrong_negativeIncrement();
        ctorNull();
        wrong_ctorNull();
        copyInto();
        wrong_copyInto();
        copyIntoNull();
        wrong_copyIntoNull();
        copyIntoShort();
        wrong_copyIntoShort();
        copyIntoStore();
        wrong_copyIntoStore();
        elementAtHigh();
        wrong_elementAtHigh();
        elementAtLow();
        wrong_elementAtLow();
        getHigh();
        wrong_getHigh();
        setElementAtHigh();
        wrong_setElementAtHigh();
        removeElementAtHigh();
        wrong_removeElementAtHigh();
        insertElementAtHigh();
        wrong_insertElementAtHigh();
        setSizeNegative();
        wrong_setSizeNegative();
        indexOfNegative();
        wrong_indexOfNegative();
        lastIndexOfHigh();
        wrong_lastIndexOfHigh();
        firstEmpty();
        wrong_firstEmpty();
        lastEmpty();
        wrong_lastEmpty();
        addAt();
        wrong_addAt();
        clear();
        wrong_clear();
        elementsEmpty();
        wrong_elementsEmpty();
        toArray();
        wrong_toArray();
        toArrayT();
        wrong_toArrayT();
        toArrayNull();
        wrong_toArrayNull();
        containsAllNull();
        wrong_containsAllNull();
        addAllNull();
        wrong_addAllNull();
        removeAllNull();
        wrong_removeAllNull();
        retainAllNull();
        wrong_retainAllNull();
        toStringTest();
        wrong_toStringTest();
        subList();
        wrong_subList();
        subListBad();
        wrong_subListBad();
    }

    public static void empty() {
        Vector<Integer> a = new Vector<Integer>();
        //@ check a.isEmpty();
        //@ check a.size() == 0;
        int k = a.indexOf(1);
        //@ check k == -1;
    }

    public static void wrong_empty() {
        Vector<Integer> a = new Vector<Integer>();
        //@ check !(a.isEmpty());
        //@ check !(a.size() == 0);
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

    public static void wrong_addElement() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        //@ check !(a.size() == 2);
        //@ check !(!a.isEmpty());
        //@ check !(a.elementAt(0) == 1);
        //@ check !(a.elementAt(1) == 2);
        Integer f = a.firstElement();
        //@ check !(f == 1);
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

    public static void wrong_add() {
        Vector<Integer> a = new Vector<Integer>();
        boolean b = a.add(3);
        //@ check !(b);
        //@ check !(a.size() == 1);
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

    public static void wrong_set() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(3);
        Integer old = a.set(0, 4);
        //@ check !(old == 3);
        //@ check !(a.size() == 1);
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

    public static void wrong_insertAtEnd() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.insertElementAt(2, a.size());
        //@ check !(a.size() == 2);
        //@ check !(a.get(0) == 1);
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

    public static void wrong_insertAtFront() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.insertElementAt(2, 0);
        //@ check !(a.size() == 2);
        //@ check !(a.get(0) == 2);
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

    public static void wrong_setElementAt() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        a.setElementAt(5, 1);
        //@ check !(a.size() == 2);
        //@ check !(a.get(0) == 1);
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

    public static void wrong_removeElementAt() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        a.removeElementAt(0);
        //@ check !(a.size() == 1);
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

    public static void ensureCapacity() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.ensureCapacity(20);
        //@ check a.size() == 1;
        //@ check a.get(0) == 1;
    }

    public static void wrong_ensureCapacity() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.ensureCapacity(20);
        //@ check !(a.size() == 1);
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

    public static void wrong_trimToSize() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.trimToSize();
        //@ check !(a.size() == 1);
        //@ check !(a.get(0) == 1);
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

    public static void wrong_indexFrom() {
        Vector<Integer> a = new Vector<Integer>();
        Integer one = 1;
        a.addElement(one);
        int k = a.indexOf(one, 5);
        //@ check !(k == -1);
        k = a.lastIndexOf(one, -1);
        //@ check !(k == -1);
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

    public static void wrong_nulls() {
        Vector<@Nullable Integer> a = new Vector<@Nullable Integer>();
        boolean b = a.contains(null);
        //@ check !(b == a.contains(null));
        int k = a.indexOf(null);
        //@ check !(k >= -1);
    }

    public static void ctorNegative() {
        try {
            new Vector<Integer>(-1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof IllegalArgumentException;
        }
    }

    public static void wrong_ctorNegative() {
        try {
            new Vector<Integer>(-1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof IllegalArgumentException);
        }
    }

    public static void ctorNegative2() {
        try {
            new Vector<Integer>(-1, 2);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof IllegalArgumentException;
        }
    }

    public static void wrong_ctorNegative2() {
        try {
            new Vector<Integer>(-1, 2);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof IllegalArgumentException);
        }
    }

    public static void negativeIncrement() {
        Vector<Integer> a = new Vector<Integer>(2, -1);
        //@ check a.capacity() == 2;
        a.ensureCapacity(3);
        //@ check a.capacity() == 4;
        //@ check a.isEmpty();
    }

    public static void wrong_negativeIncrement() {
        Vector<Integer> a = new Vector<Integer>(2, -1);
        //@ check !(a.capacity() == 2);
        a.ensureCapacity(3);
        //@ check !(a.capacity() == 4);
        //@ check !(a.isEmpty());
    }

    public static void ctorNull() {
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            new Vector<Integer>(c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof NullPointerException;
        }
    }

    public static void wrong_ctorNull() {
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            new Vector<Integer>(c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof NullPointerException);
        }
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

    public static void wrong_copyInto() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        @Nullable Integer[] t = new Integer[3];
        a.copyInto(t);
        //@ check !(t[0] == 1);
        //@ check !(t[1] == 2);
        //@ check !(t[2] == null);
    }

    public static void copyIntoNull() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Integer /*@ nullable */ [] t = null;
        try {
            a.copyInto(t);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof NullPointerException;
            //@ check a.size() == 1;
        }
    }

    public static void wrong_copyIntoNull() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Integer /*@ nullable */ [] t = null;
        try {
            a.copyInto(t);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof NullPointerException);
            //@ check !(a.size() == 1);
        }
    }

    public static void copyIntoShort() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        @Nullable Integer[] t = new Integer[1];
        try {
            a.copyInto(t);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof IndexOutOfBoundsException;
            //@ check t[0] == null;
        }
    }

    public static void wrong_copyIntoShort() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        @Nullable Integer[] t = new Integer[1];
        try {
            a.copyInto(t);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof IndexOutOfBoundsException);
            //@ check !(t[0] == null);
        }
    }

    public static void copyIntoStore() {
        Vector<Object> a = new Vector<Object>();
        a.addElement(1);
        String[] t = new String[1];
        try {
            a.copyInto(t);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof ArrayStoreException;
            //@ check a.size() == 1;
        }
    }

    public static void wrong_copyIntoStore() {
        Vector<Object> a = new Vector<Object>();
        a.addElement(1);
        String[] t = new String[1];
        try {
            a.copyInto(t);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayStoreException);
            //@ check !(a.size() == 1);
        }
    }

    public static void elementAtHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.elementAt(1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof ArrayIndexOutOfBoundsException;
            //@ check a.size() == 1;
            //@ check a.get(0) == 1;
        }
    }

    public static void wrong_elementAtHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.elementAt(1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
            //@ check !(a.size() == 1);
            //@ check !(a.get(0) == 1);
        }
    }

    public static void elementAtLow() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.elementAt(-1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof ArrayIndexOutOfBoundsException;
            //@ check a.size() == 1;
            //@ check a.get(0) == 1;
        }
    }

    public static void wrong_elementAtLow() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.elementAt(-1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
            //@ check !(a.size() == 1);
            //@ check !(a.get(0) == 1);
        }
    }

    public static void getHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.get(1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof ArrayIndexOutOfBoundsException;
            //@ check a.size() == 1;
            //@ check a.get(0) == 1;
        }
    }

    public static void wrong_getHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.get(1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
            //@ check !(a.size() == 1);
            //@ check !(a.get(0) == 1);
        }
    }

    public static void setElementAtHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.setElementAt(5, 1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof ArrayIndexOutOfBoundsException;
            //@ check a.size() == 1;
            //@ check a.get(0) == 1;
        }
    }

    public static void wrong_setElementAtHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.setElementAt(5, 1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
            //@ check !(a.size() == 1);
            //@ check !(a.get(0) == 1);
        }
    }

    public static void removeElementAtHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.removeElementAt(1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof ArrayIndexOutOfBoundsException;
            //@ check a.size() == 1;
            //@ check a.get(0) == 1;
        }
    }

    public static void wrong_removeElementAtHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.removeElementAt(1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
            //@ check !(a.size() == 1);
            //@ check !(a.get(0) == 1);
        }
    }

    public static void insertElementAtHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.insertElementAt(5, 2);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof ArrayIndexOutOfBoundsException;
            //@ check a.size() == 1;
            //@ check a.get(0) == 1;
        }
    }

    public static void wrong_insertElementAtHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.insertElementAt(5, 2);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
            //@ check !(a.size() == 1);
            //@ check !(a.get(0) == 1);
        }
    }

    public static void setSizeNegative() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.setSize(-1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof ArrayIndexOutOfBoundsException;
            //@ check a.size() == 1;
            //@ check a.get(0) == 1;
        }
    }

    public static void wrong_setSizeNegative() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.setSize(-1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
            //@ check !(a.size() == 1);
            //@ check !(a.get(0) == 1);
        }
    }

    public static void indexOfNegative() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.indexOf(1, -1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof ArrayIndexOutOfBoundsException;
            //@ check a.size() == 1;
            //@ check a.get(0) == 1;
        }
    }

    public static void wrong_indexOfNegative() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.indexOf(1, -1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
            //@ check !(a.size() == 1);
            //@ check !(a.get(0) == 1);
        }
    }

    public static void lastIndexOfHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.lastIndexOf(1, 1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof IndexOutOfBoundsException;
            //@ check a.size() == 1;
            //@ check a.get(0) == 1;
        }
    }

    public static void wrong_lastIndexOfHigh() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.lastIndexOf(1, 1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof IndexOutOfBoundsException);
            //@ check !(a.size() == 1);
            //@ check !(a.get(0) == 1);
        }
    }

    public static void firstEmpty() {
        Vector<Integer> a = new Vector<Integer>();
        try {
            a.firstElement();
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof java.util.NoSuchElementException;
            //@ check a.isEmpty();
        }
    }

    public static void wrong_firstEmpty() {
        Vector<Integer> a = new Vector<Integer>();
        try {
            a.firstElement();
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof java.util.NoSuchElementException);
            //@ check !(a.isEmpty());
        }
    }

    public static void lastEmpty() {
        Vector<Integer> a = new Vector<Integer>();
        try {
            a.lastElement();
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof java.util.NoSuchElementException;
            //@ check a.isEmpty();
        }
    }

    public static void wrong_lastEmpty() {
        Vector<Integer> a = new Vector<Integer>();
        try {
            a.lastElement();
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof java.util.NoSuchElementException);
            //@ check !(a.isEmpty());
        }
    }

    public static void addAt() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.add(0, 2);
        //@ check a.size() == 2;
        //@ check a.get(0) == 2;
        //@ check a.get(1) == 1;
    }

    public static void wrong_addAt() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.add(0, 2);
        //@ check !(a.size() == 2);
        //@ check !(a.get(0) == 2);
        //@ check !(a.get(1) == 1);
    }

    public static void clear() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.clear();
        //@ check a.isEmpty();
        //@ check a.size() == 0;
    }

    public static void wrong_clear() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.clear();
        //@ check !(a.isEmpty());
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

    public static void wrong_toArray() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Object[] t = a.toArray();
        //@ check !(t.length == 1);
        //@ check !(t[0] == a.get(0));
    }

    public static void toArrayT() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Integer[] t = a.toArray(new Integer[0]);
        //@ check t.length == 1;
        //@ check t[0] == a.get(0);
    }

    public static void wrong_toArrayT() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Integer[] t = a.toArray(new Integer[0]);
        //@ check !(t.length == 1);
        //@ check !(t[0] == a.get(0));
    }

    public static void toArrayNull() {
        Vector<Integer> a = new Vector<Integer>();
        Integer /*@ nullable */ [] t = null;
        try {
            a.toArray(t);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof NullPointerException;
            //@ check a.isEmpty();
        }
    }

    public static void wrong_toArrayNull() {
        Vector<Integer> a = new Vector<Integer>();
        Integer /*@ nullable */ [] t = null;
        try {
            a.toArray(t);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof NullPointerException);
            //@ check !(a.isEmpty());
        }
    }

    public static void containsAllNull() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.containsAll(c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof NullPointerException;
            //@ check a.isEmpty();
        }
    }

    public static void wrong_containsAllNull() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.containsAll(c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof NullPointerException);
            //@ check !(a.isEmpty());
        }
    }

    public static void addAllNull() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.addAll(c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof NullPointerException;
            //@ check a.isEmpty();
        }
    }

    public static void wrong_addAllNull() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.addAll(c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof NullPointerException);
            //@ check !(a.isEmpty());
        }
    }

    public static void removeAllNull() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.removeAll(c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof NullPointerException;
            //@ check a.isEmpty();
        }
    }

    public static void wrong_removeAllNull() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.removeAll(c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof NullPointerException);
            //@ check !(a.isEmpty());
        }
    }

    public static void retainAllNull() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.retainAll(c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof NullPointerException;
            //@ check a.isEmpty();
        }
    }

    public static void wrong_retainAllNull() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.retainAll(c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof NullPointerException);
            //@ check !(a.isEmpty());
        }
    }

    public static void toStringTest() {
        Vector<Integer> a = new Vector<Integer>();
        String s = a.toString();
        //@ check s != null;
        //@ check a.isEmpty();
    }

    public static void wrong_toStringTest() {
        Vector<Integer> a = new Vector<Integer>();
        String s = a.toString();
        //@ check !(s != null);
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

    public static void wrong_subList() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        java.util.List<Integer> s = a.subList(1, 2);
        //@ check !(s.size() == 1);
        //@ check !(s.get(0) == 2);
    }

    public static void subListBad() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.subList(0, 2);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof IndexOutOfBoundsException;
            //@ check a.size() == 1;
        }
    }

    public static void wrong_subListBad() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.subList(0, 2);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof IndexOutOfBoundsException);
            //@ check !(a.size() == 1);
        }
    }
}
