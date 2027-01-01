import org.jmlspecs.annotation.Nullable;
import java.util.Vector;
import java.util.*;

// Each wrong_ method negates every check of its twin, so each of its checks is reported (#1347).
// An exception test catches RuntimeException and checks the exception type and that the state is unchanged.
public class TestVectorExceptions {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        ctorNegative();
        wrong_ctorNegative();
        ctorNegative2();
        wrong_ctorNegative2();
        negativeIncrement();
        wrong_negativeIncrement_1();
        wrong_negativeIncrement_2();
        wrong_negativeIncrement_3();
        ctorNull();
        wrong_ctorNull();
        copyIntoNull();
        wrong_copyIntoNull_1();
        wrong_copyIntoNull_2();
        copyIntoShort();
        wrong_copyIntoShort_1();
        wrong_copyIntoShort_2();
        copyIntoStore();
        wrong_copyIntoStore_1();
        wrong_copyIntoStore_2();
        elementAtHigh();
        wrong_elementAtHigh_1();
        wrong_elementAtHigh_2();
        wrong_elementAtHigh_3();
        elementAtLow();
        wrong_elementAtLow_1();
        wrong_elementAtLow_2();
        wrong_elementAtLow_3();
        getHigh();
        wrong_getHigh_1();
        wrong_getHigh_2();
        wrong_getHigh_3();
        setElementAtHigh();
        wrong_setElementAtHigh_1();
        wrong_setElementAtHigh_2();
        wrong_setElementAtHigh_3();
        removeElementAtHigh();
        wrong_removeElementAtHigh_1();
        wrong_removeElementAtHigh_2();
        wrong_removeElementAtHigh_3();
        insertElementAtHigh();
        wrong_insertElementAtHigh_1();
        wrong_insertElementAtHigh_2();
        wrong_insertElementAtHigh_3();
        setSizeNegative();
        wrong_setSizeNegative_1();
        wrong_setSizeNegative_2();
        wrong_setSizeNegative_3();
        indexOfNegative();
        wrong_indexOfNegative_1();
        wrong_indexOfNegative_2();
        wrong_indexOfNegative_3();
        lastIndexOfHigh();
        wrong_lastIndexOfHigh_1();
        wrong_lastIndexOfHigh_2();
        wrong_lastIndexOfHigh_3();
        firstEmpty();
        wrong_firstEmpty_1();
        wrong_firstEmpty_2();
        lastEmpty();
        wrong_lastEmpty_1();
        wrong_lastEmpty_2();
        toArrayNull();
        wrong_toArrayNull_1();
        wrong_toArrayNull_2();
        containsAllNull();
        wrong_containsAllNull_1();
        wrong_containsAllNull_2();
        addAllNull();
        wrong_addAllNull_1();
        wrong_addAllNull_2();
        removeAllNull();
        wrong_removeAllNull_1();
        wrong_removeAllNull_2();
        retainAllNull();
        wrong_retainAllNull_1();
        wrong_retainAllNull_2();
        subListBad();
        wrong_subListBad_1();
        wrong_subListBad_2();
        spliterators(new Vector<String>(List.of("a", "b")));
        iterators(new Vector<String>(List.of("a", "b")));
        listIterators(new Vector<String>(List.of("a", "b")));
        badListIterator(new Vector<String>(List.of("a", "b")));
        sortNullForEach(new Vector<String>(List.of("a", "b")));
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

    public static void wrong_negativeIncrement_1() {
        Vector<Integer> a = new Vector<Integer>(2, -1);
        //@ check !(a.capacity() == 2);
    }

    public static void wrong_negativeIncrement_2() {
        Vector<Integer> a = new Vector<Integer>(2, -1);
        a.ensureCapacity(3);
        //@ check !(a.capacity() == 4);
    }

    public static void wrong_negativeIncrement_3() {
        Vector<Integer> a = new Vector<Integer>(2, -1);
        a.ensureCapacity(3);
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

    public static void wrong_copyIntoNull_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Integer /*@ nullable */ [] t = null;
        try {
            a.copyInto(t);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof NullPointerException);
        }
    }

    public static void wrong_copyIntoNull_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        Integer /*@ nullable */ [] t = null;
        try {
            a.copyInto(t);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_copyIntoShort_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        @Nullable Integer[] t = new Integer[1];
        try {
            a.copyInto(t);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof IndexOutOfBoundsException);
        }
    }

    public static void wrong_copyIntoShort_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        a.addElement(2);
        @Nullable Integer[] t = new Integer[1];
        try {
            a.copyInto(t);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(t[0] == null);
        }
    }

    public static void copyIntoStore() {
        Vector<Object> a = new Vector<Object>();
        a.addElement(1);
        @Nullable String[] t = new String[1];
        try {
            a.copyInto(t);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check e instanceof ArrayStoreException;
            //@ check a.size() == 1;
        }
    }

    public static void wrong_copyIntoStore_1() {
        Vector<Object> a = new Vector<Object>();
        a.addElement(1);
        @Nullable String[] t = new String[1];
        try {
            a.copyInto(t);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayStoreException);
        }
    }

    public static void wrong_copyIntoStore_2() {
        Vector<Object> a = new Vector<Object>();
        a.addElement(1);
        @Nullable String[] t = new String[1];
        try {
            a.copyInto(t);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_elementAtHigh_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.elementAt(1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
        }
    }

    public static void wrong_elementAtHigh_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.elementAt(1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(a.size() == 1);
        }
    }

    public static void wrong_elementAtHigh_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.elementAt(1);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_elementAtLow_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.elementAt(-1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
        }
    }

    public static void wrong_elementAtLow_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.elementAt(-1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(a.size() == 1);
        }
    }

    public static void wrong_elementAtLow_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.elementAt(-1);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_getHigh_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.get(1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
        }
    }

    public static void wrong_getHigh_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.get(1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(a.size() == 1);
        }
    }

    public static void wrong_getHigh_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.get(1);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_setElementAtHigh_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.setElementAt(5, 1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
        }
    }

    public static void wrong_setElementAtHigh_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.setElementAt(5, 1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(a.size() == 1);
        }
    }

    public static void wrong_setElementAtHigh_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.setElementAt(5, 1);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_removeElementAtHigh_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.removeElementAt(1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
        }
    }

    public static void wrong_removeElementAtHigh_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.removeElementAt(1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(a.size() == 1);
        }
    }

    public static void wrong_removeElementAtHigh_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.removeElementAt(1);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_insertElementAtHigh_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.insertElementAt(5, 2);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
        }
    }

    public static void wrong_insertElementAtHigh_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.insertElementAt(5, 2);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(a.size() == 1);
        }
    }

    public static void wrong_insertElementAtHigh_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.insertElementAt(5, 2);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_setSizeNegative_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.setSize(-1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
        }
    }

    public static void wrong_setSizeNegative_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.setSize(-1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(a.size() == 1);
        }
    }

    public static void wrong_setSizeNegative_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.setSize(-1);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_indexOfNegative_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.indexOf(1, -1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof ArrayIndexOutOfBoundsException);
        }
    }

    public static void wrong_indexOfNegative_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.indexOf(1, -1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(a.size() == 1);
        }
    }

    public static void wrong_indexOfNegative_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.indexOf(1, -1);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_lastIndexOfHigh_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.lastIndexOf(1, 1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof IndexOutOfBoundsException);
        }
    }

    public static void wrong_lastIndexOfHigh_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.lastIndexOf(1, 1);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(a.size() == 1);
        }
    }

    public static void wrong_lastIndexOfHigh_3() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.lastIndexOf(1, 1);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_firstEmpty_1() {
        Vector<Integer> a = new Vector<Integer>();
        try {
            a.firstElement();
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof java.util.NoSuchElementException);
        }
    }

    public static void wrong_firstEmpty_2() {
        Vector<Integer> a = new Vector<Integer>();
        try {
            a.firstElement();
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_lastEmpty_1() {
        Vector<Integer> a = new Vector<Integer>();
        try {
            a.lastElement();
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof java.util.NoSuchElementException);
        }
    }

    public static void wrong_lastEmpty_2() {
        Vector<Integer> a = new Vector<Integer>();
        try {
            a.lastElement();
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(a.isEmpty());
        }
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

    public static void wrong_toArrayNull_1() {
        Vector<Integer> a = new Vector<Integer>();
        Integer /*@ nullable */ [] t = null;
        try {
            a.toArray(t);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof NullPointerException);
        }
    }

    public static void wrong_toArrayNull_2() {
        Vector<Integer> a = new Vector<Integer>();
        Integer /*@ nullable */ [] t = null;
        try {
            a.toArray(t);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_containsAllNull_1() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.containsAll(c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof NullPointerException);
        }
    }

    public static void wrong_containsAllNull_2() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.containsAll(c);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_addAllNull_1() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.addAll(c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof NullPointerException);
        }
    }

    public static void wrong_addAllNull_2() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.addAll(c);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_removeAllNull_1() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.removeAll(c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof NullPointerException);
        }
    }

    public static void wrong_removeAllNull_2() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.removeAll(c);
            //@ unreachable;
        } catch (RuntimeException e) {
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

    public static void wrong_retainAllNull_1() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.retainAll(c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof NullPointerException);
        }
    }

    public static void wrong_retainAllNull_2() {
        Vector<Integer> a = new Vector<Integer>();
        /*@ nullable */ java.util.Collection<Integer> c = null;
        try {
            a.retainAll(c);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(a.isEmpty());
        }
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

    public static void wrong_subListBad_1() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.subList(0, 2);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(e instanceof IndexOutOfBoundsException);
        }
    }

    public static void wrong_subListBad_2() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(1);
        try {
            a.subList(0, 2);
            //@ unreachable;
        } catch (RuntimeException e) {
            //@ check !(a.size() == 1);
        }
    }

    public static void spliterators(Vector<String> v) {
        Spliterator<String> s = v.spliterator();
        long n = s.estimateSize();
        //@ check n >= 0;
    }

    public static void iterators(Vector<String> v) {
        //@ assume !v.isEmpty();
        Iterator<String> i = v.iterator();
        boolean b = i.hasNext();
        //@ check b;
    }

    public static void listIterators(Vector<String> v) {
        ListIterator<String> i = v.listIterator();
        ListIterator<String> j = v.listIterator(0);
        //@ check i != null && j != null;
    }

    public static void badListIterator(Vector<String> v) {
        try {
            v.listIterator(-1);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void sortNullForEach(Vector<String> v) {
        try {
            v.forEach(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
