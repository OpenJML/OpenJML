import org.jmlspecs.annotation.Nullable;
import java.util.Vector;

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
        wrong_negativeIncrement();
        ctorNull();
        wrong_ctorNull();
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
        subListBad();
        wrong_subListBad();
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
        @Nullable String[] t = new String[1];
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
        @Nullable String[] t = new String[1];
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
