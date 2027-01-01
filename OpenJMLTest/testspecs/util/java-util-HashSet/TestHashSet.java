import org.jmlspecs.annotation.Nullable;
import java.util.HashSet;
import java.util.*;

public class TestHashSet {
	
	@org.jmlspecs.annotation.SkipEsc
	public static void main(String... args) {
		esc(10);
		wrong_esc_1(10);
		wrong_esc_2(10);
		wrong_esc_3(10);
		wrong_esc_4(10);
		wrong_esc_5(10);
		wrong_esc_6(10);
		nulls();
		wrong_nulls_1();
		wrong_nulls_2();
		wrong_nulls_3();
		wrong_nulls_4();
		wrong_nulls_5();
		copies();
        newHashSet(3);
        badNewHashSet(-1);
	}
	
	public static void esc(int i) {
	HashSet<Integer> a = new HashSet<Integer>();
	boolean b1 = a.isEmpty();
	//@ check b1;
	int i1 = a.size();
	//@ check i1 == 0;
	b1 = a.add(1);
	//@ check b1;
	//@ check a.size() == 1;
	//@ check !a.isEmpty();
/*	a.add(2);
	//@ check a.size() == 2;
	b1 = a.contains(2);
	//@ check b1;
/*	b1 = a.contains(3);
	//@ check !b1;
	b1 = a.remove(1);
	//@ check b1;
	//@ check a.size() == 1;
	b1 = a.remove(10);
	//@ check !b1;
	//@ check a.size() == 1;
	
	HashSet<Integer> aa = (HashSet<Integer>)a.clone();
	
	
	
	
	a.clear();
	b1 = a.isEmpty();
*/	//@ check b1;
	
	// Still to check:
	// HashSet: other constructors
	// Set: addAll, retainAll, removeAll, containsAll, equals, hashCode, toArray
	// AbstractCollection: toArray(2 version), containsAll, removeAll, retainAll, toString

	// anything inherited from Collection, Iterable,  Cloneable, Serializable, 
}

	public static void wrong_esc_1(int i) {
	HashSet<Integer> a = new HashSet<Integer>();
	boolean b1 = a.isEmpty();
	//@ check !b1;
}

	public static void wrong_esc_2(int i) {
	HashSet<Integer> a = new HashSet<Integer>();
	boolean b1 = a.isEmpty();
	int i1 = a.size();
	//@ check i1 != 0;
}

	public static void wrong_esc_3(int i) {
	HashSet<Integer> a = new HashSet<Integer>();
	boolean b1 = a.isEmpty();
	int i1 = a.size();
	b1 = a.add(1);
	//@ check !b1;
}

	public static void wrong_esc_4(int i) {
	HashSet<Integer> a = new HashSet<Integer>();
	boolean b1 = a.isEmpty();
	int i1 = a.size();
	b1 = a.add(1);
	//@ check a.size() != 1;
}

	public static void wrong_esc_5(int i) {
	HashSet<Integer> a = new HashSet<Integer>();
	boolean b1 = a.isEmpty();
	int i1 = a.size();
	b1 = a.add(1);
	//@ check a.isEmpty();
}

	public static void wrong_esc_6(int i) {
	HashSet<Integer> a = new HashSet<Integer>();
	boolean b1 = a.isEmpty();
	int i1 = a.size();
	b1 = a.add(1);
	//@ check !b1;
}

    // A collection whose type argument is @Nullable holds null (#1340)
    public static void nulls() {
        HashSet<@Nullable Integer> a = new HashSet<@Nullable Integer>();
        boolean b = a.add(null);
        //@ check b;
        //@ check a.size() == 1;
        b = a.contains(null);
        //@ check b;
        b = a.remove(null);
        //@ check b;
        //@ check a.size() == 0;
    }

    public static void wrong_nulls_1() {
        HashSet<@Nullable Integer> a = new HashSet<@Nullable Integer>();
        boolean b = a.add(null);
        //@ check !(b);
    }

    public static void wrong_nulls_2() {
        HashSet<@Nullable Integer> a = new HashSet<@Nullable Integer>();
        boolean b = a.add(null);
        //@ check !(a.size() == 1);
    }

    public static void wrong_nulls_3() {
        HashSet<@Nullable Integer> a = new HashSet<@Nullable Integer>();
        boolean b = a.add(null);
        b = a.contains(null);
        //@ check !(b);
    }

    public static void wrong_nulls_4() {
        HashSet<@Nullable Integer> a = new HashSet<@Nullable Integer>();
        boolean b = a.add(null);
        b = a.contains(null);
        b = a.remove(null);
        //@ check !(b);
    }

    public static void wrong_nulls_5() {
        HashSet<@Nullable Integer> a = new HashSet<@Nullable Integer>();
        boolean b = a.add(null);
        b = a.contains(null);
        b = a.remove(null);
        //@ check !(a.size() == 0);
    }

    /** The tests of HashSet(Collection) (Specs #27) */
    @org.jmlspecs.annotation.SkipEsc
    public static void copies() {
        java.util.ArrayList<String> dups = new java.util.ArrayList<String>();
        dups.add("x");
        dups.add("x");
        copy(dups);
        copySet(new HashSet<String>(dups));
        wrong_copy_1(dups);
        wrong_copy_2(dups);
        wrong_copy_3(dups);
    }

    public static void copy(java.util.Collection<String> c) {
        HashSet<String> a = new HashSet<String>(c);
        //@ check a.size() <= c.size();
        //@ check a.isEmpty() == c.isEmpty();
    }

    public static void copySet(java.util.Set<String> c) {
        HashSet<String> a = new HashSet<String>(c);
        //@ check a.size() == c.size();
    }

    // The elements of a collection that is not a Set may have duplicates
    public static void wrong_copy_1(java.util.Collection<String> c) {
        HashSet<String> a = new HashSet<String>(c);
        //@ check a.size() == c.size();
    }

    public static void wrong_copy_2(java.util.Collection<String> c) {
        HashSet<String> a = new HashSet<String>(c);
        //@ check !(a.size() <= c.size());
    }

    //@ requires !c.isEmpty();
    public static void wrong_copy_3(java.util.Collection<String> c) {
        HashSet<String> a = new HashSet<String>(c);
        //@ check a.isEmpty();
    }

    public static void newHashSet(int n) {
        //@ assume 0 <= n < 1000;
        HashSet<String> s = HashSet.newHashSet(n);
        boolean b = s.isEmpty();
        //@ check b;
    }

    public static void badNewHashSet(int n) {
        //@ assume n < 0;
        try {
            HashSet.newHashSet(n);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }
}
