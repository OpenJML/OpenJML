import org.jmlspecs.annotation.Nullable;
import java.util.HashSet;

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
}
