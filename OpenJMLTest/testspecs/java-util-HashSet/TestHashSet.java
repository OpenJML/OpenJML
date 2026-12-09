import java.util.HashSet;

public class TestHashSet {
	
	@org.jmlspecs.annotation.SkipEsc
	public static void main(String... args) {
		esc(10);
		wrong_esc(10);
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

	public static void wrong_esc(int i) {
	HashSet<Integer> a = new HashSet<Integer>();
	boolean b1 = a.isEmpty();
	//@ check !b1;
	int i1 = a.size();
	//@ check i1 != 0;
	b1 = a.add(1);
	//@ check !b1;
	//@ check a.size() != 1;
	//@ check a.isEmpty();
/*	a.add(2);
	//@ check a.size() != 2;
	b1 = a.contains(2);
	//@ check !b1;
/*	b1 = a.contains(3);
	//@ check b1;
	b1 = a.remove(1);
	//@ check !b1;
	//@ check a.size() != 1;
	b1 = a.remove(10);
	//@ check b1;
	//@ check a.size() != 1;
	
	HashSet<Integer> aa = (HashSet<Integer>)a.clone();
	
	
	
	
	a.clear();
	b1 = a.isEmpty();
*/	//@ check !b1;
	
	// Still to check:
	// HashSet: other constructors
	// Set: addAll, retainAll, removeAll, containsAll, equals, hashCode, toArray
	// AbstractCollection: toArray(2 version), containsAll, removeAll, retainAll, toString

	// anything inherited from Collection, Iterable,  Cloneable, Serializable, 
}
}
