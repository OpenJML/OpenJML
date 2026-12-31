// RAC of \nonnullelements of the built-in types \seq, \array, \set and \map
public class Test {
    public static void main(String... args) {
        //@ ghost \seq<String> s = \seq.<String>empty().append("a");
        //@ ghost \array<String> a = \array.<String>of("a", "b");
        //@ ghost \set<String> t = \set.<String>empty().add("a");
        //@ ghost \map<String,String> m = \map.<String,String>empty().put("k", "v");
        //@ check \nonnullelements(s);
        //@ check \nonnullelements(a);
        //@ check \nonnullelements(\array.<String>empty());
        //@ check \nonnullelements(t);
        //@ check \nonnullelements(m);
        System.out.println("No errors above; 5 below");
        //@ check \nonnullelements(s.append((String)null));
        //@ check \nonnullelements(a.put(\bigint.one, null));
        //@ check \nonnullelements(t.add(null));
        //@ check \nonnullelements(m.put(null, "v"));
        //@ check \nonnullelements(m.put("n", null));
        System.out.println("END");
    }
}
