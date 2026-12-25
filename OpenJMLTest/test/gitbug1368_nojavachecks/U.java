// A bad cast in JML under RAC: with --rac-java-checks it is reported as UndefinedBadCast (in the RAC reporting mode),
// then the Java ClassCastException propagates; without the option only the exception is thrown (#1368)
public class U {
    public static void main(String... args) {
        Object o = "abc";
        try { //@ check ((Integer)o) > 0;
        } catch (ClassCastException e) { System.out.println("caught check"); }
        try { //@ ghost Integer i = (Integer)o;
        } catch (ClassCastException e) { System.out.println("caught ghost"); }
        //@ ghost Object g = new Object();
        try { //@ set g = (Integer)o;
        } catch (ClassCastException e) { System.out.println("caught set"); }
        //@ check ((Integer)o) > 0;
        System.out.println("END");
    }
}
