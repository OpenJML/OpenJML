// A bad cast in JML under RAC: with --rac-java-checks it is reported as UndefinedBadCast (in the RAC reporting mode) (#1368).
// With or without the option, the ClassCastException is then reported as any exception from evaluating JML: execution
// continues after a check statement; a set statement or ghost initializer throws an error (#1429)
public class U {
    public static void main(String... args) {
        Object o = "abc";
        try { //@ check ((Integer)o) > 0;
        } catch (ClassCastException e) { System.out.println("caught check"); }
        try { //@ ghost Integer i = (Integer)o;
        } catch (Error e) { System.out.println("caught ghost"); }
        //@ ghost Object g = new Object();
        try { //@ set g = (Integer)o;
        } catch (Error e) { System.out.println("caught set"); }
        //@ check ((Integer)o) > 0;
        System.out.println("END");
    }
}
