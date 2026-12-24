// A refining statement spec as an unbraced branch or loop body holds just its own statement (#1288)
public class Branches {
    public static void main(String... args) {
        if (args.length > 0)
            //@ refining
            //@   ensures true;
            { System.out.println("then"); }
        System.out.println("after if");

        if (args.length > 0)
            System.out.println("then");
        else
            //@ refining
            //@   ensures true;
            { System.out.println("else"); }
        System.out.println("after else");

        for (int i = 0; i < 2; i++)
            //@ refining
            //@   ensures true;
            { System.out.println("for " + i); }
        System.out.println("after for");

        Runnable r = () -> {
            if (args.length == 0)
                //@ refining
                //@   ensures true;
                { System.out.println("lambda"); }
        };
        r.run();
    }
}
