// Refining statements with a signals clause in code that is not in a method: initializer blocks and field initializers (#1515)
public class TestJava {
    static void go(int i) throws Exception {
        if (i == 1) throw new Exception("x");
        System.out.println("  body");
    }
    static void goR(int i) {
        if (i == 1) throw new RuntimeException("x");
        System.out.println("  body");
    }

    public static void main(String... args) {
        System.out.println("Blocks");
        new Blocks();
        System.out.println("Bodies");
        new Bodies();
        System.out.println("Violated");
        new Violated();
        System.out.println("Leaves");
        try {
            new Leaves(1);
        } catch (RuntimeException e) {
            System.out.println("  caught " + e.getMessage());
        }
        System.out.println("Lambda");
        try {
            Lambda.r.run();
        } catch (RuntimeException e) {
            System.out.println("  caught " + e.getMessage());
        }
        System.out.println("END");
    }
}

// An exception that the clause allows is caught in the block
class Blocks {
    static {
        try {
            //@ refining
            //@   assignable \everything;
            //@   signals (Exception e) e != null;
            { TestJava.go(1); }
        } catch (Exception x) {
            System.out.println("  static " + x.getMessage());
        }
    }
    {
        try {
            //@ refining
            //@   assignable \everything;
            //@   signals (Exception e) e != null;
            { TestJava.go(1); }
        } catch (Exception x) {
            System.out.println("  instance " + x.getMessage());
        }
    }
}

// The refining statement is directly in the block, or in the body of an if or a loop
class Bodies {
    static boolean b = true;
    static {
        //@ refining
        //@   assignable \everything;
        //@   signals (RuntimeException e) true;
        { TestJava.goR(0); }
        System.out.println("  after block");
        if (b) {
            //@ refining
            //@   assignable \everything;
            //@   signals (RuntimeException e) true;
            { TestJava.goR(0); }
        }
        System.out.println("  after if");
        for (int k = 0; k < 2; k++) {
            //@ refining
            //@   assignable \everything;
            //@   signals (RuntimeException e) true;
            { TestJava.goR(0); }
        }
        System.out.println("  after loop");
    }
}

// The clause is checked: two reports
class Violated {
    static {
        try {
            //@ refining
            //@   assignable \everything;
            //@   signals (RuntimeException e) e == null;
            { TestJava.goR(1); }
        } catch (RuntimeException x) {
            System.out.println("  static " + x.getMessage());
        }
    }
    {
        try {
            //@ refining
            //@   assignable \everything;
            //@   signals (RuntimeException e) e == null;
            { TestJava.goR(1); }
        } catch (RuntimeException x) {
            System.out.println("  instance " + x.getMessage());
        }
    }
}

// The exception leaves the initializer block and the constructor
class Leaves {
    {
        //@ refining
        //@   assignable \everything;
        //@   signals (RuntimeException e) true;
        { TestJava.goR(1); }
        System.out.println("  not reached");
    }
    //@ public behavior
    //@   assignable \everything;
    //@   signals (RuntimeException e) true;
    public Leaves(int i) {}
}

// A lambda in a field initializer; one report
class Lambda {
    static Runnable r = () -> {
        //@ refining
        //@   assignable \everything;
        //@   signals (RuntimeException e) false;
        { TestJava.goR(1); }
    };
}
