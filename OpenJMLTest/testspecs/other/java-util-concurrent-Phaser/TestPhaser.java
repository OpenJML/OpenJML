import java.util.concurrent.*;

public class TestPhaser {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct(3);
        construct_bad();
        tree(new Phaser());
        negative(new Phaser());
        arrive();
        System.out.println("DONE");
    }

    public static void construct(int n) {
        //@ assume 0 <= n < 1000;
        Phaser p = new Phaser(n);
        //@ check p.getParent() == null && p.getRoot() == p;
        int r = p.getRegisteredParties();
        int a = p.getArrivedParties();
        int u = p.getUnarrivedParties();
        //@ check r >= 0 && a >= 0 && u >= 0;
    }

    public static void construct_bad() {
        boolean t1 = false, t2 = false;
        try { new Phaser(-1); } catch (IllegalArgumentException e) { t1 = true; }
        //@ check t1;
        try { new Phaser(65536); } catch (IllegalArgumentException e) { t2 = true; }
        //@ check t2;
    }

    public static void tree(Phaser p) {
        try {
            Phaser c = new Phaser(p);
            //@ check c.getParent() == p && c.getRoot() == p.getRoot();
            Phaser d = new Phaser(null, 2);
            //@ check d.getParent() == null && d.getRoot() == d;
        } catch (IllegalStateException e) {
        }
    }

    public static void negative(Phaser p) {
        int k = -5;
        try { k = p.awaitAdvance(-5); } catch (RuntimeException e) { }
        //@ check k == -5;
        boolean thrown = false;
        try { p.bulkRegister(-1); } catch (IllegalArgumentException e) { thrown = true; } catch (IllegalStateException e) { }
        //@ check thrown;
    }

    public static void arrive() {
        Phaser p = new Phaser(1);
        int k = 0;
        try {
            p.register();
            p.arrive();
            p.arriveAndDeregister();
            p.forceTermination();
            k = 1;
        } catch (RuntimeException e) {
            k = 1;
        }
        //@ check k == 1;
    }
}
