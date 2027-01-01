import java.util.random.*;
import java.util.*;
import java.util.random.RandomGenerator;
import java.math.BigInteger;

public class TestRandomGeneratorFactory {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        queries(RandomGeneratorFactory.getDefault());
        create(RandomGeneratorFactory.getDefault());
        createNull(RandomGeneratorFactory.getDefault(), null);
        ofNull(null);
        all();
        System.out.println("DONE");
    }

    public static void queries(RandomGeneratorFactory<RandomGenerator> f) {
        String a = f.name();
        String b = f.group();
        int c = f.stateBits();
        int d = f.equidistribution();
        BigInteger e = f.period();
        //@ check a != null && b != null && c >= 0 && d >= 0 && e != null;
    }

    public static void create(RandomGeneratorFactory<RandomGenerator> f) {
        RandomGenerator a = f.create();
        RandomGenerator b = f.create(5L);
        RandomGenerator c = f.create(new byte[]{1});
        //@ check a != b && b != c && a != c;
    }

    public static void createNull(RandomGeneratorFactory<RandomGenerator> f, byte /*@ nullable */ [] s) {
        //@ assume s == null;
        try {
            f.create(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void ofNull(/*@ nullable */ String s) {
        //@ assume s == null;
        try {
            RandomGeneratorFactory.of(s);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void all() {
        Object s = RandomGeneratorFactory.all();
        //@ check s != null;
    }
}
