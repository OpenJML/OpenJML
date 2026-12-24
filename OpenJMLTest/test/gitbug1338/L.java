// JML statements in lambda bodies are checked by RAC (#1338), refining statements included (#1285)
public class L {
    public static void main(String... args) {
        Runnable r = () -> {
            //@ assert args.length > 5;
            System.out.println("lambda");
        };
        r.run();
        java.util.function.IntUnaryOperator op = i -> {
            //@ refining
            //@   returns \result > 0;
            { if (i != 0) return i; }
            return 1;
        };
        System.out.println(op.applyAsInt(-2));
    }
}
