import java.util.concurrent.*;

public class TestCompletionStage {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        then(CompletableFuture.completedFuture("a"), CompletableFuture.completedFuture("b"));
        nulls(CompletableFuture.completedFuture("a"), CompletableFuture.completedFuture("b"));
        toCompletableFuture(CompletableFuture.completedFuture("a"));
        System.out.println("DONE");
    }

    public static void then(CompletionStage<Object> f, CompletionStage<Object> g) {
        Object a = f.thenApply(x -> x);
        Object b = f.thenAcceptAsync(x -> {});
        Object d = f.thenCombine(g, (x, y) -> x);
        Object h = f.runAfterBothAsync(g, () -> {});
        Object i = f.applyToEither(g, x -> x);
        Object l = f.thenCompose(x -> g);
        Object m = f.whenComplete((x, t) -> {});
        Object n = f.handle((x, t) -> x);
        Object o = f.exceptionally(t -> "e");
        //@ check a != null && b != null && d != null && h != null && i != null && l != null && m != null && n != null && o != null;
    }

    public static void nulls(CompletionStage<Object> f, CompletionStage<Object> g) {
        boolean t1 = false, t2 = false, t3 = false, t4 = false;
        try { f.thenApply(null); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { f.runAfterEither(null, () -> {}); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
        try { f.thenComposeAsync(null); } catch (NullPointerException e) { t3 = true; }
        //@ check t3;
        try { f.thenRunAsync(() -> {}, null); } catch (NullPointerException e) { t4 = true; }
        //@ check t4;
    }

    public static void toCompletableFuture(CompletionStage<Object> f) {
        boolean b = false;
        try { b = f.toCompletableFuture() != null; } catch (UnsupportedOperationException e) { b = true; }
        //@ check b;
    }
}
