import java.util.concurrent.*;
import java.util.function.*;

public class TestCompletableFuture {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        completedFuture("v");
        completedFuture_get("v");
        failedFuture();
        failedFuture_cancelled();
        complete("v");
        completeExceptionally();
        cancel();
        obtrude("v");
        allOf_anyOf();
        stages(CompletableFuture.completedFuture("a"), CompletableFuture.completedFuture("b"));
        stages_null(CompletableFuture.completedFuture("a"), CompletableFuture.completedFuture("b"));
        async();
        same(new CompletableFuture<Object>());
        others(new CompletableFuture<Object>());
        System.out.println("DONE");
    }

    public static void construct() {
        CompletableFuture<Object> f = new CompletableFuture<>();
        CompletableFuture<Object> g = f.newIncompleteFuture();
        //@ check f != g;
    }

    public static void completedFuture(Object v) {
        CompletableFuture<Object> f = CompletableFuture.completedFuture(v);
        boolean d = f.isDone();
        boolean c = f.isCancelled();
        boolean x = f.isCompletedExceptionally();
        //@ check d && !c && !x;
        /*@ nullable */ Object j = f.join();
        /*@ nullable */ Object n = f.getNow(null);
        /*@ nullable */ Object r = f.resultNow();
        //@ check j == v && n == v && r == v;
        boolean s = f.state() == Future.State.SUCCESS;
        //@ check s;
    }

    public static void completedFuture_get(Object v) {
        CompletableFuture<Object> f = CompletableFuture.completedFuture(v);
        try {
            /*@ nullable */ Object g = f.get();
            /*@ nullable */ Object h = f.get(1L, TimeUnit.SECONDS);
            //@ check g == v && h == v;
        } catch (InterruptedException e) {
        } catch (ExecutionException | TimeoutException e) {
            //@ check false;
        }
    }

    public static void failedFuture() {
        CompletableFuture<Object> f = CompletableFuture.failedFuture(new RuntimeException());
        boolean d = f.isDone();
        boolean c = f.isCancelled();
        boolean x = f.isCompletedExceptionally();
        //@ check d && !c && x;
        boolean thrown = false;
        try { f.join(); } catch (CompletionException e) { thrown = true; }
        //@ check thrown;
        boolean thrown2 = false;
        try { f.getNow("a"); } catch (CompletionException e) { thrown2 = true; }
        //@ check thrown2;
        boolean s = f.state() == Future.State.FAILED;
        //@ check s;
    }

    public static void failedFuture_cancelled() {
        CompletableFuture<Object> f = CompletableFuture.failedFuture(new CancellationException());
        boolean c = f.isCancelled();
        //@ check c;
        boolean thrown = false;
        try { f.join(); } catch (CancellationException e) { thrown = true; }
        //@ check thrown;
    }

    public static void complete(Object v) {
        CompletableFuture<Object> f = new CompletableFuture<>();
        boolean b = f.complete(v);
        boolean d = f.isDone();
        //@ check d;
        if (b) {
            /*@ nullable */ Object j = f.join();
            //@ check j == v;
        }
        boolean again = f.complete(null);
        //@ check !again;
    }

    public static void completeExceptionally() {
        CompletableFuture<Object> f = new CompletableFuture<>();
        boolean b = f.completeExceptionally(new RuntimeException());
        boolean x = f.isCompletedExceptionally();
        //@ check b ==> x;
        boolean again = f.completeExceptionally(new RuntimeException());
        //@ check !again;
    }

    public static void cancel() {
        CompletableFuture<Object> f = new CompletableFuture<>();
        boolean b = f.cancel(true);
        boolean c = f.isCancelled();
        //@ check b == c;
        CompletableFuture<Object> g = CompletableFuture.completedFuture("g");
        boolean e = g.cancel(true);
        //@ check !e;
    }

    public static void obtrude(Object v) {
        CompletableFuture<Object> f = CompletableFuture.completedFuture("w");
        f.obtrudeValue(v);
        /*@ nullable */ Object j = f.join();
        //@ check j == v;
        f.obtrudeException(new RuntimeException());
        boolean x = f.isCompletedExceptionally();
        //@ check x;
    }

    public static void allOf_anyOf() {
        CompletableFuture<Object> f = CompletableFuture.completedFuture("f");
        CompletableFuture<Void> all = CompletableFuture.allOf(f, f);
        CompletableFuture<Object> any = CompletableFuture.anyOf(f);
        CompletableFuture<Void> none = CompletableFuture.allOf();
        boolean d = none.isDone();
        //@ check d;
        boolean t0 = false, t1 = false, t2 = false;
        try { CompletableFuture.allOf((CompletableFuture<?>[])null); } catch (NullPointerException e) { t0 = true; }
        //@ check t0;
        try { CompletableFuture.allOf(f, null); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { CompletableFuture.anyOf(null, f); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
    }

    public static void stages(CompletableFuture<Object> f, CompletableFuture<Object> g) {
        Object a = f.thenApply(x -> x);
        Object b = f.thenAccept(x -> {});
        Object c = f.thenRun(() -> {});
        Object d = f.thenCombine(g, (x, y) -> x);
        Object e = f.thenAcceptBoth(g, (x, y) -> {});
        Object h = f.runAfterBoth(g, () -> {});
        //@ check a != null && b != null && c != null && d != null && e != null && h != null;
        Object i = f.applyToEither(g, x -> x);
        Object j = f.acceptEither(g, x -> {});
        Object k = f.runAfterEither(g, () -> {});
        Object l = f.thenCompose(x -> g);
        Object m = f.whenComplete((x, t) -> {});
        Object n = f.handle((x, t) -> x);
        Object o = f.exceptionally(t -> "e");
        Object p = f.exceptionallyCompose(t -> g);
        //@ check i != null && j != null && k != null && l != null && m != null && n != null && o != null && p != null;
    }

    public static void stages_null(CompletableFuture<Object> f, CompletableFuture<Object> g) {
        boolean t1 = false, t2 = false, t3 = false, t4 = false, t5 = false, t6 = false;
        try { f.thenApply(null); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { f.thenAccept(null); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
        try { f.thenCombine(null, (x, y) -> x); } catch (NullPointerException e) { t3 = true; }
        //@ check t3;
        try { f.applyToEither(g, null); } catch (NullPointerException e) { t4 = true; }
        //@ check t4;
        try { f.handle(null); } catch (NullPointerException e) { t5 = true; }
        //@ check t5;
        try { f.exceptionally(null); } catch (NullPointerException e) { t6 = true; }
        //@ check t6;
    }

    public static void async() {
        Object a = CompletableFuture.supplyAsync(() -> "s");
        Object b = CompletableFuture.runAsync(() -> {});
        //@ check a != null && b != null;
        boolean t1 = false, t2 = false;
        try { CompletableFuture.supplyAsync(null); } catch (NullPointerException e) { t1 = true; }
        //@ check t1;
        try { CompletableFuture.runAsync(() -> {}, null); } catch (NullPointerException e) { t2 = true; }
        //@ check t2;
    }

    public static void same(CompletableFuture<Object> f) {
        Object a = f.orTimeout(10L, TimeUnit.SECONDS);
        Object b = f.completeOnTimeout("t", 10L, TimeUnit.SECONDS);
        Object c = f.completeAsync(() -> "s");
        //@ check a == f && b == f && c == f;
        boolean thrown = false;
        try { f.orTimeout(1L, null); } catch (NullPointerException e) { thrown = true; }
        //@ check thrown;
    }

    public static void others(CompletableFuture<Object> f) {
        int n = f.getNumberOfDependents();
        //@ check n >= 0;
        Object x = f.defaultExecutor();
        Object c = f.copy();
        Object m = f.minimalCompletionStage();
        //@ check c != m && c != f;
        Object d = CompletableFuture.delayedExecutor(1L, TimeUnit.SECONDS);
        Object e = CompletableFuture.delayedExecutor(1L, TimeUnit.SECONDS, r -> {});
        //@ check d != e;
        Object s = CompletableFuture.completedStage("v");
        Object t = CompletableFuture.failedStage(new RuntimeException());
        //@ check s != t;
    }
}
