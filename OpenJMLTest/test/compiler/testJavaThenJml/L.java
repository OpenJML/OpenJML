import java.util.function.*;

public class L {
    static <T> T apply(Supplier<T> s) { return s.get(); }

    public void m() {
        Integer i = apply(() -> { //@ assert true;
                                  return 1; });
        //@ assert i == 1 && false;
    }
}
