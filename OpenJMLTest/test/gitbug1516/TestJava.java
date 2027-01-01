// Refining statements with a signals clause in methods and initializer blocks of anonymous, local and member classes (#1516)
public class TestJava {
    static void go(int i) throws Exception { if (i == 1) throw new Exception("x"); }
    static void goR(int i) { if (i == 1) throw new RuntimeException("x"); }
    interface F { void f() throws Exception; }

    static void anonymous() throws Exception {
        F a = new F() {
            public void f() throws Exception {
                //@ refining
                //@   assignable \everything;
                //@   signals (Exception e) e != null;
                { go(1); }
            }
        };
        a.f();
    }

    static void local() throws Exception {
        class L implements F {
            public void f() throws Exception {
                //@ refining
                //@   assignable \everything;
                //@   signals (Exception e) e != null;
                { go(1); }
            }
        }
        new L().f();
    }

    static class Member implements F {
        public void f() throws Exception {
            //@ refining
            //@   assignable \everything;
            //@   signals (Exception e) e != null;
            { go(1); }
        }
    }

    // The clause uses a captured parameter and is violated: one report
    static void block(final int q) {
        Object o = new Object() {
            {
                try {
                    //@ refining
                    //@   assignable \everything;
                    //@   signals (RuntimeException e) q == 2;
                    { goR(q); }
                } catch (RuntimeException x) {
                    System.out.println("block " + x.getMessage());
                }
            }
        };
        //@ assert q == 1;
    }

    public static void main(String... args) {
        try { anonymous(); } catch (Exception x) { System.out.println("anonymous " + x.getMessage()); }
        try { local(); } catch (Exception x) { System.out.println("local " + x.getMessage()); }
        try { new Member().f(); } catch (Exception x) { System.out.println("member " + x.getMessage()); }
        block(1);
        System.out.println("END");
    }
}
