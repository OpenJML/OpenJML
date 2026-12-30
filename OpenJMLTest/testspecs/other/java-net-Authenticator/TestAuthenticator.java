import java.net.*;

public class TestAuthenticator {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        setDefault();
        wrong_setDefault_1();
        wrong_setDefault_2();
        request();
        System.out.println("DONE");
    }

    static class Auth extends Authenticator {
        public void port() {
            int n = getRequestingPort(), m = getRequestingPort();
            //@ check n == m;
            /*@ nullable */ String h = getRequestingHost(), k = getRequestingHost();
            //@ check h == k;
        }
    }

    public static void setDefault() {
        Authenticator a = new Auth();
        Authenticator.setDefault(a);
        /*@ nullable */ Authenticator b = Authenticator.getDefault();
        //@ check b == a;
        Authenticator.setDefault(null);
        b = Authenticator.getDefault();
        //@ check b == null;
    }

    public static void request() {
        /*@ nullable */ PasswordAuthentication p = Authenticator.requestPasswordAuthentication(null, 80, "http", "a", "basic");
    }

    public static void wrong_setDefault_1() {
        Authenticator a = new Auth();
        Authenticator.setDefault(a);
        /*@ nullable */ Authenticator b = Authenticator.getDefault();
        //@ check b != a;
    }

    public static void wrong_setDefault_2() {
        Authenticator a = new Auth();
        Authenticator.setDefault(a);
        /*@ nullable */ Authenticator b = Authenticator.getDefault();
        Authenticator.setDefault(null);
        b = Authenticator.getDefault();
        //@ check b != null;
    }
}
