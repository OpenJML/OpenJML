import java.net.*;

public class TestPasswordAuthentication {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        get(new char[]{ 'a', 'b' });
        wrong_get_1(new char[]{ 'a', 'b' });
        wrong_get_2(new char[]{ 'a', 'b' });
        wrong_get_3(new char[]{ 'a', 'b' });
        wrong_get_4(new char[]{ 'a', 'b' });
        nullUser();
        wrong_nullUser();
        erase();
        wrong_erase();
        nullPassword();
        wrong_nullPassword();
        System.out.println("DONE");
    }

    public static void get(char[] p) {
        //@ assume p.length > 1;
        PasswordAuthentication a = new PasswordAuthentication("me", p);
        //@ check a.getUserName() == "me";
        //@ check a.getPassword() != p;
        //@ check a.getPassword().length == p.length;
        //@ check a.getPassword()[1] == p[1];
    }

    public static void nullUser() {
        PasswordAuthentication a = new PasswordAuthentication(null, new char[0]);
        //@ check a.getUserName() == null;
    }

    public static void erase() {
        PasswordAuthentication a = new PasswordAuthentication("me", new char[]{ 'x' });
        a.getPassword()[0] = ' ';
        //@ check a.getPassword()[0] == ' ';
    }

    public static void nullPassword() {
        boolean thrown = false;
        char /*@ nullable */ [] p = null;
        try { new PasswordAuthentication("me", new char[1]); } catch (NullPointerException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_get_1(char[] p) {
        //@ assume p.length > 1;
        PasswordAuthentication a = new PasswordAuthentication("me", p);
        //@ check a.getUserName() != "me";
    }

    public static void wrong_get_2(char[] p) {
        //@ assume p.length > 1;
        PasswordAuthentication a = new PasswordAuthentication("me", p);
        //@ check a.getPassword() == p;
    }

    public static void wrong_get_3(char[] p) {
        //@ assume p.length > 1;
        PasswordAuthentication a = new PasswordAuthentication("me", p);
        //@ check a.getPassword().length != p.length;
    }

    public static void wrong_get_4(char[] p) {
        //@ assume p.length > 1;
        PasswordAuthentication a = new PasswordAuthentication("me", p);
        //@ check a.getPassword()[1] != p[1];
    }

    public static void wrong_nullUser() {
        PasswordAuthentication a = new PasswordAuthentication(null, new char[0]);
        //@ check a.getUserName() != null;
    }

    public static void wrong_erase() {
        PasswordAuthentication a = new PasswordAuthentication("me", new char[]{ 'x' });
        a.getPassword()[0] = ' ';
        //@ check !(a.getPassword()[0] == ' ');
    }

    public static void wrong_nullPassword() {
        boolean thrown = false;
        char /*@ nullable */ [] p = null;
        try { new PasswordAuthentication("me", new char[1]); } catch (NullPointerException e) { thrown = true; }
        //@ check thrown;
    }
}
