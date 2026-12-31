import java.io.*;

public class TestObjectInputValidation {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        validate(new Valid());
        wrong_validate(new Valid());
        System.out.println("DONE");
    }

    static class Valid implements ObjectInputValidation {
        //@ public normal_behavior ensures true;
        //@ pure
        public Valid() { }
        public void validateObject() throws InvalidObjectException { }
    }

    public static void validate(ObjectInputValidation v) throws IOException {
        v.validateObject();
        //@ check v != null;
    }

    public static void wrong_validate(ObjectInputValidation v) throws IOException {
        v.validateObject();
        //@ check v == null;
    }
}
