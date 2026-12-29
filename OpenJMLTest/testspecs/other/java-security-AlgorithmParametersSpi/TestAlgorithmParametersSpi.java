import java.io.IOException;
import java.security.AlgorithmParametersSpi;
import java.security.spec.AlgorithmParameterSpec;
import java.security.spec.InvalidParameterSpecException;

public class TestAlgorithmParametersSpi {

    // An implementation that accepts only encoded parameters
    static class Impl extends AlgorithmParametersSpi {
        //@ pure
        Impl() { }

        protected void engineInit(AlgorithmParameterSpec paramSpec) throws InvalidParameterSpecException {
            throw new InvalidParameterSpecException();
        }
        protected void engineInit(byte[] params) throws IOException { }
        protected void engineInit(byte[] params, /*@ nullable */ String format) throws IOException {
            if (format != null) throw new IOException();
        }
        //@ pure
        protected <T extends AlgorithmParameterSpec> T engineGetParameterSpec(Class<T> paramSpec) throws InvalidParameterSpecException {
            throw new InvalidParameterSpecException();
        }
        //@ pure
        protected byte[] engineGetEncoded() throws IOException { return new byte[1]; }
        //@ pure
        protected byte[] engineGetEncoded(/*@ nullable */ String format) throws IOException { return new byte[1]; }
        //@ pure
        protected String engineToString() { return "Impl"; }

        void encoded() throws IOException {
            engineInit(new byte[3]);
            byte[] a = engineGetEncoded();
            byte[] b = engineGetEncoded(null);
            //@ check a != b;
            String s = engineToString();
            //@ check s != null;
        }

        void wrong_initFormat() {
            boolean threw = false;
            try {
                engineInit(new byte[3], "f");
            } catch (IOException e) {
                threw = true;
            }
            //@ check !threw;
        }

        void wrong_parameterSpec() {
            boolean threw = false;
            try {
                engineGetParameterSpec(AlgorithmParameterSpec.class);
            } catch (InvalidParameterSpecException e) {
                threw = true;
            }
            //@ check !threw;
        }
    }

    public static void main(String... args) throws Exception {
        Impl i = new Impl();
        i.encoded();
        i.wrong_initFormat();
        i.wrong_parameterSpec();
        System.out.println("DONE");
    }
}
