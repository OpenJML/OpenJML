import java.security.AlgorithmParameterGeneratorSpi;
import java.security.AlgorithmParameters;
import java.security.InvalidAlgorithmParameterException;
import java.security.SecureRandom;
import java.security.spec.AlgorithmParameterSpec;

public class TestAlgorithmParameterGeneratorSpi {

    static class Impl extends AlgorithmParameterGeneratorSpi {
        private int size; //@ in N;
        //-RAC@ private represents N = size;

        //@ pure
        Impl() { }

        protected void engineInit(int size, SecureRandom random) { this.size = size; }
        protected void engineInit(AlgorithmParameterSpec genParamSpec, SecureRandom random) throws InvalidAlgorithmParameterException {
            throw new InvalidAlgorithmParameterException();
        }
        //@ pure
        //@ skipesc // the parameters come from a provider, so N is not known
        protected AlgorithmParameters engineGenerateParameters() {
            try {
                AlgorithmParameters p = AlgorithmParameters.getInstance("AES");
                p.init(new javax.crypto.spec.IvParameterSpec(new byte[16]));
                return p;
            } catch (java.security.GeneralSecurityException e) {
                throw new RuntimeException(e);
            }
        }

        void generate(SecureRandom r) {
            engineInit(1024, r);
            engineInit(2048, r);
            //-RAC@ check N == 2048;
            AlgorithmParameters a = engineGenerateParameters();
            AlgorithmParameters b = engineGenerateParameters();
            //@ check a != b;
        }

        void wrong_initSpec(AlgorithmParameterSpec s, SecureRandom r) {
            boolean threw = false;
            try {
                engineInit(s, r);
            } catch (InvalidAlgorithmParameterException e) {
                threw = true;
            }
            //@ check !threw;
        }
    }

    public static void main(String... args) {
        Impl i = new Impl();
        SecureRandom r = new SecureRandom();
        i.generate(r);
        i.wrong_initSpec(new java.security.spec.ECGenParameterSpec("secp256r1"), r);
        System.out.println("DONE");
    }
}
