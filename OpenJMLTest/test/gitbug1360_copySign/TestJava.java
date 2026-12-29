// #1360: Java leaves open the sign of Math.copySign's result if the sign argument is NaN; ESC took it as positive.
// StrictMath.copySign takes a NaN sign argument as positive.
public class TestJava {
    //@ requires Double.isFinite(m) && Double.isNaN(s);
    static void magnitude(double m, double s) {
        double d = Math.copySign(m, s);
        //@ check d == m || d == -m;
    }

    //@ requires m < 0.0 && Double.isNaN(s);
    static void wrong_positive(double m, double s) {
        double d = Math.copySign(m, s);
        //@ check d > 0.0;
    }

    //@ requires m < 0.0 && Double.isNaN(s);
    static void wrong_negative(double m, double s) {
        double d = Math.copySign(m, s);
        //@ check d < 0.0;
    }

    //@ requires m < 0.0f && Float.isNaN(s);
    static void wrong_positiveFloat(float m, float s) {
        float d = Math.copySign(m, s);
        //@ check d > 0.0f;
    }

    //@ requires m < 0.0 && Double.isNaN(s);
    static void strict(double m, double s) {
        double d = StrictMath.copySign(m, s);
        //@ check d > 0.0;
    }

    //@ requires m < 0.0 && s > 0.0;
    static void notNaN(double m, double s) {
        double d = Math.copySign(m, s);
        //@ check d > 0.0;
    }

    static void negativeZero() {
        double d = Math.copySign(2.0, -0.0);
        //@ check d == -2.0;
    }
}
