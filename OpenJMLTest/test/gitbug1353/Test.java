import java.math.BigInteger;

// Each wrong_ method makes a false claim, which must be reported; the others verify (#1353)
public class Test {

    static void wrong_byteParse() {
        byte b = Byte.parseByte("12");
        //@ assert b == 99;
    }

    static void wrong_byteToString() {
        String s = Byte.toString((byte) 12);
        //@ assert false;
    }

    static void wrong_byteToStringZero() {
        String s = Byte.toString((byte) 0);
        //@ assert false;
    }

    static void wrong_byteOutOfRange() {
        boolean threw = false;
        try {
            Byte.parseByte("128");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert !threw;
    }

    static void wrong_shortOutOfRange() {
        boolean threw = false;
        try {
            Short.parseShort("32768");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert !threw;
    }

    static void wrong_shortMinus() {
        boolean threw = false;
        try {
            Short.parseShort("-");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert !threw;
    }

    static void wrong_bigInteger() {
        boolean threw = false;
        try {
            new BigInteger("abc");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert !threw;
    }

    static void wrong_doubleValueOf() {
        boolean threw = false;
        try {
            Double.valueOf("x");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert !threw;
    }

    static void wrong_longParse() {
        boolean threw = false;
        try {
            Long.parseLong("abc");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert !threw;
    }

    static void wrong_byteDecode() {
        boolean threw = false;
        try {
            Byte.decode("0x");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert !threw;
    }

    static void wrong_control() {
        boolean threw = false;
        try {
            Integer.parseInt("abc");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert !threw;
    }

    static void byteBad() {
        boolean threw = false;
        try {
            Byte.parseByte("abc");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert threw;
    }

    static void byteGood() {
        boolean threw = false;
        try {
            Byte.parseByte("12");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert !threw;
    }

    static void shortMinus() {
        boolean threw = false;
        try {
            Short.parseShort("-");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert threw;
    }

    static void shortPlus() {
        boolean threw = false;
        try {
            Short.parseShort("+5");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert !threw;
    }

    static void bigIntegerBad() {
        boolean threw = false;
        try {
            new BigInteger("abc");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert threw;
    }

    static void bigIntegerSign() {
        boolean threw = false;
        try {
            new BigInteger("-");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert threw;
    }

    static void bigIntegerGood() {
        boolean threw = false;
        try {
            new BigInteger("-123");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert !threw;
    }

    static void decodeOctalBad() {
        boolean threw = false;
        try {
            Short.decode("08");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert threw;
    }

    static void decodeHex() {
        boolean threw = false;
        try {
            Short.decode("0x1F");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert !threw;
    }

    static void decodeLetterO() {
        boolean threw = false;
        try {
            Short.decode("O7");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert threw;
    }

    // The solver needs to be told which character, after the first, is not a digit
    static void badLaterChar() {
        boolean threw = false;
        //@ assert Character.digit("1x".charAt(1), 10) == -1;
        try {
            Byte.valueOf("1x");
        } catch (NumberFormatException e) {
            threw = true;
        }
        //@ assert threw;
    }

    // The facts about digits hold after a heap change
    static void afterAllocation() {
        String s = "123";
        Object o = new Object();
        //@ assert Number.parseable(s, 10);
    }

    static void digits() {
        //@ assert Character.digit('\uFF21', 16) == 10; // fullwidth A
        //@ assert Character.digit('\uFF46', 16) == 15; // fullwidth f
        //@ assert Character.digit('\uFF27', 16) == -1; // fullwidth G
        //@ assert Character.digit('F', 16) == 15;
    }

    static void wrong_digit() {
        //@ assert Character.digit('\uFF21', 16) == -1;
    }
}
