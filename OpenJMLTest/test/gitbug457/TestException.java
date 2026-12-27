public class TestException extends RuntimeException {
    //@ requires cause._hasMessage;
    public TestException(final Throwable cause) {
        super(cause.getMessage(), cause);
    }
}