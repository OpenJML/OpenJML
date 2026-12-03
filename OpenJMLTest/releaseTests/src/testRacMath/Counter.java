public class Counter {
    private /*@ spec_public */ int count;
    //@ requires count < Integer.MAX_VALUE;
    //@ ensures count == \old(count) + 1;
    public void increment() { count++; }
    public static void main(String[] args) {
        Counter c = new Counter();
        c.increment();
        System.out.println("COUNT " + c.count);
        c.count = Integer.MAX_VALUE;
        c.increment();
        System.out.println("END");
    }
}
