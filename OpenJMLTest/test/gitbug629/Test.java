class Node {
    int data;
    /*@ nullable */ Node next;
}
public class Test {
    //@ skipesc // the loop frame cannot include each node's privateState, which equals may assign (#1250)
    public Node getLast(Node head) {
        if (head == null)
            return null;

        Node node = head;
        // @ ???
        while (node.next != null) {
            node = node.next;
            if (node.equals(head)) {
                throw new RuntimeException();
            }
        }
        return node;
    }
}