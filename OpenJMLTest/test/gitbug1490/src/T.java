public class T {
    // Early is loaded when T is entered, Late not until this body is attributed
    public void t(Early e) {
        Object o = new Late();
    }
}
