public class JmlChoose {
    void m(int i) {
        //@ ghost int g;
        //@ choose { i < 0 -> set g = -1; or i > 0 -> { set g = 1; } else set g = 0; }
        //@ choose { -> set g = 2; }
        //@ repeat { g > 0 -> set g = g - 1; or g < -5 -> break; }
    }
}
