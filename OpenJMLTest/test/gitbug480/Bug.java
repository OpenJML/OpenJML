import java.util.BitSet;

class xATransport {
  int Na;

  xATransport(){

  }

  /*@
  ensures  Crypto.encrypt(this.Na).isEqualTo(\result);  pure // - won't be provable in this simplified example
  @*/
  BitSet send3(int Na){
    return new BitSet();
  }


}

class Crypto {
  //@ signals_only \nothing; pure
  static BitSet encrypt(Object plainTextMessage){
    return new BitSet(); //return encrypted message
  }

}
