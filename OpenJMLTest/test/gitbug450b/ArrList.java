// This test case is a different case of Git issue #450; has an NPE with -minQuant

import java.util.ArrayList;

public class ArrList {
    public ArrayList<Integer> theList;

    // Use default assignable, else use assignable theList, theList.*;
    //@ ensures theList != null;
    // @ ensures theList.indexOf(a) == 0;
    public ArrList(int a) {
        theList = new ArrayList<Integer>();
        theList.add(a);
        //@ assert theList.size() == 1;
        //@ assert theList.values.length == 1;
        //@ assert theList.values[0].theInteger == a;
        //@ assert theList.values[0] == a;
        // An Integer-typed isEqualTo: through Object, Integer's isEqualTo is not used (#1143)
        //@ assert theList.values[0].isEqualTo((Integer)a);
        //@ assert theList.values[0].uniqueHash() == ((Integer)a).uniqueHash();
        //@ assert (\exists int i; (0 <= i < theList.size()) ==> theList.values[i] == a);
        //@ assert (\forall int i; (0 <= i < theList.size()) ==> theList.values[i] == a);
        int k = theList.indexOf(a);
        //@ assert java.util.Collection.nullequals((Integer)a, theList.values[0]);
        //@ assert theList.contains((Integer)a);
        //@ assert java.util.Objects.isEqualTo((Integer)a, theList.values[0]);
        //@ assert k == 0;
    }
    
    public void m(Integer a) {
        theList = new ArrayList<Integer>();
        theList.add(a);
        //@ assert theList.size() == 1;
        //@ assert theList.values.length == 1;
        //@ assert theList.values[0] == a;
        //@ assert java.util.Collection.nullequals(a,theList.values[0]);
        //@ assert (\exists int i; (0 <= i < theList.size()) ==> theList.values[i] == a);
        //@ assert (\forall int i; (0 <= i < theList.size()) ==> theList.values[i] == a);
        //@ assert (\exists int i; (0 <= i < theList.size()) ==> theList.values[i].uniqueHash() == a.uniqueHash());
        //@ assert (\forall int i; (0 <= i < theList.size()) ==> theList.values[i].uniqueHash() == a.uniqueHash());
        //@ assert (\exists int i; (0 <= i < theList.size()) ==> java.util.Collection.nullequals(a, theList.values[i]));
        //@ assert (\forall int i; (0 <= i < theList.size()) ==> java.util.Collection.nullequals(a, theList.values[i]));
        int k = theList.indexOf(a);
        //@ assert k == 0;
        //@ assert java.util.Collection.nullequals(a, theList.values[0]);
        //@ assert theList.contains(a);
        //@ assert java.util.Objects.isEqualTo(a, theList.values[0]);
    }
    
}