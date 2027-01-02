package org.jmlspecs.openjml.esc;

import org.jmlspecs.openjml.Utils;
import org.jmlspecs.openjml.JmlTree.JmlRange;
import org.jmlspecs.openjml.JmlTree.JmlSpecificationCase;

import com.sun.tools.javac.tree.JCTree.*;
import com.sun.tools.javac.code.Symbol;
import com.sun.tools.javac.util.List;

public class StoreRefGroup {

    public enum Kind { NOTHING, EVERYTHING, STATIC_FIELD, INSTANCE_FIELD, ARRAY_ELEMENTS, ELEMENT_FIELDS, EXPRESSION, LOCAL };
    
    public static class Item {
        public Kind kind;
        public JCExpression expression; // for EXPRESSION
        public JCExpression receiver; // for INSTANCE_FIELD or ARRAY_ELEMENTS (null: an array not identified); the collection for ELEMENT_FIELDS
        public Symbol.VarSymbol field; // STATIC_FIELD, INSTANCE_FIELD, ELEMENT_FIELDS, LOCAL
        public JmlRange range;  // ARRAY_ELEMENTS, ELEMENT_FIELDS (null: all elements)
        
        public Item(Kind kind) { this.kind = kind; }
        public Item(JCExpression r, Symbol.VarSymbol field) { this(Kind.INSTANCE_FIELD); this.receiver = r; this.field = field; }
        public Item(Symbol.VarSymbol field) { this(field.owner instanceof Symbol.ClassSymbol ? Kind.STATIC_FIELD : Kind.LOCAL ); this.receiver = null; this.field = field; }
        // a null array a stands for arrays not identified (multi-dimensional ranges, #1320)
        public Item(JCExpression a, JmlRange range) { this(Kind.ARRAY_ELEMENTS); this.receiver = a; this.range = range; }
        public Item(JCExpression e) { this(Kind.EXPRESSION); this.expression = e; }
        /** The field 'field' of every element of the collection coll (#1254), or only of those in range, if it is not null (#1569) */
        public static Item elements(JCExpression coll, /*@ nullable */ JmlRange range, Symbol.VarSymbol field) { var i = new Item(Kind.ELEMENT_FIELDS); i.receiver = coll; i.range = range; i.field = field; return i; }
        
        public String toString() {
            return switch (this.kind) {
                case NOTHING -> "\\nothing";
                case EVERYTHING -> "\\everything";
                case LOCAL -> field.toString();
                case STATIC_FIELD -> field.owner + "." + field;
                case INSTANCE_FIELD -> receiver + "." + field;
                case ARRAY_ELEMENTS -> (receiver == null ? "?" : receiver) + "[" + range + "]";
                case ELEMENT_FIELDS -> receiver + "[" + (range == null ? "*" : range) + "]." + field;
                case EXPRESSION -> expression.toString();
            };
        }
    }
    
    public StoreRefGroup(JCExpression guard, List<Item> items) {
        this.guard = guard;
        this.items = items;
    }
    
    /** Only for NOTHING and EVERYTHING */
    public StoreRefGroup(JCExpression guard, StoreRefGroup.Kind k) {
        this.guard = guard;
        this.items = List.<StoreRefGroup.Item>of(new StoreRefGroup.Item(k));
    }
    
    public JCExpression guard;
    
    /** For the writes of a call, the callee's spec case that the group comes from; otherwise null */
    public JmlSpecificationCase scase;
    
    public List<Item> items = List.<Item>nil();
    
    public String toString() {
        return "[" + guard + " -> " + Utils.join(", ", items) + "]";
    }
}
