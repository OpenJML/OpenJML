package org.jmlspecs.openjml.ext;

import org.jmlspecs.openjml.IJmlClauseKind;
import org.jmlspecs.openjml.JmlExtension;
import org.jmlspecs.openjml.JmlTree.JmlMethodClauseBehaviors;
import org.jmlspecs.openjml.JmlTree.JmlMethodClauseExpr;
import org.jmlspecs.openjml.Utils;

import com.sun.tools.javac.code.Type;
import com.sun.tools.javac.comp.AttrContext;
import com.sun.tools.javac.comp.Env;
import com.sun.tools.javac.comp.JmlAttr;
import com.sun.tools.javac.parser.JmlParser;
import com.sun.tools.javac.tree.JCTree;
import com.sun.tools.javac.tree.JCTree.JCExpression;
import com.sun.tools.javac.tree.JCTree.JCIdent;
import com.sun.tools.javac.tree.JCTree.JCModifiers;
import com.sun.tools.javac.tree.JCTree.JCDoWhileLoop;
import com.sun.tools.javac.tree.JCTree.JCEnhancedForLoop;
import com.sun.tools.javac.tree.JCTree.JCForLoop;
import com.sun.tools.javac.tree.JCTree.JCLabeledStatement;
import com.sun.tools.javac.tree.JCTree.JCWhileLoop;
import com.sun.tools.javac.tree.TreeInfo;
import com.sun.tools.javac.code.TypeTag;
import com.sun.tools.javac.parser.Tokens.TokenKind;
import com.sun.tools.javac.util.Name;

public class MethodExprClauseExtensions extends JmlExtension {
    
    public static final String requiresID = "requires";
    public static final String ensuresID = "ensures";
    public static final String divergesID = "diverges";
    public static final String whenID = "when";
    public static final String continuesID = "continues";
    public static final String breaksID = "breaks";
    public static final String returnsID = "returns";
    public static final String behaviorsID = "behaviors";
    
    public static final IJmlClauseKind requiresClauseKind = new MethodClauseExprType(requiresID) {
        public boolean isPreconditionClause() { return true; }
    };
    
    public static final IJmlClauseKind ensuresClauseKind = new MethodClauseExprType(ensuresID) {
        public boolean oldNoLabelAllowed() { return true; }
    };
    
    public static final IJmlClauseKind divergesClauseKind = new MethodClauseExprType(divergesID);
    
    public static final IJmlClauseKind whenClauseKind = new MethodClauseExprType(whenID);
    
    public static final IJmlClauseKind continuesClauseKind = new BlockExitClauseType(continuesID);
    
    public static final IJmlClauseKind breaksClauseKind = new BlockExitClauseType(breaksID);
    
    public static final IJmlClauseKind returnsClauseKind = new BlockExitClauseType(returnsID);
    
    /** returns, breaks and continues clauses: only in refining specifications; the expression is optional
     * (default true); breaks and continues take an optional target label: breaks L: P; */
    public static class BlockExitClauseType extends MethodClauseExprType {
        public BlockExitClauseType(String keyword) { super(keyword); }

        /** The statement a jump to 'target' exits, without its labels */
        public static JCTree exitTarget(JCTree target) {
            return target instanceof JCLabeledStatement l ? TreeInfo.referencedStatement(l) : target;
        }
        @Override
        public boolean oldNoLabelAllowed() { return true; }
        @Override
        public boolean preOrOldWithLabelAllowed() { return true; }

        @Override
        public 
        JmlMethodClauseExpr parse(JCModifiers mods, String keyword, IJmlClauseKind clauseKind, JmlParser parser) {
            if (!parser.inRefinementSpec) {
                Utils.instance(parser.context).error(parser.pos(), "jml.message", "A " + keyword + " clause may only be in a refining specification");
            }
            if (mods != null) {
                error(parser.context, mods, "jml.message", "A " + keyword + " clause may not have modifiers");
                return null;
            }
            int pp = parser.pos();
            parser.nextToken();
            JCIdent label = null;
            if (clauseKind != returnsClauseKind && parser.token().kind == TokenKind.IDENTIFIER
                    && parser.getScanner().token(1).kind == TokenKind.COLON) {
                label = parser.maker().at(parser.pos()).Ident(parser.ident());
                parser.accept(TokenKind.COLON);
            }
            JCExpression e;
            if (parser.token().kind == TokenKind.SEMI || parser.isEndJml()) {
                e = parser.maker().at(parser.pos()).Literal(TypeTag.BOOLEAN, 1);
            } else {
                e = parser.parseExpression();
            }
            JmlMethodClauseExpr cl = parser.maker().at(pp).JmlMethodClauseExpr(keyword, clauseKind, e);
            cl.label = label;
            wrapup(parser, cl, clauseKind, true, true);
            return cl;
        }
        
        @Override
        public Type typecheck(JmlAttr attr, JCTree tree, Env<AttrContext> env) {
            if (this != returnsClauseKind && attr.jmlenv.inRefinementSpec) { // elsewhere the parser reported an error
                JmlMethodClauseExpr cl = (JmlMethodClauseExpr)tree;
                cl.target = findTarget(attr, cl, env);
            }
            return super.typecheck(attr, tree, env);
        }
        
        /** Finds the statement a breaks or continues clause refers to, by Java's rules for break and continue;
         * reports an error and returns null if there is none. */
        protected JCTree findTarget(JmlAttr attr, JmlMethodClauseExpr cl, Env<AttrContext> env) {
            boolean isContinue = this == continuesClauseKind;
            Utils utils = Utils.instance(attr.context);
            Name label = cl.label == null ? null : cl.label.name;
            JCTree target = null;
            loop: for (Env<AttrContext> e = env; e != null; e = e.next) {
                JCTree t = e.tree;
                switch (t.getTag()) {
                    case CLASSDEF, METHODDEF, LAMBDA, SWITCH_EXPRESSION:
                        break loop;
                    case LABELLED:
                        if (label != null && ((JCLabeledStatement)t).label == label) {
                            // as javac sets JCBreak.target and JCContinue.target: a labeled break targets the labeled statement
                            target = isContinue ? TreeInfo.referencedStatement((JCLabeledStatement)t) : t;
                            if (isContinue && !(target instanceof JCDoWhileLoop || target instanceof JCWhileLoop
                                    || target instanceof JCForLoop || target instanceof JCEnhancedForLoop)) {
                                utils.error(cl.label, "jml.message", "not a loop label: " + label);
                                return null;
                            }
                            break loop;
                        }
                        break;
                    case DOLOOP, WHILELOOP, FORLOOP, FOREACHLOOP:
                        if (label == null) { target = t; break loop; }
                        break;
                    case SWITCH:
                        if (label == null && !isContinue) { target = t; break loop; }
                        break;
                    default:
                        break;
                }
            }
            if (target == null) {
                if (label != null) {
                    utils.error(cl.label, "jml.message", "undefined label: " + label);
                } else if (isContinue) {
                    utils.error(cl, "jml.message", "A continues clause without a label must be inside a loop");
                } else {
                    utils.error(cl, "jml.message", "A breaks clause without a label must be inside a loop or switch statement");
                }
            } else if (target == attr.jmlenv.currentBlockContract) {
                utils.error(cl.label != null ? cl.label : cl, "jml.message", "The target of a " + keyword() + " clause must be outside the refining statement");
                target = null;
            }
            return target;
        }
    };
    
    public static final String[] behaviorsCommands = { "complete", "disjoint", "local_complete", "local_disjoint", "implementable" }; // MUST BE SORTED
    static { java.util.Arrays.sort(behaviorsCommands); }

    
    public static final IJmlClauseKind behaviorsClauseKind = new IJmlClauseKind.MethodSpecClauseKind(behaviorsID) {
        public boolean oldNoLabelAllowed() { return false; }
        public boolean preOrOldWithLabelAllowed() { return false; }
        
        @Override
        public 
        JmlMethodClauseBehaviors parse(JCModifiers mods, String keyword, IJmlClauseKind clauseKind, JmlParser parser) {
            if (mods != null && mods.flags != 0) {
                error(parser.context, mods, "jml.message", "A " + keyword + " clause may not have modifiers : " + mods);
            }
            
            int pp = parser.pos();
            int pe = parser.endPos();
            
            parser.nextToken();
            var n = parser.parseOptionalName();
            JmlMethodClauseBehaviors cl = null;
            JCExpression e = parser.parseExpression();
            if (e instanceof JCIdent id) {
                var s = id.getName().toString();
                if (!java.util.Arrays.stream(behaviorsCommands).filter(x->x.equals(s)).findFirst().isPresent()) {
                    error(parser.context, e, "jml.message", "this word is not a recognized 'behaviors' option: " + s);
                } else {
                    cl = parser.maker().at(pp).JmlMethodClauseBehaviors(s);
                    cl.name = n;
                }
            } else {
                error(parser.context, e, "jml.message", "the content of a behaviors clause must be a simple identifier");
            }
            wrapup(parser, cl, clauseKind, true, true);
            return cl;           
        }

        @Override
        public Type typecheck(JmlAttr attr, JCTree expr, Env<AttrContext> env) {
            // TODO Auto-generated method stub
            return null;
        }
            

    };

    // FIXME -- allow this
//    static {
//        synonym("behaviours",behaviorsClauseKind);
//    }
    

}
