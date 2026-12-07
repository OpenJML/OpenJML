package org.jmlspecs.openjml.ext;

import static com.sun.tools.javac.parser.Tokens.TokenKind.IDENTIFIER;
import static com.sun.tools.javac.parser.Tokens.TokenKind.LPAREN;
import static com.sun.tools.javac.parser.Tokens.TokenKind.RPAREN;
import static com.sun.tools.javac.parser.Tokens.TokenKind.SEMI;

import org.jmlspecs.openjml.IJmlClauseKind;
import org.jmlspecs.openjml.JmlExtension;
import org.jmlspecs.openjml.JmlTree.JmlMethodClause;
import org.jmlspecs.openjml.JmlTree.Maker;

import com.sun.source.tree.Tree.Kind;
import com.sun.tools.javac.code.Type;
import com.sun.tools.javac.code.TypeTag;
import com.sun.tools.javac.comp.AttrContext;
import com.sun.tools.javac.comp.Env;
import com.sun.tools.javac.comp.JmlAttr;
import com.sun.tools.javac.parser.JmlParser;
import com.sun.tools.javac.tree.JCTree;
import com.sun.tools.javac.tree.JCTree.JCExpression;
import com.sun.tools.javac.tree.JCTree.JCModifiers;
import com.sun.tools.javac.util.Name;

public class SignalsClauseExtension extends JmlExtension {
    
    public static final String signalsID = "signals";
    
    public static final IJmlClauseKind signalsClauseKind = new IJmlClauseKind.MethodSpecClauseKind(signalsID) {
        @Override
        public boolean oldNoLabelAllowed() { return true; }
        @Override
        public boolean preOrOldWithLabelAllowed() { return false; }

        @Override
        public JmlMethodClause parse(JCModifiers mods, String keyword, IJmlClauseKind clauseType, JmlParser parser) {
            if (mods != null) {
                error(parser.context, mods, "jml.message", "A " + keyword + " clause may not have modifiers");
                return null;
            }
            int pp = parser.pos();
            
            parser.nextToken();

            JCExpression e;
            JCExpression t = null;
            Name ident = null;
            int rpos = pp;
            if (parser.token().kind != LPAREN) {
                // throws P; or throws; -- the exception type is java.lang.Exception, referred to as \exception
                int pos = parser.pos();
                Maker M = parser.maker().at(pos);
                t = parser.to(M.Ident(parser.names.fromString("java")));
                t = parser.to(M.Select(t, parser.names.fromString("lang")));
                t = parser.to(M.Select(t, parser.names.fromString("Exception")));
                if (parser.token().kind == SEMI || parser.isEndJml()) {
                    e = parser.toP(parser.maker().at(pos).Literal(TypeTag.BOOLEAN, 1));
                } else {
                    e = parser.parseExpression();
                }
            } else {
                parser.nextToken();
                // Get type
                t = parser.parseType();
                // Get identifier (optional)
                if (parser.token().kind == IDENTIFIER) {
                    ident = parser.ident();
                }
                rpos = parser.pos();
                if (parser.token().kind != RPAREN) {
                    parser.syntaxError(rpos, null, "jml.expected.rparen.signals");
                    parser.skipToSemi();
                    e = parser.toP(parser.maker().at(parser.pos()).Erroneous());
                } else {
                    parser.nextToken();
                    if (parser.token().kind == SEMI) {
                        e = parser.toP(parser.maker().at(parser.pos()).Literal(TypeTag.BOOLEAN, 1)); // Boolean.TRUE));
                    } else {
                        e = parser.parseExpression();
                    }
                }
            }
            JCTree.JCVariableDecl var = parser.maker().at(t.pos).VarDef(
                    parser.maker().at(t.pos).Modifiers(0), ident, t, null);
            parser.storeEnd(var, rpos);
            if (parser.token().kind != SEMI) {
                if (e.getKind() != Kind.ERRONEOUS)
                    parser.syntaxError(parser.pos(), null, "jml.missing.semi");
                parser.skipThroughSemi();
            } else {
                parser.nextToken();
            }
            return parser.toP(parser.maker().at(pp).JmlMethodClauseSignals(keyword, clauseType, var, e));

        }
        
        @Override
        public Type typecheck(JmlAttr attr, JCTree expr, Env<AttrContext> env) {
            // TODO Auto-generated method stub
            return null;
        }
    };

    static {
        synonym("exsures",signalsClauseKind);
        synonym("throws",signalsClauseKind);
    }
    

}
