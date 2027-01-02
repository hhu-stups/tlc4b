package de.tlc4b.analysis;

import java.io.StringWriter;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashSet;
import java.util.LinkedList;
import java.util.List;
import java.util.Locale;
import java.util.Set;

import de.be4.classicalb.core.parser.analysis.DepthFirstAdapter;
import de.be4.classicalb.core.parser.node.*;
import de.tlc4b.exceptions.NotSupportedException;

public class UnsupportedConstructsFinder extends DepthFirstAdapter {

	private static final Set<Class<? extends Node>> unsupportedClasses = new HashSet<>();

	static {
		add(ARefinesModelClause.class);
		add(AExtendsMachineClause.class);
		add(APromotesMachineClause.class);
		add(AIncludesMachineClause.class);
		add(AImportsMachineClause.class);
		add(AFreetypesMachineClause.class);
		add(AReferencesMachineClause.class);
		add(AValuesMachineClause.class);
		add(AExpressionsMachineClause.class);
		add(APredicatesMachineClause.class);

		add(AWhileSubstitution.class);
		add(AVarSubstitution.class);

		add(ARefinementMachineParseUnit.class);
		add(AImplementationMachineParseUnit.class);

		add(ARealSetExpression.class);
		add(AFloatSetExpression.class);
		add(ARealExpression.class);

		// should have been rewritten in parser
		add(AIfPredicatePredicate.class);
		add(AIfElsifPredicatePredicate.class);
	}

	private static void add(Class<? extends Node> clazz) {
		unsupportedClasses.add(clazz);
	}

	private static final List<String> SUM_TYPE = new LinkedList<>(
		Arrays.asList("model_clause", "machine_clause", "machine_parse_unit", "substitution", "expression_expression", "expression", "predicate_predicate", "predicate"));

	private String formatClassName(String input) {
		StringWriter out = new StringWriter();
		char[] chars = input.toCharArray();
		for (int i = 1; i < chars.length; i++) {
			char c = chars[i];
			if (Character.isUpperCase(c)) {
				if (i > 1) {
					out.append('_');
				}
				out.append(Character.toLowerCase(c));
			} else {
				out.append(c);
			}
		}
		return out.toString();
	}

	public void defaultIn(Node node) {
		if (unsupportedClasses.contains(node.getClass())) {
			String className = node.getClass().getSimpleName();
			String formattedName = formatClassName(className);
			for (String suffix : SUM_TYPE) {
				if (formattedName.endsWith("_" + suffix)) {
					String shortName = formattedName.substring(0, formattedName.length() - suffix.length() - 1).toUpperCase(Locale.ROOT);
					String[] split = suffix.split("_");
					String type = split[split.length - 1];
					if (type.equals("clause") || type.equals("substitution") || type.equals("expression") || type.equals("predicate")) {
						throw new NotSupportedException(shortName + " " + type + " is not supported.");
					} else if (suffix.endsWith("parse_unit")) {
						throw new NotSupportedException(shortName + " parse unit is not supported.");
					} else {
						throw new NotSupportedException(shortName + " is not supported.");
					}
				}
			}
			throw new NotSupportedException(className + " is not supported.");
		}
	}

	// quick fix: ignore all pragmas, i.e. labels, descriptions and generated FIXME: improve
	@Override
	public void caseALabelPredicate(ALabelPredicate node) {
		node.getPredicate().apply(this);
		node.replaceBy(node.getPredicate());
	}

	@Override
	public void caseADescriptionPredicate(ADescriptionPredicate node) {
		node.getPredicate().apply(this);
		node.replaceBy(node.getPredicate());
	}

	@Override
	public void caseADescriptionExpression(ADescriptionExpression node) {
		node.getExpression().apply(this);
		node.replaceBy(node.getExpression());
	}

	@Override
	public void caseADescriptionOperation(ADescriptionOperation node) {
		node.getOperation().apply(this);
		node.replaceBy(node.getOperation());
	}

	@Override
	public void caseADescriptionSet(ADescriptionSet node) {
		node.getSet().apply(this);
		node.replaceBy(node.getSet());
	}

	@Override
	public void caseADescriptionMachineClause(ADescriptionMachineClause node) {
		node.getMachineClause().apply(this);
		node.replaceBy(node.getMachineClause());
	}

	@Override
	public void caseAGeneratedParseUnit(AGeneratedParseUnit node) {
		node.getParseUnit().apply(this);
		node.replaceBy(node.getParseUnit());
	}

	// The pragma /*@symbolic*/ only influences the evaluation in ProB.

	@Override
	public void outASymbolicComprehensionSetExpression(ASymbolicComprehensionSetExpression node) {
		node.replaceBy(new AComprehensionSetExpression(new ArrayList<>(node.getIdentifiers()), node.getPredicates()));
	}

	@Override
	public void outASymbolicEventBComprehensionSetExpression(ASymbolicEventBComprehensionSetExpression node) {
		node.replaceBy(new AEventBComprehensionSetExpression(new ArrayList<>(node.getIdentifiers()), node.getExpression(), node.getPredicates()));
	}

	@Override
	public void outASymbolicLambdaExpression(ASymbolicLambdaExpression node) {
		node.replaceBy(new ALambdaExpression(new ArrayList<>(node.getIdentifiers()), node.getPredicate(), node.getExpression()));
	}

	@Override
	public void outASymbolicQuantifiedUnionExpression(ASymbolicQuantifiedUnionExpression node) {
		node.replaceBy(new AQuantifiedUnionExpression(new ArrayList<>(node.getIdentifiers()), node.getPredicates(), node.getExpression()));
	}

	@Override
	public void outASymbolicCompositionExpression(ASymbolicCompositionExpression node) {
		node.replaceBy(new ACompositionExpression(node.getLeft(), node.getRight()));
	}

	/** <code>S &lt;&lt;-&gt; T</code> is replaced by <code>{r| r : S &lt;-&gt; T &amp; dom(r) = S}</code> */
	@Override
	public void outATotalRelationExpression(ATotalRelationExpression node) {
		node.replaceBy(relations(node.getLeft(), node.getRight(), true, false));
	}

	/** <code>S &lt;-&gt;&gt; T</code> is replaced by <code>{r| r : S &lt;-&gt; T &amp; ran(r) = T}</code> */
	@Override
	public void outASurjectionRelationExpression(ASurjectionRelationExpression node) {
		node.replaceBy(relations(node.getLeft(), node.getRight(), false, true));
	}

	/** <code>S &lt;&lt;-&gt;&gt; T</code> is replaced by <code>{r| r : S &lt;-&gt; T &amp; dom(r) = S &amp; ran(r) = T}</code> */
	@Override
	public void outATotalSurjectionRelationExpression(ATotalSurjectionRelationExpression node) {
		node.replaceBy(relations(node.getLeft(), node.getRight(), true, true));
	}

	private static PExpression relations(PExpression domain, PExpression range, boolean total, boolean surjective) {
		AIdentifierExpression r = new AIdentifierExpression(Collections.singletonList(new TIdentifierLiteral("relation__")));
		PPredicate predicate = new AMemberPredicate(r.clone(), new ARelationsExpression(domain.clone(), range.clone()));
		if (total) {
			predicate = new AConjunctPredicate(predicate, new AEqualPredicate(new ADomainExpression(r.clone()), domain.clone()));
		}
		if (surjective) {
			predicate = new AConjunctPredicate(predicate, new AEqualPredicate(new ARangeExpression(r.clone()), range.clone()));
		}
		return new AComprehensionSetExpression(Collections.singletonList(r), predicate);
	}

	/**
	 * <code>CASE e OF EITHER a,b THEN S OR c THEN T ELSE U END END</code> is replaced by
	 * <code>IF e : {a,b} THEN S ELSIF e : {c} THEN T ELSE U END</code>
	 */
	@Override
	public void outACaseSubstitution(ACaseSubstitution node) {
		List<PSubstitution> elsifs = new ArrayList<>();
		for (PSubstitution e : node.getOrSubstitutions()) {
			ACaseOrSubstitution or = (ACaseOrSubstitution) e;
			elsifs.add(new AIfElsifSubstitution(isElementOf(node.getExpression(), or.getExpressions()), or.getSubstitution()));
		}
		node.replaceBy(new AIfSubstitution(isElementOf(node.getExpression(), node.getEitherExpr()),
			node.getEitherSubst(), elsifs, node.getElse()));
	}

	private static PPredicate isElementOf(PExpression e, List<PExpression> elements) {
		return new AMemberPredicate(e.clone(), new ASetExtensionExpression(new ArrayList<>(elements)));
	}
}
