package de.tlc4b.tlc;

import java.util.ArrayList;
import java.util.Collections;
import java.util.Date;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

import de.tlc4b.TLC4BGlobals;
import de.tlc4b.exceptions.NotSupportedException;

import tla2sany.semantic.AssumeNode;
import tla2sany.semantic.ExprNode;
import tla2sany.semantic.ExprOrOpArgNode;
import tla2sany.semantic.ModuleNode;
import tla2sany.semantic.OpApplNode;
import tla2sany.semantic.OpDefNode;
import tla2sany.semantic.SymbolNode;
import tla2sany.semantic.ThmOrAssumpDefNode;

import tlc2.output.EC;
import tlc2.output.MP;
import tlc2.output.Message;
import tlc2.output.OutputCollector;
import tlc2.tool.BuiltInOPs;
import tlc2.tool.TLCState;
import tlc2.tool.TLCStateInfo;
import tlc2.tool.ToolGlobals;

public class TLCResults {

	private TLCResult tlcResult;
	private String violatedDefinition;
	private String tlcErrorMessage;
	private Date startTime;
	private Date endTime;
	private Map<String, Long> operationsCount;
	private final List<String> violatedAssertions = new ArrayList<>();

	private int lengthOfTrace;
	private String traceString;
	private String traceFile;

	private int numberOfDistinctStates;
	private int numberOfTransitions;
	private boolean dfidStatistics;
	private int dfidInitialTransitions;
	private int dfidTransitionsBeforeLastLevel;

	private final TLCOutputInfo tlcOutputInfo;

	public enum TLCResult {
		Deadlock, Goal, InvariantViolation, ParseError, NoError, AssertionError, PropertiesError, EnumerationError, TLCError, TemporalPropertyViolation, WellDefinednessError, InitialStateError, Interrupted,
		/** no error found up to the maximum depth (-dfid), but TLC did not confirm that all states were visited */
		DepthLimitReached
	}

	public boolean hasTrace() {
		return lengthOfTrace > 0;
	}

	public void addTraceFilePath(final String traceFile) {
		this.traceFile = traceFile;
	}

	public String getTraceFilePath() {
		if (this.hasTrace() && this.traceFile != null) {
			return this.traceFile;
		} else {
			return null;
		}
	}

	public Map<String, Long> getOperationCount() {
		return operationsCount;
	}

	public TLCResults(TLCOutputInfo tlcOutputInfo) {
		this.tlcOutputInfo = tlcOutputInfo;
		this.lengthOfTrace = 0;
	}

	public int getNumberOfDistinctStates() {
		return numberOfDistinctStates;
	}

	public String getTrace() {
		return traceString;
	}

	public String getViolatedDefinition() {
		return violatedDefinition;
	}

	public List<String> getViolatedAssertions() {
		return this.violatedAssertions;
	}

	public int getNumberOfTransitions() {
		return numberOfTransitions;
	}

	public double getModelCheckingTime() {
		if (endTime == null || startTime == null) {
			return -1;
		}
		return (endTime.getTime() - startTime.getTime()) / 1000.0;
	}

	public void evalResults() {

		evalAllMessages();

		if (tlcOutputInfo != null && hasTrace()) {
			evalTrace();
		}

		if (tlcOutputInfo != null && (tlcResult == TLCResult.NoError || tlcResult == TLCResult.DepthLimitReached) && tlcOutputInfo.hasInitialisation() && numberOfDistinctStates == 0) {
			// Can not setup constants
			tlcResult = TLCResult.InitialStateError;
		}

		if (TLC4BGlobals.isPrintCoverage() && !TLC4BGlobals.getCurrentLineCounts().isEmpty()) {
			evalCoverage();
		}
	}

	private void evalCoverage() {
		Map<Integer, Long> lineCount = new HashMap<>();
		TLC4BGlobals.getCurrentLineCounts().forEach((location, count) -> {
			int endline = location.endLine();
			if (lineCount.containsKey(endline)) {
				lineCount.put(endline, Math.max(lineCount.get(endline), count));
			} else {
				lineCount.put(endline, count);
			}
		});

		List<OpDefNode> defs = getActionsFromGeneratedModule(OutputCollector.getModuleNode());
		operationsCount = new LinkedHashMap<>();
		for (OpDefNode opDefNode : defs) {
			String operationName = opDefNode.getName().toString();
			Long count = lineCount.get(opDefNode.getLocation().endLine());
			if (count == null) {
				count = 0L;
			}
			operationsCount.put(operationName, count);
		}
	}

	private List<OpDefNode> getActionsFromGeneratedModule(ModuleNode moduleNode) {
		// list of actions in the module
		List<OpDefNode> actions = new ArrayList<>();

		// get all definitions from the module
		OpDefNode[] opDefs = moduleNode.getOpDefs();

		// search for the definition with the name "Next"
		ExprNode pred = null;
		for (int i = opDefs.length - 1; i > 0; i--) {
			// start the search from the end because "Next" is usually the last
			// definition in the module
			OpDefNode def = opDefs[i];
			if (def.getName().toString().equals("Next")) {
				pred = def.getBody();
				break;
			}
		}

		if (pred == null) {
			// this is the case if there aren't any actions in the module and
			// consequently there is no "Next" definition
			return actions;
		}
		OpApplNode dis = (OpApplNode) pred;
		for (int i = 0; i < dis.getArgs().length; i++) {
			actions.add(findAction(dis.getArgs()[i]));
		}
		return actions;
	}

	private OpDefNode findAction(ExprOrOpArgNode arg) {
		OpApplNode op1 = (OpApplNode) arg;
		SymbolNode opNode = op1.getOperator();
		int opcode = BuiltInOPs.getOpCode(opNode.getName());
		if (opcode == ToolGlobals.OPCODE_be) { // BoundedExists
			return findAction(op1.getArgs()[0]);
		} else if (opNode instanceof OpDefNode) {
			return (OpDefNode) opNode;
		} else {
			throw new NotSupportedException(
				"Can not find action in next state relation. Unknown node: " + opNode.getClass());
		}
	}

	private void evalTrace() {
		List<TLCStateInfo> trace = OutputCollector.getTrace();
		TLCState initialState = OutputCollector.getInitialState();
		if (trace.isEmpty() && initialState != null) {
			trace = Collections.singletonList(new TLCStateInfo(initialState));
		}

		if (!trace.isEmpty()) {
			TracePrinter printer = new TracePrinter(trace, tlcOutputInfo);
			traceString = printer.getTrace().toString();
		}
	}

	private void evalAllMessages() {

		boolean hasError = false;
		List<Message> messages = new ArrayList<>(TLC4BGlobals.getCurrentMessages());
		for (Message m : messages) {
			switch (m.getMessageClass()) {
				case MP.ERROR:
					hasError = true;
					evalErrorMessage(m);
					if (tlcResult == null) {
						tlcErrorMessage = MP.getError(m.getMessageCode(), m.getParameters());
					}
					break;
				case MP.TLCBUG:
					hasError = true;
					break;
				case MP.STATE:
					lengthOfTrace++;
					break;
				case MP.WARNING:
					break;
				case MP.NONE:
					evalStatusMessage(m);
					break;
				default:
					break;
			}
		}

		if (this.tlcErrorMessage != null) {
			this.tlcResult = TLCResult.TLCError;
		} else if (this.tlcResult == null && dfidStatistics && !hasError) {
			// TLC reports neither success nor an error if the iterative deepening stops at the maximum depth
			this.tlcResult = TLCResult.DepthLimitReached;
		}
	}

	private void evalStatusMessage(Message m) {

		switch (m.getMessageCode()) {

			case EC.TLC_STARTING:
				startTime = m.getDate();
				break;
			case EC.TLC_FINISHED:
				endTime = m.getDate();
				break;

			case EC.TLC_PROGRESS_START_STATS_DFID: // parameters: level, generated states, distinct states
				dfidTransitionsBeforeLastLevel = Integer.parseInt(m.getParameters()[1]);
				if (m.getParameters()[0].equals("2")) {
					// level 2 is the first one, only the initial states have been generated before
					dfidInitialTransitions = dfidTransitionsBeforeLastLevel;
				}
				break;

			case EC.TLC_STATS_DFID:
				dfidStatistics = true;
				// TLC accumulates the generated states of all levels, although each level explores the state space
				// from the beginning. Only count the last level (and the initial states), which visits each state
				// once. Thus, the number is the same as for breadth-first search if all states were visited.
				numberOfTransitions = Integer.parseInt(m.getParameters()[0])
					- dfidTransitionsBeforeLastLevel + dfidInitialTransitions;
				numberOfDistinctStates = Integer.parseInt(m.getParameters()[1]);
				break;

			case EC.TLC_STATS:
				numberOfTransitions = Integer.parseInt(m.getParameters()[0]);
				numberOfDistinctStates = Integer.parseInt(m.getParameters()[1]);
				break;

			case EC.TLC_SUCCESS:
				tlcResult = TLCResult.NoError;
				break;

			default:
				break;
		}

	}

	private void evalErrorMessage(Message m) {
		switch (m.getMessageCode()) {
			case EC.TLC_INVARIANT_VIOLATED_INITIAL:
			case EC.TLC_INVARIANT_VIOLATED_BEHAVIOR:
				if (m.getParameters()[0].startsWith("Assertion")) {
					tlcResult = TLCResult.AssertionError;
				} else if (m.getParameters()[0].equals("NotGoal")) {
					tlcResult = TLCResult.Goal;
				} else if (m.getParameters()[0].startsWith("Invariant")) {
					tlcResult = TLCResult.InvariantViolation;
				} else { // TLC also checks (parts of) LTL formulas as invariants
					tlcResult = TLCResult.TemporalPropertyViolation;
				}
				if (m.getParameters().length > 0) {
					violatedDefinition = m.getParameters()[0];
				}
				break;

			case EC.TLC_INITIAL_STATE: {
				String arg1 = m.getParameters()[0];
				if (arg1.contains("Attempted to compute the number of elements in the overridden")) {
					// TODO
				}
				tlcResult = TLCResult.EnumerationError;
				return;
			}

			case EC.TLC_DEADLOCK_REACHED:
				tlcResult = TLCResult.Deadlock;
				break;

			case EC.TLC_ASSUMPTION_FALSE:
				// get the violated assumption expr from the OutputCollector
				List<ExprNode> violatedAssumptions = TLC4BGlobals.getCurrentViolatedAssumptions();
				if (!violatedAssumptions.isEmpty()) {
					// try to find the assume node contain the expr in order to get
					// the name of the assumption
					for (ExprNode exprNode : violatedAssumptions) {
						AssumeNode assumeNode = findAssumeNode(exprNode);
						ThmOrAssumpDefNode def = assumeNode.getDef();
						// if the assumption is a named assumption, def is
						// unequal null
						// All B assertions are represented as named assumptions
						// in the TLA module
						if (def != null) {
							String assertionName = def.getName().toString();
							if (!violatedAssertions.contains(assertionName)) {
								this.violatedAssertions.add(assertionName);
							}
							tlcResult = TLCResult.AssertionError;
						}

					}
				}
				if (tlcResult == null) {
					// otherwise, it is normal properties error
					tlcResult = TLCResult.PropertiesError;
				}
				break;

			case EC.TLC_PROPERTY_VIOLATED_INITIAL:
			case EC.TLC_TEMPORAL_PROPERTY_VIOLATED:
				tlcResult = TLCResult.TemporalPropertyViolation;
				if (m.getParameters().length > 0) {
					violatedDefinition = m.getParameters()[0];
				}
				break;

			case EC.TLC_VALUE_ASSERT_FAILED:
				tlcResult = TLCResult.WellDefinednessError;
				break;

			case EC.TLC_MODULE_VALUE_JAVA_METHOD_OVERRIDE:
				if (m.getParameters()[0].contains("tlc2.module.TLC.Assert")) {
					tlcResult = TLCResult.WellDefinednessError;
				}
				break;

			case EC.TLC_CONFIG_ID_HAS_VALUE: // LTL errors, Assertion violations
				String kind = m.getParameters()[0];
				String id = m.getParameters()[1];
				// third param should be "FALSE" (we are already in error case here)
				if (kind.contains("property") && (id.startsWith("ASSERT_LTL") || id.equals("ltl"))) {
					tlcResult = TLCResult.TemporalPropertyViolation;
				} else if (kind.contains("invariant") && id.startsWith("Assertion")) {
					tlcResult = TLCResult.AssertionError;
				} else if (kind.contains("invariant") && id.startsWith("Invariant")) {
					tlcResult = TLCResult.InvariantViolation;
					violatedDefinition = id;
				} else if (kind.contains("invariant") && id.equals("NotGoal")) {
					tlcResult = TLCResult.Goal;
				} else {
					// just as fall-back
					tlcResult = evaluatingParameter(m.getParameters());
				}
				break;

			case EC.TLC_ASSUMPTION_EVALUATION_ERROR:
			case EC.GENERAL:
				tlcResult = evaluatingParameter(m.getParameters());
				break;
		}
	}

	private AssumeNode findAssumeNode(ExprNode exprNode) {
		ModuleNode moduleNode = OutputCollector.getModuleNode();
		AssumeNode[] assumptions = moduleNode.getAssumptions();
		for (AssumeNode assumeNode : assumptions) {
			if (assumeNode.getAssume() == exprNode) {
				return assumeNode;
			}
		}
		return null;
	}

	private TLCResult evaluatingParameter(String[] params) {
		for (String s : params) {
			if (s == null) {
				break;
			} else if (s.contains("not enumerable")) {
				return TLCResult.EnumerationError;
			} else if (s.contains("The invariant of Assertion")) {
				return TLCResult.AssertionError;
			} else if (s.contains("The invariant of Invariant")) {
				return TLCResult.InvariantViolation;
			} else if (s.contains("In applying the function")
				|| s.contains("which is not in the domain of the function")
				|| s.contains("tlc2.module.TLC.Assert")
				|| (s.contains("CHOOSE x \\in S: P, but no element of S satisfied P")
					&& (s.contains("module FunctionsAsRelations") || s.contains("module BBuiltIns"))) // e.g. max({})
				|| s.contains("to the empty sequence") // e.g. first([])
				|| s.contains("which is out of domain") || s.contains("which is out of bounds") // e.g. [1,2](3)
				|| s.contains("The second argument of ^ should be a natural number")
				|| s.contains("The first argument of Assert evaluated to FALSE") // e.g. iterate(r,-1)
				// messages from BBuiltIns:
				|| s.contains("Both operands of the modulo operator must be natural numbers")
				|| s.contains("Division by zero")
				|| s.contains("Applied the inter operator to an empty set")
				|| s.replace("\n","").matches(".*The.*argument.*operator should be.*sequence.*")
				|| s.replace("\n","").matches(".*The.*argument.*operator is an invalid number.*")) {
				return TLCResult.WellDefinednessError;
			} else if (s.contains("ASSERT_LTL")) {
				return TLCResult.TemporalPropertyViolation;
			} else if (s.contains("java.lang.InterruptedException")) {
				return TLCResult.Interrupted;
			}
		}
		// unknown error
		return null;
	}

	public TLCResult getTLCResult() {
		return tlcResult;
	}

	public String getTLCErrorMessage() {
		return tlcErrorMessage;
	}

	public String getResultString() {
		if (tlcResult == TLCResult.InvariantViolation) {
			return "Invariant Violation";
		} else if (tlcResult == TLCResult.TemporalPropertyViolation) {
			return "Temporal Property Violation";
		}
		if (tlcResult == null) {
			return TLCResult.TLCError.toString();
		}
		return tlcResult.toString();
	}
}
