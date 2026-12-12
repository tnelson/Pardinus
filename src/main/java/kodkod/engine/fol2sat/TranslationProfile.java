package kodkod.engine.fol2sat;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.BitSet;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;

import kodkod.ast.Formula;
import kodkod.ast.Node;
import kodkod.engine.bool.BooleanFactory;
import kodkod.engine.bool.BooleanFormula;
import kodkod.engine.bool.BooleanValue;
import kodkod.engine.bool.Operator;
import kodkod.util.nodes.AnnotatedNode;

/**
 * Profiling class to hold costs for the FOL-to-boolean translation. 
 * For temporal problems, there will be one translation per trace length. 
 * Measurement is post-Skolemization, but attribution is to pre-Skolemization formulas. 
 * 
 * Both times and clause counts are "exclusive", separating out subformula translations.
 * There is no attempt to remove noise from, e.g., garbage collection.
 */
public final class TranslationProfile {

	/** Translation costs for a single formula */
	public static final class Entry {
		public final int id;
		public final Node node;
		/** The formula in translation when this formula was first reached. Assumes no re-use of fmla references. */
		public final Entry parent;
		/** Record the translation time for this formula, and the number of CNF clauses produced. */
		public long nanos, clauses;

		Entry(int id, Node node, Entry parent) {
			this.id = id;
			this.node = node;
			this.parent = parent;
		}
	}

	private final List<Entry> entries = new ArrayList<Entry>();
	private final Map<Node, Entry> byNode = new IdentityHashMap<Node, Entry>();
	/** Map Nodes (in temporal expansion) back to the original (non-expanded) Nodes they were derived from. */
	private final Map<Node, Node> sources = new IdentityHashMap<Node, Node>();
	/** Number of clauses built for symmetry-breaking; same for those built outside of any formula */
	public long sbpClauses, otherClauses;
	/** Count the number of translations profiled in this object. */
	public int translations;

	public List<Entry> entries() { return Collections.unmodifiableList(entries); }

	public boolean isEmpty() { return translations == 0; }

	public void clear() {
		entries.clear();
		byNode.clear();
		sources.clear();
		sbpClauses = otherClauses = 0;
		translations = 0;
	}

	/** Record when a node was derived from other (e.g., by temporal expansion) */
	public void addSources(Map<? extends Node, ? extends Node> derived) {
		for (Map.Entry<? extends Node, ? extends Node> e : derived.entrySet())
			if (e.getKey() != e.getValue())
				sources.put(e.getKey(), e.getValue());
	}
	
	/** Get the source a node was derived from (may be the same) */
	private Node source(Node n) {
		final Node s = sources.get(n);
		return s == null ? n : s;
	}

	/** Get (or create) a profiling entry for a specific node */
	private Entry entry(Node node, Entry parent) {
		Entry e = byNode.get(node);
		if (e == null) {
			e = new Entry(entries.size(), node, parent);
			entries.add(e);
			byNode.put(node, e);
		}
		return e;
	}

	Recorder recorder(AnnotatedNode<? extends Node> annotated, BooleanFactory factory) {
		return new Recorder(annotated, factory);
	}

	/** For a given formula, remember its entry, start time, and time spent in its children. 
	 *  (We store the latter so we can distinguish "my time" vs. "my child's time", like a code profiler.) */
	private static final class Frame {
		final Node node;
		final Entry entry;
		final long start = System.nanoTime();
		long childNanos;

		Frame(Node node, Entry entry) {
			this.node = node;
			this.entry = entry;
		}
	}

	/**
	 * Helper class to record the translation for a single problem (or single length, if temporal).
	 * To facilitate profiling, FOL2BoolTranslator should call `enter` and `exit` appropriately:
	 * `enter` on `lookup` and `exit` on `cache`.
	 * 
	 * Because clauses don't yet exist (only gates in a circuit) this class works in terms of gate IDs.
	 */
	final class Recorder {
		private final AnnotatedNode<? extends Node> annotated;
		private final BooleanFactory factory;
		private final Map<Node, Entry> localEntries = new IdentityHashMap<Node, Entry>(); 
		private final int offset; // ID of the first gate recorded
		private int end = Integer.MAX_VALUE; // first label after the formula's translation (changed later)
		private final List<Entry> creator = new ArrayList<Entry>();
		private final ArrayDeque<Frame> stack = new ArrayDeque<Frame>(); // formulas being translated, innermost first

		Recorder(AnnotatedNode<? extends Node> annotated, BooleanFactory factory) {
			this.annotated = annotated;
			this.factory = factory;
			this.offset = factory.maxFormula() + 1;
		}

		void enter(Node node, boolean hit) {
			if (hit || !(node instanceof Formula)) return;
			Entry e = localEntries.get(node);
			if (e == null) {
				e = entry(source(annotated.sourceOf(node)), stack.isEmpty() ? null : stack.peek().entry);
				localEntries.put(node, e);
			}
			claim();
			stack.push(new Frame(node, e));
		}

		void exit(Node node) {
			final Frame f = stack.peek();
			if (f == null || f.node != node) return; // ignore expressions and true/false constants
			claim();
			stack.pop();
			final long incl = System.nanoTime() - f.start;
			f.entry.nanos += incl - f.childNanos;
			if (!stack.isEmpty()) stack.peek().childNanos += incl;
		}

		private void claim() {
			final Entry e = stack.isEmpty() ? null : stack.peek().entry;
			while (offset + creator.size() <= factory.maxFormula()) creator.add(e);
		}

		/** Called when the formula has been translated, but before symmetry-breaking.  */
		void translated() {
			claim();
			end = offset + creator.size();
		}

		/** For each gate's creator formula, add the clauses that Bool2CNFTranslator.translate will produce for it
		 *  in the given circuit. Handled like a graph search. */
		void finish(BooleanValue circuit, int maxPrimaryVar) {
			translations++;
			if (!(circuit instanceof BooleanFormula)) return;
			final BooleanFormula root = (BooleanFormula) circuit;
			final int maxLiteral = Math.abs(root.label());
			final Bool2CNFTranslator.PolarityDetector polarity = new Bool2CNFTranslator.PolarityDetector(maxPrimaryVar, maxLiteral).apply(root);
			final BitSet seen = new BitSet();
			
			final ArrayDeque<BooleanFormula> todo = new ArrayDeque<BooleanFormula>();

			// Process eventual unit clauses
			for (BooleanFormula unit : root.op() == Operator.AND ? root : Collections.singletonList(root)) {
				charge(Math.abs(unit.label()), maxPrimaryVar, 1);
				todo.push(unit);
			}

			// For all other gates
			while (!todo.isEmpty()) {
				final BooleanFormula f = todo.pop();
				final int label = f.label();
				
				if (label < 0) { todo.push(f.input(0)); continue; } // negation
				if (label <= maxPrimaryVar || seen.get(label)) continue; // primary vars and repeats; ignore
				
				seen.set(label);
				final boolean pos = polarity.positive(label), neg = polarity.negative(label);
				final Operator op = f.op();
				
				// How many CNF clauses will this gate become? E.g., for a positive occurrence: 
				//   ITE (x = if c then t else e): 3 clauses, (!c, t, !x)  (c, e, !x) (t, e, !x)
				//   AND (x = a1 and ... and an): n clauses,  (!x or ai) for each ai 
				//   OR  (x = a1 or  ... or  an): 1 clause,   (!x or a1 or ... or an)
				// We need to allow charging for both the positive and negative cases, 
				//   because a gate might appear in multiple paths.
				final long c = op == Operator.ITE ? (pos ? 3 : 0) + (neg ? 3 : 0)
					         : op == Operator.AND ? (pos ? f.size() : 0) + (neg ? 1 : 0)
				         	 : op == Operator.OR ? (neg ? f.size() : 0) + (pos ? 1 : 0) 
							 : 0;

				charge(label, maxPrimaryVar, c);
				for (BooleanFormula input : f)
					todo.push(input);
			}
		}

		// Add clauses to the creating formula, or to elsewhere (symmetry breaking or "other") 
		private void charge(int label, int maxPrimaryVar, long c) {
			final Entry e = label > maxPrimaryVar && label >= offset && label - offset < creator.size()
				? creator.get(label - offset) : null;
			if (label >= end) sbpClauses += c;
			else if (e == null) otherClauses += c;
			else e.clauses += c;
		}
	}
}
