package kodkod.engine.satlab;

import java.util.ArrayList;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Set;

/**
 * Linear search with a totalizer bound. 
 * Not incremental between calls: Each solve() starts a fresh solver. 
 * (To avoid confusion, note that several solver calls are made within a single 
 *  solve() call here, and those are done incrementally.)
 * 
 * Target-oriented search gives the solver a set of N unit clauses, one for 
 * each of N target literals. An optimal solution maximizes the number of these
 * N clauses it satisfies. If we were using a max-SAT solver, we would call these 
 * clauses "soft", because we aren't _required_ to satisfy them. 
 * 
 * While SAT4J provides a partial max-SAT solver, which works by passing the N 
 * units as "soft" clauses. This class provides an alternative
 * that: (a) uses a native solver; and (b) gives us more control over solver behavior,
 * which is likely to improve target-oriented solving specifically. 
 * 
 * For more on totalizers, see the original paper:
 * "Efficient CNF Encoding of Boolean Cardinality Constraints"
 *     Olivier Bailleux and Yacine Boufkhad
 * or PySAT's ITotalizer. 
 * 
 * */
final class CaDiCaLTarget implements TargetSATSolver {
	private final List<int[]> hard = new ArrayList<int[]>();
	private final Set<Integer> targets = new LinkedHashSet<Integer>();
	private int vars = 0;
	private boolean[] model = null;
	private Boolean sat = null;

	public int numberOfVariables() {
		return vars;
	}

	public int numberOfClauses() {
		return hard.size() + targets.size();
	}

	public int numberOfTargets() {
		return targets.size();
	}

	public void addVariables(int numVars) {
		if (numVars < 0)
			throw new IllegalArgumentException("numVars < 0: " + numVars);
		vars += numVars;
	}

	public boolean addClause(int[] lits) {
		hard.add(lits.clone()); // defensive copy
		return true;
	}

	public boolean addTarget(int lit) {
		targets.add(lit);
		return true;
	}

	public boolean clearTargets() {
		targets.clear();
		return Boolean.TRUE.equals(sat);
	}

	public boolean solve() {
		sat = null;
		final CaDiCaL g = new CaDiCaL();
		try {
			// Empirically, we've found that guessing false first can be a big improvement
			// on the _first instance found_ for queries without a target. This seems to be 
			// somewhat related to symmetry-breaking predicates being enabled, and not to 
			// "sparseness" of instances. 
			g.setOption("phase", 0);
			g.addVariables(vars);
			for (int[] c : hard)
				g.addClause(c);

			final int n = targets.size();
			final int[] lits = new int[n], violated = new int[n];
			int i = 0;
			for (int t : targets)
				lits[i++] = t;
			
			// Build a set of literals corresponding to "target literal k is violated".
			// These will be used by the totalizer, below. Moreover, bias the solver 
			// toward satisfying the target literal.
			for (i = 0; i < n; i++) {
				violated[i] = -lits[i];
				// "When you need to guess for this variable, guess this value"
				g.phase(lits[i]);
			}
			if (!g.solve()) {
				sat = Boolean.FALSE;
				return false;
			}

			// We have a sat result, but it may not yet be optimal. 
			model = new boolean[vars + 1];
			int cost = save(g, lits);
			int[] atLeast = null;
			while (cost > 0) {
				if (atLeast == null) {
					final Totalizer tot = new Totalizer(g.numberOfVariables() + 1);
					atLeast = tot.count(violated, 0, n, cost);
					g.addVariables(tot.nextVar - 1 - g.numberOfVariables());
					for (int[] c : tot.clauses)
						g.addClause(c);
				}
				g.addClause(new int[] { -atLeast[cost - 1] });
				if (!g.solve())
					break;
				cost = save(g, lits);
			}
			sat = Boolean.TRUE;
			return true;
		} finally {
			g.free();
		}
	}

	private int save(CaDiCaL g, int[] lits) {
		for (int v = 1; v <= vars; v++)
			model[v] = g.valueOf(v);
		int cost = 0;
		for (int t : lits)
			if (model[Math.abs(t)] != (t > 0))
				cost++;
		return cost;
	}

	public boolean valueOf(int variable) {
		if (!Boolean.TRUE.equals(sat))
			throw new IllegalStateException();
		if (variable < 1 || variable >= model.length)
			throw new IllegalArgumentException(variable + " !in [1.." + (model.length - 1) + "]");
		return model[variable];
	}

	public void free() {
		hard.clear();
		targets.clear();
		model = null;
	}
	
	/** Builds and collects totalizer clauses. New variables are numbered starting at firstVar. */ 
	private static final class Totalizer {
		final List<int[]> clauses = new ArrayList<int[]>();
		int nextVar; // next unused variable number

		Totalizer(int firstVar) {
			nextVar = firstVar;
		}

		/** Upward totalizer over inputs[from, to).
		 *  A totalizer builds a counter from clauses. atLeast[j] (j<cap) will be true if at least 
		 *  j+1 inputs hold. This enables the search to add _unit clauses_ seeking a better solution. 
		 */
		int[] count(int[] inputs, int from, int to, int cap) {
			if (to - from == 1)
				return new int[] { inputs[from] };
			final int mid = (from + to) / 2;
			final int[] left = count(inputs, from, mid, cap);
			final int[] right = count(inputs, mid, to, cap);
			final int width = Math.min(left.length + right.length, cap);
			final int[] atLeast = new int[width];
			for (int j = 0; j < width; j++)
				atLeast[j] = nextVar++;
			for (int fromLeft = 0; fromLeft <= left.length; fromLeft++)
				for (int fromRight = 0; fromRight <= right.length && fromLeft + fromRight <= width; fromRight++) {
					if (fromLeft + fromRight == 0)
						continue;
					if (fromLeft == 0)
						clauses.add(new int[] { -right[fromRight - 1], atLeast[fromRight - 1] });
					else if (fromRight == 0)
						clauses.add(new int[] { -left[fromLeft - 1], atLeast[fromLeft - 1] });
					else
						clauses.add(new int[] { -left[fromLeft - 1], -right[fromRight - 1], atLeast[fromLeft + fromRight - 1] });
				}
			return atLeast;
		}
	}
}
