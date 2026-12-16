package kodkod.engine.satlab;

/** JNI binding for CaDiCaL (incremental) */
final class CaDiCaL extends NativeSolver {

	CaDiCaL() {
		super(make());
	}

	static {
		loadLibrary(CaDiCaL.class);
	}

	public String toString() { return "CaDiCaL"; }

	private static native long make();

	native void free(long peer);

	native void addVariables(long peer, int numVariables);

	native boolean addClause(long peer, int[] lits);

	native boolean solve(long peer);

	native boolean valueOf(long peer, int literal);

	// Sets a CaDiCaL option before clauses are added. 
	void setOption(String name, int value) {
		if (!setOption(peer(), name, value))
			throw new IllegalArgumentException("CaDiCaL option " + name + "=" + value);
	}

	private native boolean setOption(long peer, String name, int value);

	/** Tells the solver to guess `lit` first whenever it has to guess a value for that variable. 
	 *  E.g., passing -100 would say to try false first for variable 100. */
	void phase(int lit) {
		phase(peer(), lit);
	}

	private native void phase(long peer, int lit);
}
