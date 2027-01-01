module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalNorm
public import SymPlGH.Evaluation.Odd.Record.RootTermTwisted

/-!
# Squared norms of a record term with inserted roots started at the root

See Section 15. For a composite `W` of record terms, root
insertions and adjoints from the unit, with `z` the value of its square at the unit (central, `isCentral_gramValue`), the squared norms of `W`
started at the columns of `L_h` sum to `Tr(L_h) ζ(z)` (`sum_normSqL_rootTerm`): `W^* W = L_z`, and the scalar
assertion at the root applies once, at `W`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) {laws : R.Laws}

/-- **The squared norms of a root term started at the root** are `Tr(L_h)` times the reading of its square. -/
theorem sum_normSqL_rootTerm (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root) {w : List (Fin R.letters)}
    {W : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K} (hW : R.RootTermR laws W) :
    ∑ s, R.normSqL (W *ᵥ R.rootStart s) = R.rootMat.trace * ∑ i, R.reading i * R.gramValue W i := by
  have hXX : R.adj W * W = Matrix.of fun p q => R.leftMul (R.gramValue W) p.1 q.1 := by
    ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
    exact R.adj_mul_eq_leftMul_gramValue laws hW.rightLin i b
  have hroot := hRS W hW (isCentral_gramValue laws hW)
  have htr : (R.adj W * W * R.rootMat).trace = (∑ i, R.reading i * R.gramValue W i) * R.rootMat.trace := by
    rw [hXX, rootMat, unitMat_mul, leftMul_mul_leftMul laws, hroot, leftMul_smul, trace_unitMat,
      Matrix.trace_smul, smul_eq_mul, ← trace_unitMat]
  rw [sum_normSqL_rootStart, trace_gram_rootMat laws hself, htr, mul_comm]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
