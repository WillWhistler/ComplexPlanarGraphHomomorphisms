module

public import SymPlGH.Problem.Actual.ActualBinaryGraphOperations

/-!
# Exact projective graph words

A fixed nonzero scale changes only the projective representative.
Positive series powers use repeated planar gluing with one new
summed vertex per join.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.PlanarBinaryGraphValue

open PlanarHom PlanarHom.TwoTerminal
open scoped Classical Matrix

variable {I K : Type} [Fintype I] [Field K] {tables : Set (Matrix I I K)}

/-- Every table of the palette is a planar binary graph value. -/
theorem of_mem {A : Matrix I I K} (hA : A ∈ tables) :
    PlanarBinaryGraphValue tables A := by
  refine ⟨Empty,PUnit,inferInstance,inferInstance,TwoTerminal.singleEdge,
    TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget,fun _ => A,fun _ => hA,1,?_⟩
  simp only [Units.val_one,one_smul,coloredSignature_const,signature_singleEdge]

/-- A nonzero scalar multiple of a planar binary graph value is a planar binary graph value. -/
theorem scale {A : Matrix I I K} (hA : PlanarBinaryGraphValue tables A)
    (c : K) (nonzero : c ≠ 0) : PlanarBinaryGraphValue tables (c • A) := by
  obtain ⟨V,E,hV,hE,G,plane,W,placed,s,read⟩ := hA
  refine ⟨V,E,hV,hE,G,plane,W,placed,Units.mk0 c nonzero * s,?_⟩
  simp only [read,Units.val_mul,Units.val_mk0,smul_smul]

/-- Every positive power of a planar binary graph value is a planar binary graph value. -/
theorem series_power [DecidableEq I] {A : Matrix I I K} (hA : PlanarBinaryGraphValue tables A)
    (n : ℕ) (positive : 0 < n) : PlanarBinaryGraphValue tables (A ^ n) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  clear positive
  induction n with
  | zero => simpa only [pow_one] using hA
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hA

end SymPlGH.PlanarBinaryGraphValue
