module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowTrace
public import SymPlGH.Evaluation.Odd.Record.BendTrace
public import SymPlGH.Evaluation.Odd.Record.RootTermLinear
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjointTensor
public import SymPlGH.Evaluation.Odd.Record.PassageWord
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceCornerMate
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelCaps
public import SymPlGH.Evaluation.Odd.Record.WordCapNatural

@[expose] public section

attribute [local simp] Function.swap

/-!
# The dimensions of the readers

Lemma 15.17 (the selected pieces and their dimensions).

With standard bends:

* the trace at the unit of a bimodule projection `A` on a word is the trace of the left multiplication by its bent
  Gram, the value at the unit of `((A ⊗ 1) cup)^† ((A ⊗ 1) cup)` (`trace_atUnit_eq_trace_leftMul_gram`): the bend
  trace of `A` is the square of its bend;
* the nested cap of a word is a coisometry in its first leg (`capMat_coisometry`), and the passage of the reversed
  dual word against the conjugate cap is the conjugate of the passage of the word against the cap (`c_capMat_bend`);
* the right bend trace `cap_w (1 ⊗ A) cap_w^†` of an endomorphism `A` of a word (`rbendTrace`), entrywise at the unit
  (`atUnit_rbendTrace_apply`), is the partial trace over the word of `A` passed across the word
  (`passedTrace_eq_rbendTrace`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The trace of a bimodule projection is the trace of the left multiplication by its bent Gram.** -/
theorem trace_atUnit_eq_trace_leftMul_gram (hs : R.Snake) (hb : R.StandardBends) {w : List (Fin R.letters)}
    (A : R.OMap w w) (hA : R.OBimod laws A) (hAA : ocomp laws A A = A) (hAs : oadj laws A = A) :
    Matrix.trace (atUnit (R.regAlgebra laws) A) =
      Matrix.trace (R.leftMul (R.gramValue (atUnit (R.regAlgebra laws)
        (ocomp laws (otensor laws A (oid laws (R.revDual w))) (cupWord laws w))))) := by
  set T := otensor laws A (oid laws (R.revDual w)) with hTdef
  have hI := obimod_oid laws (R.revDual w)
  have hT : R.OBimod laws T := obimod_otensor hA hI
  have hTT : ocomp laws T T = T := by
    rw [hTdef, otensor_ocomp_obimod laws _ _ _ _ hA hI, hAA, ocomp_oid_right]
  have hTs : oadj laws T = T := by
    rw [hTdef, oadj_otensor laws _ _ hA.2.2 hI.2.1, hAs, oadj_oid]
  set x := ocomp laws T (cupWord laws w) with hxdef
  have hx : R.OBimod laws x := obimod_ocomp hT (obimod_cupWord laws w)
  have hbt : bendTrace laws w A = ocomp laws (oadj laws x) x := by
    rw [hxdef, oadj_ocomp, hTs, ← ocomp_assoc, ocomp_assoc laws T T, hTT]
    rfl
  have hat : atUnit (R.regAlgebra laws) (ocomp laws (oadj laws x) x) =
      R.adj (atUnit (R.regAlgebra laws) x) * atUnit (R.regAlgebra laws) x := by
    unfold ocomp
    rw [atUnit_compNode, atUnit_oadj]
  rw [← trace_bendTrace laws hs hb w A, hbt, hat]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  exact Finset.sum_congr rfl fun i _ => R.adj_mul_eq_leftMul_gramValue laws hx.2.2 i i


/-! ### The right bend trace is the passed partial trace -/

/-- **The nested cap of a word is a coisometry in its first leg** (standard bends). -/
theorem capMat_coisometry (hs : R.Snake) (hb : R.StandardBends) (w : List (Fin R.letters))
    (y y' : WordIdx R.letterDim w) :
    ∑ y₁, R.capMat w y₁ y * R.conj (R.capMat w y₁ y') = if y = y' then 1 else 0 := by
  have e : ∑ y₁, R.capMat w y₁ y * R.conj (R.capMat w y₁ y') =
      R.conj (∑ y₁, R.cupMat w y y₁ * R.conj (R.cupMat w y' y₁)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [capMat_eq_conj hb, capMat_eq_conj hb, map_mul]
  rw [e, cupMat_isometry hs hb w y y']
  split_ifs <;> simp

/-- The passage of the reversed dual word, against the conjugate cap, is the conjugate of the passage of the word
against the cap. -/
theorem c_capMat_bend (w : List (Fin R.letters)) (x : WordIdx R.letterDim w) (g : R.Reg)
    (yb : WordIdx R.letterDim (R.revDual w)) (h : R.Reg) :
    ∑ xb, (wordPassage (R.refPassage laws) (R.revDual w)).c (yb, h) (g, xb) * R.conj (R.capMat w xb x) =
      R.conj (∑ y, R.capMat w yb y * (wordPassage (R.refPassage laws) w).c (y, g) (h, x)) := by
  rw [← capMat_cinv_bend laws w x g yb h, map_sum]
  refine Finset.sum_congr rfl fun xb _ => ?_
  rw [wordPassage_cinv_eq_adj laws (R.revDual w)]
  simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, map_mul, R.conj_conj laws]
  ring

/-- **The right bend trace** `cap_w (1 ⊗ A) cap_w^†` of an opened endomorphism of a word. -/
def rbendTrace (w : List (Fin R.letters)) (A : R.OMap w w) : R.OMap [] [] :=
  ocomp laws (capWord laws w) (ocomp laws (otensor laws (oid laws (R.revDual w)) A) (oadj laws (capWord laws w)))

omit laws in
/-- Entries of the diagonal reference extension of `C` times `M` are sums of `C` against `M`. -/
theorem diagRef_mul_apply {V U T : Type} [Fintype U] (C : Matrix V U L.K) (M : Matrix (R.Reg × U) T L.K)
    (g : R.Reg) (v : V) (q : T) :
    (R.diagRef C * M) (g, v) q = ∑ u, C v u * M (g, u) q := by
  classical
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, diagRef, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single g (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp

omit laws in
/-- Entries of `M` times the adjoint diagonal reference extension of `C` are sums of `M` against the
conjugate of `C`. -/
theorem mul_adj_diagRef_apply {V U S : Type} [Fintype U] (M : Matrix S (R.Reg × U) L.K) (C : Matrix V U L.K)
    (p : S) (g' : R.Reg) (v : V) :
    (M * R.adj (R.diagRef C)) p (g', v) = ∑ u, M p (g', u) * R.conj (C v u) := by
  classical
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, diagRef, RecordDatum.adj, Matrix.map_apply,
    Matrix.transpose_apply, Matrix.of_apply, map_mul, apply_ite R.conj, map_one, map_zero]
  rw [Finset.sum_eq_single g' (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp

/-- **The right bend trace at the unit**, entrywise: the nested cap, the map on the word beside the reversed dual
passed across it, and the adjoint cap. -/
theorem atUnit_rbendTrace_apply (w : List (Fin R.letters)) (A : R.OMap w w) (g g' : R.Reg) :
    atUnit (R.regAlgebra laws) (rbendTrace laws w A) (g, ()) (g', ()) =
      ∑ xb, ∑ x, ∑ xb', ∑ x', R.capMat w xb x *
        (∑ y₁, ∑ s, ∑ s₂, (wordPassage (R.refPassage laws) (R.revDual w)).cinv (g, xb) (y₁, s₂) *
          atUnit (R.regAlgebra laws) A (s₂, x) (s, x') *
            (wordPassage (R.refPassage laws) (R.revDual w)).c (y₁, s) (g', xb')) *
          R.conj (R.capMat w xb' x') := by
  classical
  set PY := wordPassage (R.refPassage laws) (R.revDual w) with hPY
  set Aa := atUnit (R.regAlgebra laws) A with hAa
  set E := appendEquiv R.letterDim (R.revDual w) w with hE
  have hX : ∀ z z', atUnit (R.regAlgebra laws) (otensor laws (oid laws (R.revDual w)) A) (g, z) (g', z') =
      ∑ y₁, ∑ s, ∑ s₂, PY.cinv (g, (E z).1) (y₁, s₂) * Aa (s₂, (E z).2) (s, (E z').2) *
        PY.c (y₁, s) (g', (E z').1) := by
    intro z z'
    rw [atUnit_otensor]
    simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, tensorConj,
      Matrix.of_apply, atUnit_oid_one, Matrix.one_mul, ← hPY, ← hAa, ← hE]
  have hsum : ∀ G : (WordIdx R.letterDim (R.revDual w) × WordIdx R.letterDim w) → L.K,
      ∑ z, G (E z) = ∑ xb, ∑ x, G (xb, x) := fun G => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv E _ _ (fun _ => rfl)
  have e1 : atUnit (R.regAlgebra laws) (rbendTrace laws w A) =
      R.diagRef (R.capFlat w) * (atUnit (R.regAlgebra laws) (otensor laws (oid laws (R.revDual w)) A) *
        R.adj (R.diagRef (R.capFlat w))) := by
    unfold rbendTrace ocomp
    rw [atUnit_compNode, atUnit_compNode, atUnit_oadj, atUnit_capWord laws w]
  rw [e1, diagRef_mul_apply]
  simp only [mul_adj_diagRef_apply, hX, capFlat, ← hE]
  rw [hsum (fun p => R.capMat w p.1 p.2 * ∑ z', (∑ y₁, ∑ s, ∑ s₂, PY.cinv (g, p.1) (y₁, s₂) *
    Aa (s₂, p.2) (s, (E z').2) * PY.c (y₁, s) (g', (E z').1)) * R.conj (R.capMat w (E z').1 (E z').2))]
  refine Finset.sum_congr rfl fun xb _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, hsum (fun p' => R.capMat w xb x * ((∑ y₁, ∑ s, ∑ s₂, PY.cinv (g, xb) (y₁, s₂) *
    Aa (s₂, x) (s, p'.2) * PY.c (y₁, s) (g', p'.1)) * R.conj (R.capMat w p'.1 p'.2)))]
  refine Finset.sum_congr rfl fun xb' _ => Finset.sum_congr rfl fun x' _ => ?_
  ring

/-- **The right bend trace is the partial trace of the passed map** (standard bends): closing an endomorphism of a
word on the right by the nested cap is closing it after passing the reference through the word. -/
theorem passedTrace_eq_rbendTrace (hs : R.Snake) (hb : R.StandardBends) (w : List (Fin R.letters))
    (A : R.OMap w w) (g g' : R.Reg) :
    R.passedTrace laws A g g' = atUnit (R.regAlgebra laws) (rbendTrace laws w A) (g, ()) (g', ()) := by
  classical
  rw [atUnit_rbendTrace_apply]
  set PY := wordPassage (R.refPassage laws) (R.revDual w) with hPY
  set Pw := wordPassage (R.refPassage laws) w with hPw
  set Aa := atUnit (R.regAlgebra laws) A with hAa
  -- the passed partial trace
  have hL : R.passedTrace laws A g g' = ∑ y, ∑ s₂, ∑ x, ∑ s, ∑ x',
      Pw.c (y, g) (s₂, x) * Aa (s₂, x) (s, x') * R.conj (Pw.c (y, g') (s, x')) := by
    simp only [passedTrace, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, ← hPw, ← hAa]
    rw [wordPassage_cinv_eq_adj laws w, ← hPw]
    simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]
  rw [hL]
  have h1 : ∀ xb x xb' x', R.capMat w xb x *
      (∑ y₁, ∑ s, ∑ s₂, PY.cinv (g, xb) (y₁, s₂) * Aa (s₂, x) (s, x') * PY.c (y₁, s) (g', xb')) *
        R.conj (R.capMat w xb' x') = ∑ y₁, ∑ s, ∑ s₂, (R.capMat w xb x * PY.cinv (g, xb) (y₁, s₂)) *
          Aa (s₂, x) (s, x') * (PY.c (y₁, s) (g', xb') * R.conj (R.capMat w xb' x')) := by
    intro xb x xb' x'
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  simp only [h1]
  have hα : ∀ x y₁ s₂, ∑ xb, R.capMat w xb x * PY.cinv (g, xb) (y₁, s₂) =
      ∑ y, R.capMat w y₁ y * Pw.c (y, g) (s₂, x) := fun x y₁ s₂ => capMat_cinv_bend laws w x g y₁ s₂
  have hβ : ∀ x' y₁ s, ∑ xb', PY.c (y₁, s) (g', xb') * R.conj (R.capMat w xb' x') =
      R.conj (∑ y, R.capMat w y₁ y * Pw.c (y, g') (s, x')) := fun x' y₁ s => c_capMat_bend laws w x' g' y₁ s
  have hco : ∀ u v : WordIdx R.letterDim w → L.K, ∑ y₁, (∑ y, R.capMat w y₁ y * u y) *
      R.conj (∑ y, R.capMat w y₁ y * v y) = ∑ y, u y * R.conj (v y) := by
    intro u v
    simp only [map_sum, map_mul, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    have hy : ∀ y', ∑ y₁, R.capMat w y₁ y * u y * (R.conj (R.capMat w y₁ y') * R.conj (v y')) =
        (if y = y' then 1 else 0) * (u y * R.conj (v y')) := fun y' => by
      rw [← capMat_coisometry hs hb w y y', Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      ring
    simp only [hy, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  trans ∑ x, ∑ x', ∑ s, ∑ s₂, ∑ y, Pw.c (y, g) (s₂, x) * Aa (s₂, x) (s, x') * R.conj (Pw.c (y, g') (s, x'))
  · simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun p => (p.2.2.1, p.2.2.2.2, p.2.2.2.1, p.2.1, p.1),
      fun q => (q.2.2.2.2, q.2.2.2.1, q.1, q.2.2.1, q.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
  trans ∑ x, ∑ x', ∑ s, ∑ s₂, ∑ y₁, ∑ xb, ∑ xb', R.capMat w xb x * PY.cinv (g, xb) (y₁, s₂) *
      Aa (s₂, x) (s, x') * (PY.c (y₁, s) (g', xb') * R.conj (R.capMat w xb' x'))
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun s₂ _ => ?_
    have hm : ∀ y₁, ∑ xb, ∑ xb', R.capMat w xb x * PY.cinv (g, xb) (y₁, s₂) * Aa (s₂, x) (s, x') *
        (PY.c (y₁, s) (g', xb') * R.conj (R.capMat w xb' x')) =
        Aa (s₂, x) (s, x') * ((∑ y, R.capMat w y₁ y * Pw.c (y, g) (s₂, x)) *
          R.conj (∑ y, R.capMat w y₁ y * Pw.c (y, g') (s, x'))) := by
      intro y₁
      rw [← hα x y₁ s₂, ← hβ x' y₁ s, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xb _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xb' _ => ?_
      ring
    rw [Finset.sum_congr rfl fun y₁ _ => hm y₁, ← Finset.mul_sum, hco, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  · simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun p => (p.2.2.2.2.2.1, p.1, p.2.2.2.2.2.2, p.2.1, p.2.2.2.2.1, p.2.2.1, p.2.2.2.1),
      fun q => (q.2.1, q.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2, q.2.2.2.2.1, q.1, q.2.2.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
