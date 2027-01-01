module

public import SymPlGH.Evaluation.Odd.Record.LetterMapUnit

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace of a map of the letter algebra through its copairing

Lemma 15.17 (the counit of a special
Frobenius algebra is its trace), Lemma 13.25.

The copairing `c = μ^* η` of the letter algebra `[b, b^v]` is the completion of the plain matrix
`c((x₁, y₁), (x₂, y₂)) = conj cap(y₁, x₂) · cup(x₁, y₂)`, which by standard bends is an isometry in its
first leg. So the closure of a map `A` of `[b, b^v]` through the copairing has the trace of `A`:

    tr (c^* (A ⊗ 1) c) = tr A                                        (`trace_copairClosure`),

where `tr` is the trace of the value at the unit. The general statement is `trace_closure_of_isometry`: a
state that is the completion of `1_R ⊗ N` for a plain `N : w → x` isometric in its first leg closes every
map of `w` to its trace (the argument of `trace_bendTrace` with the nested cup replaced by `N`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The flat matrix `[] → w x` of a plain matrix `N : w → x`. -/
def flatState {w x : List (Fin R.letters)} (N : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim x) L.K) :
    Matrix (WordIdx R.letterDim (w ++ x)) (WordIdx R.letterDim []) L.K :=
  fun z _ => N (appendEquiv R.letterDim w x z).1 (appendEquiv R.letterDim w x z).2

/-- **A completed state commuting with left multiplication is `1_R ⊗ M` at the unit.** -/
theorem atUnit_ocomplete_state {v : List (Fin R.letters)} (M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim []) L.K)
    (hM : R.LeftComm laws (ocomplete laws M)) :
    atUnit (R.regAlgebra laws) (ocomplete laws M) =
      Matrix.of fun p q => (if p.1 = q.1 then 1 else 0) * M p.2 q.2 := by
  apply eq_of_leftComm_unit laws
  · exact hM
  · intro z
    ext ⟨r₀, z₀⟩ ⟨r', ⟨⟩⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Fintype.sum_unique]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact mul_comm _ _
  · rw [ocomplete, completion_eq_leftExtend, atUnit_leftExtend, conjugate]
    set P := wordPassage (R.refPassage laws) v
    have hc : P.c *ᵥ (fun q : R.Reg × WordIdx R.letterDim v => R.unit q.1 * M q.2 ()) =
        fun q => M q.1 () * R.unit q.2 := by
      funext ⟨z, t⟩
      simp only [P, wordPassage_c, mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have e : ∀ z₀, ∑ u, wordC (fun a => (R.refPassage laws a).c) v (z, t) (u, z₀) *
          (R.unit u * M z₀ ()) = (if z = z₀ then R.unit t else 0) * M z₀ () := by
        intro z₀
        rw [← wordC_unit laws v z z₀ t, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => by
          change wordC R.passage _ _ _ * _ = _
          ring
      simp only [e, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    have h1 : (wordPassage (R.refPassage laws) []).c *ᵥ (fun q : R.Reg × Unit => R.unit q.1) =
        fun q => R.unit q.2 := by
      funext ⟨⟨⟩, t⟩
      simp only [wordPassage_c, wordC, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fintype.sum_unique]
    have h2 : (M ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) *ᵥ (fun q : Unit × R.Reg => R.unit q.2) =
        fun q => M q.1 () * R.unit q.2 := by
      funext ⟨z, t⟩
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Fintype.sum_unique]
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    change P.cinv *ᵥ ((M ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) *ᵥ
      ((wordPassage (R.refPassage laws) []).c *ᵥ fun q : R.Reg × Unit => R.unit q.1)) = _
    rw [h1, h2, ← hc, mulVec_mulVec, P.cinv_c, one_mulVec]
    funext ⟨r, z⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fintype.sum_unique]
    ring

/-- **The closure through a state isometric in its first leg is the trace.** -/
theorem trace_closure_of_isometry {w x : List (Fin R.letters)}
    (N : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim x) L.K)
    (hN : R.LeftComm laws (ocomplete laws (R.flatState N)))
    (hiso : ∀ y y', ∑ t, N y t * R.conj (N y' t) = if y = y' then 1 else 0) (A : R.OMap w w) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (ocomplete laws (R.flatState N)))
        (ocomp laws (otensor laws A (oid laws x)) (ocomplete laws (R.flatState N))))) =
      Matrix.trace (atUnit (R.regAlgebra laws) A) := by
  set C := atUnit (R.regAlgebra laws) (ocomplete laws (R.flatState N))
  set Z := atUnit (R.regAlgebra laws) (otensor laws A (oid laws x))
  have e1 : atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (ocomplete laws (R.flatState N)))
        (ocomp laws (otensor laws A (oid laws x)) (ocomplete laws (R.flatState N)))) =
      R.adj C * (Z * C) := by
    unfold ocomp
    rw [atUnit_compNode, atUnit_compNode, atUnit_oadj]
  have hC : ∀ q p, C q p = (if q.1 = p.1 then 1 else 0) * R.flatState N q.2 p.2 := fun q p => by
    show atUnit (R.regAlgebra laws) (ocomplete laws (R.flatState N)) q p = _
    rw [atUnit_ocomplete_state laws _ hN]
    rfl
  have key : ∀ r : R.Reg, (R.adj C * (Z * C)) (r, ()) (r, ()) =
      ∑ y, atUnit (R.regAlgebra laws) A (r, y) (r, y) := by
    intro r
    simp only [Matrix.mul_apply, RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type, hC]
    simp only [apply_ite R.conj, map_zero, ite_mul, one_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    set E := appendEquiv R.letterDim w x
    set Aa : WordIdx R.letterDim w → WordIdx R.letterDim w → L.K :=
      fun y y' => atUnit (R.regAlgebra laws) A (r, y) (r, y')
    have hZ : ∀ z z', Z (r, z) (r, z') = Aa (E z).1 (E z').1 * (if (E z).2 = (E z').2 then 1 else 0) :=
      fun z z' => atUnit_otensor_oid laws A x (r, z) (r, z')
    have hM : ∀ z, R.flatState N z () = N (E z).1 (E z).2 := fun z => rfl
    calc ∑ t, R.conj (R.flatState N t ()) * ∑ t', Z (r, t) (r, t') * R.flatState N t' ()
        = ∑ p : WordIdx R.letterDim w × WordIdx R.letterDim x, R.conj (N p.1 p.2) *
            ∑ q : WordIdx R.letterDim w × WordIdx R.letterDim x,
              (Aa p.1 q.1 * (if p.2 = q.2 then 1 else 0)) * N q.1 q.2 := by
          refine Fintype.sum_equiv E _ _ (fun t => ?_)
          rw [hM]
          first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
          exact Fintype.sum_equiv E _ _ (fun t' => by rw [hZ, hM])
      _ = ∑ y, ∑ y', R.conj (N y y') * ∑ y₂, Aa y y₂ * N y₂ y' := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
          first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [Finset.sum_eq_single y' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
          simp
      _ = ∑ y, ∑ y₂, Aa y y₂ * ∑ y', N y₂ y' * R.conj (N y y') := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun y' _ => by ring
      _ = ∑ y, Aa y y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [hiso, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [e1, Matrix.trace, Matrix.trace, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_unique]
  exact key r

variable (b : Fin R.letters)

/-- The plain matrix of the copairing of `[b, b^v]`:
`c((x₁, y₁), (x₂, y₂)) = conj cap(y₁, x₂) · cup(x₁, y₂)`. -/
def copairMat : Matrix (WordIdx R.letterDim [b, R.dual b]) (WordIdx R.letterDim [b, R.dual b]) L.K :=
  Matrix.of fun p q => R.conj (R.cap b () (p.2.1, (q.1, ()))) * R.cup b (p.1, (q.2.1, ())) ()

/-- **The copairing is the completion of its plain matrix.** -/
theorem physCopair_eq : physCopair laws b = ocomplete laws (R.flatState (copairMat b)) := by
  rw [physCopair, physMul, oadj_ocomplete, ocup, ocomp_ocomplete]
  congr 1
  ext ⟨x₁, y₁, x₂, y₂, ⟨⟩⟩ ⟨⟩
  rw [Matrix.mul_apply, sum_word2]
  simp only [flatState, copairMat, letterMulMat, adj, Matrix.of_apply, Matrix.map_apply, Matrix.transpose_apply]
  simp [appendEquiv]
  rw [Finset.sum_eq_single x₁ (fun x _ h => Finset.sum_eq_zero fun y _ => by simp [h]) (by simp),
    Finset.sum_eq_single y₂ (fun y _ h => by simp [h]) (by simp)]
  simp

variable {b}

include laws in
/-- **With standard bends the plain copairing is an isometry in its first leg.** -/
theorem copairMat_isometry (snake : R.Snake) (hb : R.StandardBends)
    (y y' : WordIdx R.letterDim [b, R.dual b]) :
    ∑ t, copairMat b y t * R.conj (copairMat b y' t) = if y = y' then 1 else 0 := by
  obtain ⟨x₁, y₁, ⟨⟩⟩ := y
  obtain ⟨x₁', y₁', ⟨⟩⟩ := y'
  rw [sum_word2]
  have hco : ∑ x, R.cup b (x, (y₁, ())) () * R.conj (R.cup b (x, (y₁', ())) ()) =
      if y₁ = y₁' then 1 else 0 := by
    have h2 := congrArg R.conj (R.cup_coisometry snake hb b y₁ y₁')
    rw [map_sum] at h2
    simp only [map_mul, R.conj_conj laws] at h2
    rw [h2]
    split_ifs <;> simp
  calc ∑ x, ∑ y, copairMat b (x₁, (y₁, ())) (x, (y, ())) * R.conj (copairMat b (x₁', (y₁', ())) (x, (y, ())))
      = ∑ x, ∑ y, (R.cup b (x, (y₁, ())) () * R.conj (R.cup b (x, (y₁', ())) ())) *
          (R.cup b (x₁, (y, ())) () * R.conj (R.cup b (x₁', (y, ())) ())) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        simp only [copairMat, Matrix.of_apply, map_mul]
        rw [hb, hb, R.conj_conj laws, R.conj_conj laws]
        ring
    _ = (∑ x, R.cup b (x, (y₁, ())) () * R.conj (R.cup b (x, (y₁', ())) ())) *
          ∑ y, R.cup b (x₁, (y, ())) () * R.conj (R.cup b (x₁', (y, ())) ()) := by
        rw [Finset.sum_mul_sum]
    _ = _ := by
        rw [hco, R.cup_isometry snake hb]
        by_cases h1 : x₁ = x₁' <;> by_cases h2 : y₁ = y₁' <;> simp [h1, h2]

variable (b)

/-- **The closure through the copairing is the trace** (standard bends):
`tr (c^* (A ⊗ 1) c) = tr A` for every opened map `A` of `[b, b^v]`. -/
theorem trace_copairClosure (snake : R.Snake) (hb : R.StandardBends) (A : R.OMap [b, R.dual b] [b, R.dual b]) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (physCopair laws b))
        (ocomp laws (otensor laws A (oid laws [b, R.dual b])) (physCopair laws b)))) =
      Matrix.trace (atUnit (R.regAlgebra laws) A) := by
  have hc : R.LeftComm laws (ocomplete laws (R.flatState (copairMat b))) := by
    rw [← physCopair_eq]
    exact (obimod_physCopair (laws := laws) (b := b)).2.1
  rw [physCopair_eq]
  exact trace_closure_of_isometry laws (copairMat b) hc (copairMat_isometry laws snake hb) A

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
