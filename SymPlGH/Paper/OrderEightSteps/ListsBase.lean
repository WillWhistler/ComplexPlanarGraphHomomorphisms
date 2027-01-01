module

public import SymPlGH.Paper.OrderEightSteps.Forms
public import SymPlGH.Paper.OrderEightFamily.PhasesBase

/-!
# The three lists: common vocabulary

A *table reference* names a matrix of the tables of Section 50.10 of the paper: one of the 77
matrices of infinite type, numbered `1` to `77` (`TableRef.rejected k`, the representative `rejectedOrbits[k - 1]`), or
one of the matrices `I` to `V` of the thirty-two matrices (`TableRef.family k`, `k = 1, …, 5`).
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightSteps

open SymPlGH.Paper.OrderEightFamily SymPlGH.Paper.OrderEight

/-- A matrix named in the tables: number `k` of the 77 matrices, or the matrix `k` of `I` to `V`. -/
inductive TableRef
  | rejected (k : ℕ)
  | family (k : ℕ)
  deriving DecidableEq, Inhabited

/-- The word of a table reference. -/
def TableRef.word : TableRef → List (ZMod 4)
  | .rejected k => (rejectedOrbits.getD (k - 1) (0, [])).2
  | .family k => familyWords.getD (k - 1) []

/-- The order of a table reference. -/
def TableRef.order : TableRef → ℕ
  | .rejected k => (rejectedOrbits.getD (k - 1) (0, [])).1
  | .family _ => 8

/-- The reference is one of the 77 matrices. -/
def TableRef.IsRejected : TableRef → Prop
  | .rejected k => 1 ≤ k ∧ k ≤ 77
  | .family _ => False

/-- The reference is one of the 77 matrices or one of `I` to `V`. -/
def TableRef.IsKnown : TableRef → Prop
  | .rejected k => 1 ≤ k ∧ k ≤ 77
  | .family k => 1 ≤ k ∧ k ≤ 5

instance (r : TableRef) : Decidable r.IsRejected := by cases r <;> unfold TableRef.IsRejected <;> infer_instance
instance (r : TableRef) : Decidable r.IsKnown := by cases r <;> unfold TableRef.IsKnown <;> infer_instance

theorem TableRef.mem_of_isRejected {r : TableRef} (h : r.IsRejected) :
    (r.order, r.word) ∈ rejectedOrbits := by
  cases r with
  | family k => exact h.elim
  | rejected k =>
    obtain ⟨h1, h2⟩ := h
    simp only [TableRef.order, TableRef.word]
    have hk : k - 1 < rejectedOrbits.length := by simp [rejectedOrbits]; omega
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk

theorem TableRef.mem_of_isKnown {r : TableRef} (h : r.IsKnown) :
    (r.order, r.word) ∈ rejectedOrbits ∨ (r.order = 8 ∧ r.word ∈ familyWords) := by
  cases r with
  | rejected k => exact Or.inl (TableRef.mem_of_isRejected h)
  | family k =>
    obtain ⟨h1, h2⟩ := h
    right
    refine ⟨rfl, ?_⟩
    simp only [TableRef.word]
    have hk : k - 1 < familyWords.length := by simp [familyWords]; omega
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk

/-- The exponent `lift ω + 2 lift σ` of the phase `i ^ ω (-1) ^ σ`. -/
def phaseExp (w sg : ZMod 2) : ZMod 4 := lift w + 2 * lift sg

theorem phaseOf_eq_cpow (w sg : ZMod 2) : phaseOf w sg = cpow (phaseExp w sg) := (cpow_bits w sg).symm

/-- For a matrix of the lemma with a labelled core `ofExponents Kx` whose phases are
`θ x = i ^ δ(x)`, `M` is equivalent to `D K D`. -/
theorem equivalentHere_dkd {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}
    (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) {n : ℕ} [NeZero n] {σ : Fin n ≃ C}
    (hσ : σ 0 = o) {Kx : Fin n → Fin n → ZMod 4} (hK : IsLabelledCore M o σ (ofExponents Kx))
    {δ : Fin n → ZMod 4} (hθ : ∀ x, M (σ x) o = cpow (δ x)) :
    EquivalentHere M (ofExponents (dkdExponent Kx δ)) := by
  obtain ⟨δ', hδ', hsub⟩ := exists_delta hM h00 hσ hK
  have : δ' = δ := funext fun x => cpow_injective ((hδ' x).symm.trans (hθ x))
  subst this
  rw [← hsub]
  exact equivalentHere_submatrix M σ

/-- A valid witness for `D K D` with the diagonal `δ` gives the equivalence of `M` and the word. -/
theorem equivalentHere_of_witness {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}
    (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) {n : ℕ} [NeZero n] {σ : Fin n ≃ C}
    (hσ : σ 0 = o) {Kx : Fin n → Fin n → ZMod 4} (hK : IsLabelledCore M o σ (ofExponents Kx))
    {δ : Fin n → ZMod 4} (hθ : ∀ x, M (σ x) o = cpow (δ x)) {w : Witness n}
    (hd : w.delta = List.ofFn δ) (hv : w.Valid Kx) :
    EquivalentHere M (wordMatrix n w.word) := by
  have h1 := equivalentHere_dkd hM h00 hσ hK hθ
  have h2 := Witness.equivalentHere hv
  rw [witness_delta_eq hd] at h2
  exact h1.trans h2.symm

/-- A function `σ₀` of two bits with `σ₀(0) = 0` is `a x₀ + b x₁ + g x₀ x₁`. -/
theorem sigmaZero_of (σ₀ : ZMod 2 → ZMod 2 → ZMod 2) (h0 : σ₀ 0 0 = 0) :
    σ₀ = sigmaZero (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1) := by
  funext u v
  rcases zmod2_two_cases u with rfl | rfl <;> rcases zmod2_two_cases v with rfl | rfl <;>
    simp only [sigmaZero, h0] <;>
    generalize σ₀ 1 0 = p <;> generalize σ₀ 0 1 = q <;> generalize σ₀ 1 1 = r <;>
    revert p q r <;> decide

end SymPlGH.Paper.OrderEightSteps
