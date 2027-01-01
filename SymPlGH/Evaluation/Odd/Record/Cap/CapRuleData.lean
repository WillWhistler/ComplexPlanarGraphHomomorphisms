module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapSupportFamily

/-!
# The cap rule from one closed family, for any reduced operators of a cap order

Lemmas 13.1, 15.19 and 15.23,
Section 12. A cap order on tuples in `Fin q` (`CapRuleData`) is given by the support of the
tree, the cap tests, positive reduced operators `M_j` nonzero exactly on `Σ_j`, positive matrices `G_j` of the
cap tests with `Σ_{j+1} = {Tr(M_j G_j) ≠ 0}`, the cap test constant on equal operators, and a kernel `K_j ≥ 0`
with `Tr(M_j(a) M_j(b)) = [window] K_j(a, b)` for a window relation preserved by every coordinatewise
operation. When at an arc the norms `Tr M_j`, `Tr(M_j G_j)` and the kernel lie in one closed family with
finitely many rays (`CapRuleData.InFamily`), the arc is a positive cap step for the common Mal'tsev operation
(`positiveCapStep`): Lemma 13.1 by Lemma 12.7, the Mal'tsev preservation and the sandwich
congruence. Hence the support witness of a record whose support is the last `Σ` (`isSupportWitness_of_capRule`).
This is the argument of `CapSupportFamily`, stated once for every choice of reduced operators.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation
open scoped ComplexOrder

open Classical in
/-- **A cap order with positive reduced operators** on tuples in `Fin q` of length `n`. -/
structure CapRuleData (n q N : ℕ) where
  tree : (Fin n → Fin q) → Prop
  pass : ℕ → (Fin n → Fin q) → Prop
  steps : ℕ
  M : ℕ → (Fin n → Fin q) → Matrix (Fin N) (Fin N) ℂ
  G : ℕ → Matrix (Fin N) (Fin N) ℂ
  K0 : ℕ → (Fin (n + n) → Fin q) → ℂ
  window : ℕ → (Fin n → Fin q) → (Fin n → Fin q) → Prop
  gram : ∀ j z, IsGram (M j z)
  supported : ∀ j < steps, ∀ z, capSupport tree pass j z ↔ M j z ≠ 0
  survive : ∀ j < steps, ∀ z, capSupport tree pass (j + 1) z ↔ (M j z * G j).trace ≠ 0
  passConst : ∀ j < steps, ∀ a b, capSupport tree pass j a → capSupport tree pass j b →
    M j a = M j b → (pass j a ↔ pass j b)
  kernel : ∀ j < steps, ∀ a b,
    (M j a * M j b).trace = if window j a b then K0 j (Fin.append a b) else 0
  K0_nonneg : ∀ j u, 0 ≤ K0 j u
  window_pres : ∀ j (op : Fin q → Fin q → Fin q → Fin q),
    PreservesRelation op fun u : Fin (n + n) → Fin q =>
      window j (fun i => u (Fin.castAdd _ i)) (fun i => u (Fin.natAdd _ i))

namespace CapRuleData

variable {L : ExactFieldPresentation} {n q N : ℕ} (D : CapRuleData n q N)

/-- **The norms and kernel of the `j`-th arc lie in the family**, up to nonzero scalars. -/
def InFamily (family : ClosedRecordFamily (L.toMatrixValuePresentation q)) (j : ℕ) : Prop :=
  (∃ f ∈ family.scaled.functions n, ∀ z, L.complexEmbedding (f z) = (D.M j z).trace) ∧
    (∃ g ∈ family.scaled.functions n, ∀ z, L.complexEmbedding (g z) = (D.M j z * D.G j).trace) ∧
    ∃ k ∈ family.scaled.functions (n + n), ∀ u, L.complexEmbedding (k u) = D.K0 j u

variable (family : ClosedRecordFamily (L.toMatrixValuePresentation q))
  (finite : (projectiveRay (L.toMatrixValuePresentation q).K '' family.functions (q * q)).Finite)

include finite in
/-- **(Lemma 15.21) at an arc.** -/
theorem R1 {j : ℕ} (hj : j < D.steps) (h : D.InFamily family j) :
    OneNonzeroValue fun z w => (D.M j z * D.M j w).trace := by
  classical
  obtain ⟨-, -, k, hk, hval⟩ := h
  have hnn : ∀ u, 0 ≤ L.complexEmbedding (k u) := fun u => by rw [hval]; exact D.K0_nonneg j u
  have htr : ∀ z w, (D.M j z * D.M j w).trace ≠ 0 →
      (D.M j z * D.M j w).trace = L.complexEmbedding (k (Fin.append z w)) ∧ k (Fin.append z w) ≠ 0 := by
    intro z w h
    rw [D.kernel j hj z w] at h ⊢
    split_ifs at h ⊢
    · rw [hval]
      exact ⟨rfl, (RecordDatum.embedding_ne_zero_iff _).mp (by rw [hval]; exact h)⟩
    · exact absurd rfl h
  by_cases hex : ∃ z w, (D.M j z * D.M j w).trace ≠ 0
  · obtain ⟨z₀, w₀, h₀⟩ := hex
    refine ⟨(D.M j z₀ * D.M j w₀).trace, fun z w hzw => ?_⟩
    obtain ⟨e1, n1⟩ := htr z w hzw
    obtain ⟨e2, n2⟩ := htr z₀ w₀ h₀
    simp only
    rw [e1, e2, SymPlGH.Evaluation.Ordinary.TypedRecord.eq_of_nonneg family finite
      L.complexEmbedding hk hnn n1 n2]
  · exact ⟨0, fun z w h => absurd ⟨z, w, h⟩ hex⟩

/-- **The support before an arc is preserved** by the common operation. -/
theorem preserves {j : ℕ} (hj : j < D.steps) (h : D.InFamily family j) :
    PreservesRelation (RecordDatum.capOp family finite) (capSupport D.tree D.pass j) := by
  obtain ⟨⟨f, hf, hval⟩, -, -⟩ := h
  have e1 : capSupport D.tree D.pass j = fun z => f z ≠ 0 := by
    funext z
    apply propext
    rw [D.supported j hj z]
    refine (not_congr (trace_eq_zero_iff_of_isGram (D.gram j z))).symm.trans ?_
    rw [← hval]
    exact RecordDatum.embedding_ne_zero_iff (f z)
  rw [e1]
  exact (RecordDatum.capOp_spec family finite).2 _ f hf

/-- **The survivors of an arc are preserved** by the common operation. -/
theorem survivors {j : ℕ} (hj : j < D.steps) (h : D.InFamily family j) :
    PreservesRelation (RecordDatum.capOp family finite) (capSupport D.tree D.pass (j + 1)) := by
  obtain ⟨-, ⟨g, hg, hval⟩, -⟩ := h
  have e1 : capSupport D.tree D.pass (j + 1) = fun z => g z ≠ 0 := by
    funext z
    apply propext
    rw [D.survive j hj z, ← hval]
    exact RecordDatum.embedding_ne_zero_iff (g z)
  rw [e1]
  exact (RecordDatum.capOp_spec family finite).2 _ g hg

/-- **Equality of the reduced operators is a congruence on the support** (the sandwich test). -/
theorem classes {j : ℕ} (hj : j < D.steps) (h : D.InFamily family j) :
    LabelCongruence (RecordDatum.capOp family finite) (capSupport D.tree D.pass j) (D.M j) := by
  classical
  have hR1 := D.R1 family finite hj h
  obtain ⟨-, -, k, hk, hval⟩ := h
  let test : (Fin (n + n) → Fin q) → (L.toMatrixValuePresentation q).K := fun u =>
    if D.window j (fun i => u (Fin.castAdd _ i)) (fun i => u (Fin.natAdd _ i)) then k u else 0
  have hpres : PreservesRelation (RecordDatum.capOp family finite) (fun u => test u ≠ 0) := by
    have e1 : (fun u => test u ≠ 0) = fun u =>
        D.window j (fun i => u (Fin.castAdd _ i)) (fun i => u (Fin.natAdd _ i)) ∧ k u ≠ 0 := by
      funext u
      apply propext
      simp only [test]
      split_ifs with hw
      · exact ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩
      · exact ⟨fun h => absurd rfl h, fun h => absurd h.1 hw⟩
    rw [e1]
    exact (D.window_pres j (RecordDatum.capOp family finite)).inter
      ((RecordDatum.capOp_spec family finite).2 _ k hk)
  refine (nativeSandwich_support_and_congruence (L.toMatrixValuePresentation q)
    (RecordDatum.capOp family finite) test hpres _ _ ?_).2
  intro a b
  have hl : (fun i => Fin.append a b (Fin.castAdd _ i)) = a := funext fun i => Fin.append_left a b i
  have hr' : (fun i => Fin.append a b (Fin.natAdd _ i)) = b := funext fun i => Fin.append_right a b i
  have htest : test (Fin.append a b) ≠ 0 ↔ (D.M j a * D.M j b).trace ≠ 0 := by
    simp only [test, hl, hr']
    rw [D.kernel j hj a b]
    by_cases hw : D.window j a b
    · simp only [hw, ↓reduceIte]
      rw [← hval]; exact (RecordDatum.embedding_ne_zero_iff _).symm
    · simp only [hw, ↓reduceIte]
      exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  rw [htest, D.supported j hj a, D.supported j hj b]
  by_cases ha : D.M j a = 0
  · simp [ha]
  by_cases hb : D.M j b = 0
  · simp [hb]
  rw [positiveTest_iff (D.M j) (D.gram j) hR1 ha hb]
  exact ⟨fun h => ⟨ha, hb, h⟩, fun h => h.2.2⟩

end CapRuleData

end SymPlGH.Evaluation.Odd.Record
