module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapRuleData

/-!
# The cap rule with the survivors read from the next arc

See Section 15. In the cap rule the
survivors of an arc, `Σ_{j+1}`, are the support before the next arc, or the support of the record after the last
arc. So the family needs only the squared norms before the caps and the kernels (`CapRuleData.InFamilyFK`): the
survivors of arc `j` are preserved because the norm before arc `j + 1` lies in the family, and after the last arc
because the record does (`isSupportWitness_of_capRuleFK`).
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

namespace CapRuleData

variable {L : ExactFieldPresentation} {n q N : ℕ} (D : CapRuleData n q N)

/-- **The norm before the `j`-th arc and its kernel lie in the family**, up to nonzero scalars. -/
def InFamilyFK (family : ClosedRecordFamily (L.toMatrixValuePresentation q)) (j : ℕ) : Prop :=
  (∃ f ∈ family.scaled.functions n, ∀ z, L.complexEmbedding (f z) = (D.M j z).trace) ∧
    ∃ k ∈ family.scaled.functions (n + n), ∀ u, L.complexEmbedding (k u) = D.K0 j u

variable (family : ClosedRecordFamily (L.toMatrixValuePresentation q))
  (finite : (projectiveRay (L.toMatrixValuePresentation q).K '' family.functions (q * q)).Finite)

include finite in
/-- **The support before an arc is preserved** by the common operation, from the norm. -/
theorem preserves_of_FK {j : ℕ} (hj : j < D.steps) (h : D.InFamilyFK family j) :
    PreservesRelation (RecordDatum.capOp family finite) (capSupport D.tree D.pass j) := by
  obtain ⟨⟨f, hf, hval⟩, -⟩ := h
  have e1 : capSupport D.tree D.pass j = fun z => f z ≠ 0 := by
    funext z
    apply propext
    rw [D.supported j hj z]
    refine (not_congr (trace_eq_zero_iff_of_isGram (D.gram j z))).symm.trans ?_
    rw [← hval]
    exact RecordDatum.embedding_ne_zero_iff (f z)
  rw [e1]
  exact (RecordDatum.capOp_spec family finite).2 _ f hf

include finite in
/-- **(Lemma 15.21) at an arc.** -/
theorem R1K {j : ℕ} (hj : j < D.steps) (h : (∃ k ∈ family.scaled.functions (n + n), ∀ u, L.complexEmbedding (k u) = D.K0 j u)) :
    OneNonzeroValue fun z w => (D.M j z * D.M j w).trace := by
  classical
  obtain ⟨k, hk, hval⟩ := h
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

/-- **Equality of the reduced operators is a congruence on the support** (the sandwich test). -/
theorem classes_k {j : ℕ} (hj : j < D.steps) (h : (∃ k ∈ family.scaled.functions (n + n), ∀ u, L.complexEmbedding (k u) = D.K0 j u)) :
    LabelCongruence (RecordDatum.capOp family finite) (capSupport D.tree D.pass j) (D.M j) := by
  classical
  have hR1 := D.R1K family finite hj h
  obtain ⟨k, hk, hval⟩ := h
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

/-- **An arc is a positive cap step** when its norm and kernel lie in the family and its survivors are
preserved. -/
theorem positive_cap_step_fk {E : Type} (ebits : BitEncoding E)
    (same : Program (E × (List (Fin q) × List (Fin q))) Bool
      (prodBitEncoding ebits (prodBitEncoding (wordBits q) (wordBits q))) boolBitEncoding)
    (keep : Program (E × List (Fin q)) Bool (prodBitEncoding ebits (wordBits q)) boolBitEncoding)
    (r : ℕ) (hN : N ≤ r) (c : E) {j : ℕ} (hj : j < D.steps) (h : D.InFamilyFK family j)
    (survivors : PreservesRelation (RecordDatum.capOp family finite) (capSupport D.tree D.pass (j + 1)))
    (compare : ∀ a b, capSupport D.tree D.pass j a → capSupport D.tree D.pass j b →
      (same.run (c, (List.ofFn a, List.ofFn b)) = true ↔ (D.M j a * D.M j b).trace ≠ 0))
    (test : ∀ a, capSupport D.tree D.pass j a → (keep.run (c, List.ofFn a) = true ↔ D.pass j a)) :
    PositiveCapStep ebits same keep r (RecordDatum.capOp family finite) c (capSupport D.tree D.pass j)
      (D.pass j) :=
  ⟨Fin N, inferInstance, inferInstance, D.M j, D.gram j, D.R1K family finite hj h.2, D.supported j hj,
    D.passConst j hj, by simpa using hN, (RecordDatum.capOp_spec family finite).1,
    D.preserves_of_FK family finite hj h, survivors, D.classes_k family finite hj h.2, compare, test⟩

end CapRuleData

/-- **(Lemma 15.23) from the norms and kernels of a cap order in one family**, the survivors of each arc read
from the norm before the next arc, and after the last arc from the record, which lies in the family. -/
theorem isSupportWitness_of_capRuleFK {L : ExactFieldPresentation} {C : Type} (bits : BitEncoding C) {q N : ℕ}
    (arity : C → ℕ) (record : ∀ x, (Fin (arity x) → Fin q) → L.K) (D : ∀ x, CapRuleData (arity x) q N)
    (family : ClosedRecordFamily (L.toMatrixValuePresentation q))
    (finite : (projectiveRay (L.toMatrixValuePresentation q).K '' family.functions (q * q)).Finite)
    {E : Type} (ebits : BitEncoding E)
    (start : Program C (RecordFrameCode q) bits (recordFrameCodeBits q))
    (stepList : Program C (List E) bits (listBitEncoding ebits))
    (same : Program (E × (List (Fin q) × List (Fin q))) Bool
      (prodBitEncoding ebits (prodBitEncoding (wordBits q) (wordBits q))) boolBitEncoding)
    (keep : Program (E × List (Fin q)) Bool (prodBitEncoding ebits (wordBits q)) boolBitEncoding)
    (fallback : Fin q)
    (steps : ∀ x, (stepList.run x).length ≤ (D x).steps)
    (member : ∀ x j, j < (stepList.run x).length → (D x).InFamilyFK family j)
    (recordMem : ∀ x, ∃ g ∈ family.scaled.functions (arity x), ∀ z, record x z ≠ 0 ↔ g z ≠ 0)
    (compare : ∀ x j (h : j < (stepList.run x).length) a b,
      capSupport (D x).tree (D x).pass j a → capSupport (D x).tree (D x).pass j b →
        (same.run ((stepList.run x)[j], (List.ofFn a, List.ofFn b)) = true ↔
          ((D x).M j a * (D x).M j b).trace ≠ 0))
    (test : ∀ x j (h : j < (stepList.run x).length) a,
      capSupport (D x).tree (D x).pass j a →
        (keep.run ((stepList.run x)[j], List.ofFn a) = true ↔ (D x).pass j a))
    (first : ∀ x, RecordFrameFor (D x).tree (start.run x))
    (last : ∀ x, capSupport (D x).tree (D x).pass (stepList.run x).length = fun z => record x z ≠ 0) :
    ∃ witness : Program C (List Unit × List (List (Fin q))) bits (physicalTypeSearchSourceEncoding q),
      ∀ x, IsSupportWitness L (record x) (witness.run x) := by
  refine ⟨capWitness ebits same keep (N + 1) (Nat.succ_pos _) fallback (RecordDatum.capOp family finite)
    bits start stepList, fun x => ?_⟩
  refine capWitness_isSupportWitness_of_positive bits ebits same keep (N + 1) (Nat.succ_pos _) fallback
    (RecordDatum.capOp family finite) L start stepList x (record x)
    (capSupport (D x).tree (D x).pass) ((D x).pass) (fun j => capSupport_succ _ _ j) (fun j h => ?_)
    (first x) (last x)
  have hsurv : PreservesRelation (RecordDatum.capOp family finite) (capSupport (D x).tree (D x).pass (j + 1)) := by
    by_cases hj1 : j + 1 < (stepList.run x).length
    · exact (D x).preserves_of_FK family finite (lt_of_lt_of_le hj1 (steps x)) (member x (j + 1) hj1)
    · have he : j + 1 = (stepList.run x).length := by omega
      rw [he, last x]
      obtain ⟨g, hg, hrg⟩ := recordMem x
      have e : (fun z => record x z ≠ 0) = fun z => g z ≠ 0 := funext fun z => propext (hrg z)
      rw [e]
      exact (RecordDatum.capOp_spec family finite).2 _ g hg
  exact (D x).positive_cap_step_fk family finite ebits same keep (N + 1) (Nat.le_succ _) _
    (lt_of_lt_of_le h (steps x)) (member x j h) hsurv (compare x j h) (test x j h)

end SymPlGH.Evaluation.Odd.Record
