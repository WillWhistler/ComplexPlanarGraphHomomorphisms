module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerSpan
public import SymPlGH.Evaluation.Odd.Record.LeafFamilies
public import SymPlGH.Evaluation.Odd.Record.CombStaticAt
public import SymPlGH.Evaluation.Odd.Record.OpenEndAt

/-!
# The family of a letter on its neutral word at a member

Lemma 15.24 (the spanning columns for nonempty words, keeping independent columns of the product with their
ambient labels; at a cut, products followed by balance span by surjectivity of the balanced quotient).

The labels of a word of letters are the lists of one pair (register code, letter coordinate) per letter
(`RecordDatum.allLabelsW`). On a nonempty word their ambient vectors span the right-linear columns
(`RecordDatum.span_ambVec_allLabelsW`): on one letter the ambient vectors are the extended basis columns, and on a
longer word every right-linear column is a combination of chain composites of right-linear columns of the first letter
and of the rest. Hence an idempotent matrix keeping right-linear columns right-linear has the family of its products
with the ambient vectors of all labels as a corner family (`RecordDatum.isCornerFamily_allLabelsW`). At a member the
unit state of one piece is idempotent for the product of the neutral algebra and for the word product
(`PhaseComp.sMul_unitWord_single`, `PhaseComp.wordProd_unitWord_single`), and every corner of a class map of one piece
is the unit state (`PhaseComp.eq_unitWord_single`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum

variable (R) in
/-- **All labels of a word of letters**: one pair (register code, letter coordinate) per letter. -/
def allLabelsW : List (Fin R.letters) → List (List (ℕ × ℕ))
  | [] => [[]]
  | a :: w => (List.range (Fintype.card R.Reg)).flatMap fun r => (List.range (R.letterDim a)).flatMap fun q =>
      (allLabelsW w).map fun ℓ => (r, q) :: ℓ

/-- Every label list of a word has the length of the word. -/
theorem length_of_mem_allLabelsW : ∀ {w : List (Fin R.letters)} {ℓ : List (ℕ × ℕ)}, ℓ ∈ R.allLabelsW w →
    ℓ.length = w.length
  | [], ℓ, h => by
    simp only [allLabelsW, List.mem_singleton] at h
    subst h
    rfl
  | a :: w, ℓ, h => by
    simp only [allLabelsW, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨r, -, q, -, ℓ', hℓ', rfl⟩ := h
    simp only [List.length_cons, length_of_mem_allLabelsW hℓ']

/-- Prepending an admissible pair `(r, q)` to a label list of `w` gives a label list of `a :: w`. -/
theorem cons_mem_allLabelsW {a : Fin R.letters} {w : List (Fin R.letters)} {r q : ℕ} (hr : r < Fintype.card R.Reg)
    (hq : q < R.letterDim a) {ℓ : List (ℕ × ℕ)} (hℓ : ℓ ∈ R.allLabelsW w) : (r, q) :: ℓ ∈ R.allLabelsW (a :: w) := by
  simp only [allLabelsW, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨r, hr, q, hq, ℓ, hℓ, rfl⟩

/-- **On one letter the ambient vectors of all labels span the right-linear columns.** -/
theorem span_ambVec_single (a : Fin R.letters) (Y : Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × Unit) L.K)
    (hY : R.RightLinVec laws Y) :
    Y ∈ Submodule.span L.K ((fun ℓ => ambVec laws [a] ℓ) '' {ℓ | ℓ ∈ R.allLabelsW [a]}) := by
  classical
  have hext : Y = RightLinVec.extend laws (wordPassage (R.refPassage laws) [a]) (RightLinVec.value Y) :=
    RightLinVec.rightLin_eq_extend laws _ Y hY
  have hv : RightLinVec.value Y =
      ∑ p, RightLinVec.value Y p • (Pi.single p 1 : R.Reg × WordIdx R.letterDim [a] → L.K) := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hext, hv, RightLinVec.extend_sum]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [RightLinVec.extend_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨s, ⟨j, ⟨⟩⟩⟩ := p
  refine ⟨[(((Fintype.equivFin R.Reg) s).val, j.val)],
    cons_mem_allLabelsW ((Fintype.equivFin R.Reg) s).isLt j.isLt (by simp [allLabelsW]), ?_⟩
  exact (VerificationData.ambVec_single a _).trans (VerificationData.letterBasisVec_code a s j)

/-- **On a nonempty word of letters the ambient vectors of all labels span the right-linear columns.** -/
theorem span_ambVec_allLabelsW : ∀ (w : List (Fin R.letters)), w ≠ [] →
    ∀ Y : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K, R.RightLinVec laws Y →
      Y ∈ Submodule.span L.K ((fun ℓ => ambVec laws w ℓ) '' {ℓ | ℓ ∈ R.allLabelsW w})
  | [], h => absurd rfl h
  | [a], _ => span_ambVec_single a
  | a :: b :: w, _ => fun Y hY => by
    have hspan := RightLinVec.mem_span_chainComp_cast laws [a] (b :: w) (a :: b :: w) rfl Y hY
    refine (Submodule.span_le.mpr ?_) hspan
    rintro _ ⟨⟨X₁, X₂⟩, ⟨h₁, h₂⟩, rfl⟩
    have hm := Submodule.apply_mem_map₂ (chainBil R (rfl : a :: b :: w = [a] ++ (b :: w)))
      (span_ambVec_single a X₁ h₁) (span_ambVec_allLabelsW (b :: w) (List.cons_ne_nil _ _) X₂ h₂)
    rw [Submodule.map₂_span_span] at hm
    refine (Submodule.span_le.mpr ?_) hm
    rintro _ ⟨_, ⟨ℓ₁, hℓ₁, rfl⟩, _, ⟨ℓ₂, hℓ₂, rfl⟩, rfl⟩
    have hℓ₁' : ℓ₁ ∈ R.allLabelsW [a] := hℓ₁
    simp only [allLabelsW, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_singleton] at hℓ₁'
    obtain ⟨r, hr, q, hq, _, rfl, rfl⟩ := hℓ₁'
    refine Submodule.subset_span ⟨(r, q) :: ℓ₂, cons_mem_allLabelsW hr hq hℓ₂, ?_⟩
    beta_reduce
    rw [VerificationData.ambVec_single]
    rfl

/-- **The corner family of all labels** (Section 15): for an idempotent matrix `𝔇` on a nonempty word keeping
right-linear columns right-linear, the products of `𝔇` with the ambient vectors of all labels are right-linear, fixed by
`𝔇`, and span `𝔇` applied to the right-linear columns. -/
theorem isCornerFamily_allLabelsW {w : List (Fin R.letters)} (hw : w ≠ [])
    (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (hrl : ∀ X, R.RightLinVec laws X → R.RightLinVec laws (𝔇 * X)) (hidem : 𝔇 * 𝔇 = 𝔇) :
    IsCornerFamily laws 𝔇 fun j : Fin (R.allLabelsW w).length => 𝔇 * ambVec laws w ((R.allLabelsW w).get j) := by
  refine ⟨fun j => ⟨hrl _ (rightLinVec_ambVec laws _ _), ?_⟩, fun X hX => ?_⟩
  · show 𝔇 * (𝔇 * ambVec laws w ((R.allLabelsW w).get j)) = 𝔇 * ambVec laws w ((R.allLabelsW w).get j)
    rw [← Matrix.mul_assoc, hidem]
  · let T : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K →ₗ[L.K]
        Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K :=
      { toFun := fun M => 𝔇 * M, map_add' := fun M N => Matrix.mul_add _ _ _,
        map_smul' := fun k M => Matrix.mul_smul _ _ _ }
    have hspan := Submodule.mem_map_of_mem (f := T) (span_ambVec_allLabelsW w hw X hX)
    rw [Submodule.map_span] at hspan
    refine (Submodule.span_le.mpr ?_) hspan
    rintro _ ⟨_, ⟨ℓ, hℓ, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hℓ
    refine Submodule.subset_span ⟨j, ?_⟩
    show 𝔇 * ambVec laws w ((R.allLabelsW w).get j) = 𝔇 * ambVec laws w ℓ
    rw [hj]

end RecordDatum

namespace PhaseComp

open VerShared (classAverageOp_of_length_le_one)
open VerShared (opCoords classAverageOp)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **The unit state of one piece is idempotent for the word product.** -/
theorem wordProd_unitWord_single (b : Fin V.pieces) :
    wordProd (NMor.unitWord C [b]) (NMor.unitWord C [b]) = NMor.unitWord C [b] := by
  by_cases hb : C.Live b
  · have hl := liveWord_single hb
    have h := ω_wordProd hl (NMor.ω_unitWord_eq [b] hl) (NMor.ω_unitWord_eq [b] hl)
    rw [Matrix.one_mul, ← NMor.ω_unitWord_eq [b] hl] at h
    exact NMor.ω_injective h
  · apply Subtype.ext
    rw [eq_zero_of_not_live hb (wordProd (NMor.unitWord C [b]) (NMor.unitWord C [b])).2,
      eq_zero_of_not_live hb (NMor.unitWord C [b]).2]

/-- **Every corner of a class map of one piece is the unit state of the piece**, whether the piece is read at the
member or not. -/
theorem eq_unitWord_single {a : Fin V.pieces} {Cl : Type} [DecidableEq Cl] (c : Cl) (D : C.NMor [] [a])
    (hD : D.ω = opCoords [a] (V.classAverageOp [a] fun _ => c)) : D = NMor.unitWord C [a] := by
  by_cases ha : C.Live a
  · apply NMor.ω_injective
    rw [hD, NMor.ω_unitWord_eq [a] (liveWord_single ha), classAverageOp_of_length_le_one (by simp)]
  · apply Subtype.ext
    rw [eq_zero_of_not_live ha D.2, eq_zero_of_not_live ha (NMor.unitWord C [a]).2]

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
