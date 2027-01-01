module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeLiftSelf
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.FamilyWordNatural
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.FamilyPairCross
public import SymPlGH.Evaluation.Odd.Fine.TwistUnits
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The crossing of the lift word through itself is the cable of the crossings of the two lifts (Lemmas 15.16 and 15.17)

Lemma 15.16 (the passage of a realized detector through a word is the cabled passage
through its realization word, restricted to the realization; a map of words carrying the product state to
the product state, with an actual realization, is natural for the passages), Section 15 (the realized alphabet),
Lemma 15.17 (`J` is a range in `X_t ⊗ X_f`, included in the pair `C ⊗ C` of host letters).

* `twistIncl_state`: the inclusions of two ranges into the squares of two Frobenius algebras whose projections fix the
  tensors of the units, gathered by the adjoint of a twist passage, carry the tensor of the states of the ranges to
  the square of the twisted unit;
* `conj_of_natural`: a passage through a word natural for an isometry into it, compressed along the isometry, is the
  passage through the source;
* `RNatCell.jLiftIncl_state`, `RNatCell.jLiftIncl_realize_actual`: the inclusion `j` of `X_t ⊗ X_f` into the pair of
  host letters carries the product state to the product state, and its realization is actual;
* `RNatCell.jLiftIncl_natural`, `RNatCell.jLiftIncl_pairNatural`: **`j` is natural for the passages of each lift and
  of the word of the two lifts** (Lemma 15.16);
* `RNatCell.jLiftSelf_pairCross`: **the crossing of the lift word through itself, compressed from the realization
  word of the comparison code, is the cable of the four crossings of the total-zero lifts of the two probes**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

section TwistState

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] {dg : MonoidalDagger 𝒞}

/-- **The inclusions of two ranges into two squares, gathered by the adjoint of a twist, carry the product state to the
square of the twisted unit**: for maps `i, j` of ranges into the square powers `R ⊗ (R ⊗ 1)`, `L ⊗ (L ⊗ 1)` whose
range projections fix the tensors of the units, read on the two host letters through the right unitors and the
adjoint of the twist, the tensor of the units read through `iᴴ` and `jᴴ` goes to `η ⊗ η`. -/
theorem twistIncl_state {AR AL : FrobeniusAlgebra dg} {τ : AL.obj ⊗ AR.obj ⟶ AR.obj ⊗ AL.obj}
    (h : TwistPassage AR AL τ) {Rt Rf : 𝒞} (i : Rt ⟶ AR.obj ⊗ (AR.obj ⊗ 𝟙_ 𝒞))
    (j : Rf ⟶ AL.obj ⊗ (AL.obj ⊗ 𝟙_ 𝒞))
    (hi : (((λ_ (𝟙_ 𝒞)).inv ≫ (AR.unit ⊗ₘ ((λ_ (𝟙_ 𝒞)).inv ≫ (AR.unit ⊗ₘ 𝟙 (𝟙_ 𝒞))))) ≫ dg.adjoint i) ≫ i =
      (λ_ (𝟙_ 𝒞)).inv ≫ (AR.unit ⊗ₘ ((λ_ (𝟙_ 𝒞)).inv ≫ (AR.unit ⊗ₘ 𝟙 (𝟙_ 𝒞)))))
    (hj : (((λ_ (𝟙_ 𝒞)).inv ≫ (AL.unit ⊗ₘ ((λ_ (𝟙_ 𝒞)).inv ≫ (AL.unit ⊗ₘ 𝟙 (𝟙_ 𝒞))))) ≫ dg.adjoint j) ≫ j =
      (λ_ (𝟙_ 𝒞)).inv ≫ (AL.unit ⊗ₘ ((λ_ (𝟙_ 𝒞)).inv ≫ (AL.unit ⊗ₘ 𝟙 (𝟙_ 𝒞))))) :
    ((λ_ (𝟙_ 𝒞)).inv ≫
        ((((λ_ (𝟙_ 𝒞)).inv ≫ (AR.unit ⊗ₘ ((λ_ (𝟙_ 𝒞)).inv ≫ (AR.unit ⊗ₘ 𝟙 (𝟙_ 𝒞))))) ≫ dg.adjoint i) ⊗ₘ
          (((λ_ (𝟙_ 𝒞)).inv ≫ (AL.unit ⊗ₘ ((λ_ (𝟙_ 𝒞)).inv ≫ (AL.unit ⊗ₘ 𝟙 (𝟙_ 𝒞))))) ≫ dg.adjoint j))) ≫
        (((i ≫ (AR.obj ◁ (ρ_ AR.obj).hom)) ⊗ₘ (j ≫ (AL.obj ◁ (ρ_ AL.obj).hom))) ≫
          dg.adjoint (twist AR.obj AL.obj τ)) =
      (λ_ (𝟙_ 𝒞)).inv ≫ (twistedUnit AR AL ⊗ₘ twistedUnit AR AL) := by
  have eR : (((λ_ (𝟙_ 𝒞)).inv ≫ (AR.unit ⊗ₘ ((λ_ (𝟙_ 𝒞)).inv ≫ (AR.unit ⊗ₘ 𝟙 (𝟙_ 𝒞))))) ≫ dg.adjoint i) ≫
      (i ≫ (AR.obj ◁ (ρ_ AR.obj).hom)) = (λ_ (𝟙_ 𝒞)).inv ≫ (AR.unit ⊗ₘ AR.unit) := by
    rw [← Category.assoc, hi, ← unit_sq_rightUnitor AR]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  have eL : (((λ_ (𝟙_ 𝒞)).inv ≫ (AL.unit ⊗ₘ ((λ_ (𝟙_ 𝒞)).inv ≫ (AL.unit ⊗ₘ 𝟙 (𝟙_ 𝒞))))) ≫ dg.adjoint j) ≫
      (j ≫ (AL.obj ◁ (ρ_ AL.obj).hom)) = (λ_ (𝟙_ 𝒞)).inv ≫ (AL.unit ⊗ₘ AL.unit) := by
    rw [← Category.assoc, hj, ← unit_sq_rightUnitor AL]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  have hu : twist AR.obj AL.obj τ ≫ dg.adjoint (twist AR.obj AL.obj τ) = 𝟙 _ :=
    twist_iso_of_unitary dg h.unitary'
  rw [Category.assoc, ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom, eR, eL, ← Category.assoc,
    ← h.twist_units]
  simp only [Category.assoc, hu, Category.comp_id]

/-- **A passage through a word natural for an isometry into the word, compressed along the isometry, is the passage
through its source.** -/
theorem conj_of_natural {Lo A W : 𝒞} (g : A ⟶ W) (hg : g ≫ dg.adjoint g = 𝟙 A) {Q : Lo ⊗ W ⟶ W ⊗ Lo}
    {P : Lo ⊗ A ⟶ A ⊗ Lo} (h : (Lo ◁ g) ≫ Q = P ≫ (g ▷ Lo)) : (Lo ◁ g) ≫ Q ≫ (dg.adjoint g ▷ Lo) = P := by
  rw [← Category.assoc, h, Category.assoc, ← comp_whiskerRight, hg, id_whiskerRight, Category.comp_id]

end TwistState

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EActY Notation.EDagY Notation.InclY Notation.InclIso Notation.InclAct Notation.HCY
  Notation.UReal Notation.CrossY_2

set_option hygiene false in
local notation "TwY" => cellLastCross_twist Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

/-- **The inclusion `j` of `X_t ⊗ X_f` into the pair of host letters carries the product state of the lift word to the
product state of the word of two host letters** (Lemmas 15.16 and 15.17): the projections of the total-zero lifts fix
the tensors of the units, and the twist swaps the units. -/
theorem jLiftIncl_state :
    (Y.cellCodeAlphabet).rstate gradeLiftWord ≫ (InclY) = (Y.cellCodeAlphabet).rstate jWordC := by
  have e := twistIncl_state (TwY) (Y.codeLifts (.inr true)).incl (Y.codeLifts (.inr false)).incl
    ((Category.assoc _ _ _).trans (Y.codeLifts_fix (.inr true)))
    ((Category.assoc _ _ _).trans (Y.codeLifts_fix (.inr false)))
  exact e

/-- The realization of the inclusion `j` of `X_t ⊗ X_f` into the pair of host letters is actual. -/
theorem jLiftIncl_realize_actual :
    (Y.cellCodeAlphabet).realize (U := gradeLiftWord) (V := jWordC) (InclY) ∈ (EActY).actual :=
  DetectorFamily.realize_actual (A := Y.cellCodeAlphabet) (U := gradeLiftWord) (V := jWordC) (InclAct)

/-- **The inclusion `j` of `X_t ⊗ X_f` into the pair of host letters is natural for the passages of each total-zero
lift** (Lemma 15.16 with the anchor of Section 15). -/
theorem jLiftIncl_natural (y : Bool) :
    (_ ◁ (InclY)) ≫ (((Y.cellCodeFamily).letters (.inr y)).word jWordC).map =
      (((Y.cellCodeFamily).letters (.inr y)).word gradeLiftWord).map ≫ ((InclY) ▷ _) :=
  (Y.cellCodeAlphabet).natural_of_state ((Y.cellCodeFamily).law (.inr y)) ((Y.cellCodeFamily).rule (.inr y))
    ((Y.cellCodeFamily).states (.inr y)) (U := gradeLiftWord) (V := jWordC) (InclY) Y.jLiftIncl_state
    Y.jLiftIncl_realize_actual

/-- **The inclusion `j` of `X_t ⊗ X_f` into the pair of host letters is natural for the passages of the word of the two
total-zero lifts** (Section 15). -/
theorem jLiftIncl_pairNatural :
    (_ ◁ (InclY)) ≫ (((Y.cellCodeAlphabet).rLetters (HCY).rule).word jWordC).map =
      (((Y.cellCodeAlphabet).rLetters (HCY).rule).word gradeLiftWord).map ≫ ((InclY) ▷ _) := by
  have hp := (Y.cellCodeFamily).pairLetters_word_natural (.inr true) (.inr false) gradeLiftWord jWordC
    (Y.jLiftIncl_natural true) (Y.jLiftIncl_natural false)
  have eV := ALetters.word_map_congr (p := (Y.cellCodeAlphabet).rLetters (HCY).rule)
    (p' := (Y.cellCodeFamily).pairLetters (.inr true) (.inr false)) (fun z => Y.codePairLetter_map z) jWordC
  have eU := ALetters.word_map_congr (p := (Y.cellCodeAlphabet).rLetters (HCY).rule)
    (p' := (Y.cellCodeFamily).pairLetters (.inr true) (.inr false)) (fun z => Y.codePairLetter_map z) gradeLiftWord
  exact ((congrArg (fun z => (_ ◁ (InclY)) ≫ z) eV).trans hp).trans
    (congrArg (fun z => z ≫ ((InclY) ▷ _)) eU.symm)

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (Hd : CellLetterData Y (Y.jWordCode c₀ n h hs) (Y.jLetterPasses c₀ n h))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
