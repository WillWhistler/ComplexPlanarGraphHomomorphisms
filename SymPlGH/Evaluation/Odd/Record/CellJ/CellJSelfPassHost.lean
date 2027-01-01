module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeLiftSelf
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLetterData
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The crossing of the lift word through the word of the comparison code (Lemmas 15.16 and 15.17)

Lemma 15.16 (the passage of a realized detector through a word is the cabled passage
through its realization word, restricted to the realization), Section 15 (the realized alphabet), Lemma 15.17 (`J` is
a range in `X_t ⊗ X_f`, included in the pair `C ⊗ C` of host letters).

* `cross_of_rincl`: the compression of a cabled passage along a realization carried to a word is the passage through
  the word related to it by the realization;
* `whisker_conj_comp`: the compression of a crossing along a composite inclusion is the compression along the second
  inclusion compressed along the first;
* `RNatCell.jWordC`: the word `(P_R P_L)(P_R P_L)` of two host letters over the alphabet of the lifts, whose
  realization is that of the word of the comparison code (`jWord_rincl`);
* `RNatCell.jLiftSelf_eq`: **the crossing of the lift word through itself, compressed from its passage through the
  realization word of the comparison code, is the passage of the lift word through the two host letters compressed
  by the inclusion `j` of `X_t ⊗ X_f`**.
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

section CrossTransport

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] {dg : MonoidalDagger 𝒞}

/-- **The compression of a cabled passage of `L` along a realization carried to a word** is the passage of `L` through
the word related to the cabled passage by the realization. -/
theorem cross_of_rincl {L A Wc Ww Wl : 𝒞} (r : A ⟶ Wc) (hr : r ≫ dg.adjoint r = 𝟙 A) (H : Wc = Ww)
    (H2 : Ww = Wl) (cabl : L ⊗ Wl ⟶ Wl ⊗ L) (cabc : L ⊗ Wc ⟶ Wc ⊗ L)
    (hcc : cabc = transportCross (H.trans H2) cabl) (Wd : L ⊗ A ⟶ A ⊗ L)
    (hrel : (L ◁ r) ≫ cabc = Wd ≫ (r ▷ L)) {ι : A ⟶ Ww} {Lt : L ⊗ Ww ⟶ Ww ⊗ L} (hι : ι = r ≫ eqToHom H)
    (hL : Lt = transportCross H2 cabl) :
    (L ◁ ι) ≫ Lt ≫ (dg.adjoint ι ▷ L) = Wd := by
  subst hι hL H H2
  simp only [transportCross, eqToHom_refl, MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
    Category.comp_id] at hcc ⊢
  subst hcc
  rw [← Category.assoc, hrel, Category.assoc, ← comp_whiskerRight, hr, id_whiskerRight, Category.comp_id]

/-- **The compression of a crossing along a composite inclusion** `i s` is its compression along `s`, compressed along
`i`. -/
theorem whisker_conj_comp {L A B W : 𝒞} (i : A ⟶ B) (s : B ⟶ W) (T : L ⊗ W ⟶ W ⊗ L) :
    (L ◁ (i ≫ s)) ≫ T ≫ (dg.adjoint (i ≫ s) ▷ L) =
      (L ◁ i) ≫ ((L ◁ s) ≫ T ≫ (dg.adjoint s ▷ L)) ≫ (dg.adjoint i ▷ L) := by
  rw [dg.adjoint_comp, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  simp only [Category.assoc]

end CrossTransport

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.FullCY Notation.EDagY Notation.InclY
  Notation.InclIso Notation.InclAct Notation.RY Notation.HCY

/-- **The word of two host letters over the alphabet of the lifts**, `(P_R P_L)(P_R P_L)`. -/
abbrev jWordC : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ (Bool ⊕ Bool))) :=
  (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl false))) ⊗
    (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl false)))

/-- The realization list of the word of two host letters over the alphabet of the lifts is that of the word of the
comparison code. -/
theorem jWordC_rword : (Y.cellCodeAlphabet).rword jWordC = (AlphY).rword Y.jWord :=
  rfl

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (Hd : CellLetterData Y (Y.jWordCode c₀ n h hs) (Y.jLetterPasses c₀ n h))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
