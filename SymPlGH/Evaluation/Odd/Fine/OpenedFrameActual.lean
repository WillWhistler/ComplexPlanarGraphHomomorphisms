module

public import SymPlGH.Evaluation.Odd.Fine.PaletteFrameExact
public import SymPlGH.Evaluation.Odd.Fine.WordInstances

@[expose] public section

attribute [local simp] Function.swap

/-!
# Actual opened maps from the members of a frame bank Lemma 15.16, Lemma 13.19

Lemma 15.16 (an opened map is actual when it is a composite of openings of actual maps of the
palette that are natural for the passages of the reference, and of their adjoints), Lemma 13.19 (the opening of a
natural coupon), Lemmas 13.19 and 17.24.

For a frame bank `B` of the codes and the letters, its opened bank by compression to the regular range gives the actual
class of the opened words (`frameAct`: the maps whose transport to the openings of the word carriers is the compression
of a member commuting with the regular projection). It contains:

* the opening `F(g)` of every map `g` between word carriers natural for the passages of the codes, as soon as the
  opening `1 ⊗ g` on the frame is a member (`frameAct_wordHom`); for the exact bank of palette frame data this holds
  when `g` is a member at the charts of the two words (`PaletteFrameData.bank_opening`, `frameAct_wordHom_bank`);
* hence the composites of such openings with the structure maps of the opened category (an actual class is closed
  under composition, tensor products, adjoints and the coherence maps).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

/-- **The actual class of the opened words of a frame bank** (for Lemma 21.5): the opened bank of
the compressions to the
regular range of the members, on the words. -/
abbrev frameAct (B : FrameBank (sort := sort) (Y := Y) P) :
    ActualClass (ReadWords.dagger (letterRead R hV hp P pass) (BimCat.bimMonoidalDagger)) :=
  wordAct R hV hp P pass (FrameBank.compress R hV hp P pass B)

/-- The actual class of a frame bank has finite actual rays. -/
theorem frameAct_finite (B : FrameBank (sort := sort) (Y := Y) P) :
    ActualFiniteRays (frameAct R hV hp P pass B) :=
  wordAct_finite R hV hp P pass _

/-- **The opening of a natural map of word carriers is actual** (Lemma 15.16, Lemma 13.19): when the
opening `1 ⊗ g` of `g`
on the frame is a member of the frame bank, the map of word readings whose transport is `F(g)` is actual. -/
theorem frameAct_wordHom (B : FrameBank (sort := sort) (Y := Y) P) {u v : Word L}
    {g : Matrix (wordTy Y v) (wordTy Y u) ℂ} (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g)
    (mem : ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ g) ∈ B.mem u v) :
    (InducedCategory.homMk ((wordIso R hV hp P pass u).hom ≫ wordHom R hV hp P pass hg ≫
        (wordIso R hV hp P pass v).inv) : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v) ∈
      (frameAct R hV hp P pass B).actual := by
  refine ⟨(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g,
    ⟨OpenedCarrierData.isBimMat_opening (passNatural_of_hom R hV hp hg (pass u) (pass v)), _, mem,
      FrameBank.regular_one_kron _, (FrameBank.cmp_one_kron _).symm⟩, ?_⟩
  change (wordIso R hV hp P pass u).inv ≫ ((wordIso R hV hp P pass u).hom ≫ wordHom R hV hp P pass hg ≫
      (wordIso R hV hp P pass v).inv) ≫ (wordIso R hV hp P pass v).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact (OpenedCarrierData.cmpHom_opening _).symm

end Frame

namespace PaletteFrameData

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr}
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (D : PaletteFrameData Pal F Y) {n : ℕ} (sort : Fin (n + 2) → σ)

/-- **The opening of a member on the frame is a member**: `1 ⊗ g` on the frame beside two words, for `g` a member at the
charts of the words. -/
theorem bank_opening {u v : Word L} {g : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    (hg : g ∈ Pal.currentCodeMapBank (D.palShores u) (D.palShores v) (D.palCurrents u) (D.palCurrents v)
      (D.palChart u) (D.palChart v)) :
    ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ g) ∈ D.bank sort u v :=
  Pal.currentCodeMapBank_parallel (D.frame_wire sort) hg

end PaletteFrameData

section Palette

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr}
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))
  (D : PaletteFrameData Pal F Y) (adj : Pal.AdjointClosed) (hP : D.SlotPassesBank P) (fin : D.RaysFinite sort)

/-- **The opening of a natural member is actual** at palette frame data (Lemma 15.16, Lemma 13.19):
for a map `g` between word
carriers natural for the passages of the codes and a member at the charts of the two words, the map of word readings whose
transport is `F(g)` is actual for the exact bank of the palette. -/
theorem frameAct_wordHom_bank {u v : Word L} {g : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g)
    (mem : g ∈ Pal.currentCodeMapBank (D.palShores u) (D.palShores v) (D.palCurrents u) (D.palCurrents v)
      (D.palChart u) (D.palChart v)) :
    (InducedCategory.homMk ((wordIso R hV hp P pass u).hom ≫ wordHom R hV hp P pass hg ≫
        (wordIso R hV hp P pass v).inv) : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v) ∈
      (frameAct R hV hp P pass (D.bankFrameBank sort adj hP fin)).actual :=
  frameAct_wordHom R hV hp P pass _ hg (D.bank_opening sort mem)

end Palette

end SymPlGH.Evaluation.Odd.Fine
