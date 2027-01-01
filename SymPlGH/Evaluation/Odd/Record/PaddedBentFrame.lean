module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPaddedBlocks
public import SymPlGH.Evaluation.Odd.Detectors.BentCable

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bent padded passages inside the full frame (Lemma 15.16)

Lemma 15.16 (the padding), read at the full frame: the restricted
full-frame padded passages `c^A` (`Fine.rangePass` of `padPassMember`) contain the ordinary passages through the
isometries `J_T = ιᴴ J`, and the full member of a padded map, compressed between the ranges of `E_T`, `E_T'`,
reads the padded map through them.

Over the members of a frame bank opened by the slots before the last two:

* `rangeMapMember`: the full member of a map of ranges, the full member of its transport to the base words;
  `rangeMapMember_mul_rangeFrame`: `G J = J' g` for the frame coordinates of the two ranges;
  `rangeMapMember_compress`: **the compression `G = ι'ᴴ G_full ι` of the full member between the ranges of `E_T`,
  `E_T'` reads the map through the restricted frame coordinates**, `J_T'ᴴ G J_T = g`.
* `Shores.padPass_reduce`: **at a shore, the padded square `c_T` of a passage through a carrier `T` read as a range is
  the reduction of the restricted full-frame padded passage `c^A` along the adjoint of `J_T`** (the adjoint form of
  (8)), for every padding of the shore; `Shores.chainPadding_reduces`: the ordinary passage through the padded word
  of a word of the shores, as passages of coordinate spaces.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section Members

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P}
  {Z Z' : BimCat (Fine.cornerRefFrobenius hV)}
  (rZ : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) Z)
  (rZ' : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) Z')

/-- **The full member of a map of ranges**: the full member of its transport `j'ᴴ g j` to the base words. -/
abbrev rangeMapMember (g : Z ⟶ Z') :
    Matrix (F.Tup sort × Fine.wordTy Y rZ'.base) (F.Tup sort × Fine.wordTy Y rZ.base) ℂ :=
  Fine.fullMember R hV hp P pass B (baseHom (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ g ≫ rZ'.j))

end Members

section Shores

open ReadWords

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P}
  {act' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))} {τ : Type}
  (Sh : ReadWords.Shores act' τ)
  (rl : ∀ a, ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) (Sh.read a)) (s : τ)
  (ha : Sh.ShoreActual s (Sh.rangeAct (Fine.pairOpenedAct R hV hp P pass B) rl))
  (hunit : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeUnit _)
    (rangeTensor _ (rl (.M s)) (rl (.Md s))) (Sh.sh s).S.A.unit)

include ha hunit in
/-- **The padded square of a shore is the reduction of the restricted full-frame padded passage** (Lemma 15.16, the
padding, in adjoint form): for a unitary range-actual passage `F` of the descended probe of the shore through a
carrier `T` read as a range, whose square `c_T = P' [padPass χ χ' F] Pᴴ` read through the free presentations of the
cut is a coisometry, `c_T (1 ⊗ J_Tᴴ) = (J_Tᴴ ⊗ 1) c^A`, `J_T = ιᴴ J`. For every padding of the shore (`wordPadding`,
on the words of the shores or with the projection letters) `c_T` is the padded square (`wordPadding_readSq`). -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.padPass_reduce (hsd : (Sh.sh s).S.A.SnakeDual)
    {T : BimCat (Fine.cornerRefFrobenius hV)} (rT : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) T)
    (Fm : Sh.read (.P s) ⊗ T ⟶ T ⊗ Sh.read (.P s))
    (hr : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.P s)) rT)
      (rangeTensor _ rT (rl (.P s))) Fm)
    (ι' : (Sh.sh s).S.X.DF.obj ⟶ Fine.FO R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base))
    (hι : (rl (.D s)).j ≫ (Fine.wordIso R hV hp P pass (rl (.D s)).base).hom = ι')
    (iso : ι' ≫ BimCat.adj ι' = 𝟙 _)
    (range : BimCat.adj ι' ≫ ι' =
      unitLeft (Sh.sh s).S.G.p (Fine.FO R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base)))
    (pF : UnitCommutes (Sh.sh s).S.G.p
      (Fine.FO R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base)))
    (hk : BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j ≫ (rl (.D s)).j =
      unitLeft (Sh.sh s).S.G.p (Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base))
    (hAp : UnitCommutes (Sh.sh s).S.G.p (Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base))
    (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : Fine.lastTwo sort 0 ≠ Fine.lastTwo sort 1)
    (h_vv : V * Vᴴ = 1)
    (ur : Fm ≫ BimCat.bimMonoidalDagger.adjoint Fm = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint Fm ≫ Fm = 𝟙 _)
    {K : Type} [Fintype K] [DecidableEq K]
    {ιE : Matrix (F.Tup sort × Fine.wordTy Y (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))).base) K ℂ}
    (isoE : ιEᴴ * ιE = 1)
    (rangeE : ιE * ιEᴴ = padRangeMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))))
    (hC : Fine.presentCutRight R hV hp (Fine.wordCar P (rl (.D s)).base)
            ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) (pass (rl (.D s)).base) ι' *
          Fine.balMat (show (Sh.sh s).S.X.DF.obj ⊗ ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) ⟶
              ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) ⊗ (Sh.sh s).S.X.DF.obj from
            Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
              (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) Fm) *
          (Fine.presentCut R hV hp (Fine.wordCar P (rl (.D s)).base)
            ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) (pass (rl (.D s)).base) ι')ᴴ *
        (Fine.presentCutRight R hV hp (Fine.wordCar P (rl (.D s)).base)
            ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) (pass (rl (.D s)).base) ι' *
          Fine.balMat (show (Sh.sh s).S.X.DF.obj ⊗ ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) ⟶
              ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) ⊗ (Sh.sh s).S.X.DF.obj from
            Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
              (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) Fm) *
          (Fine.presentCut R hV hp (Fine.wordCar P (rl (.D s)).base)
            ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) (pass (rl (.D s)).base) ι')ᴴ)ᴴ = 1) :
    Fine.presentCutRight R hV hp (Fine.wordCar P (rl (.D s)).base)
          ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) (pass (rl (.D s)).base) ι' *
        Fine.balMat (show (Sh.sh s).S.X.DF.obj ⊗ ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) ⟶
            ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) ⊗ (Sh.sh s).S.X.DF.obj from
          Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
            (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) Fm) *
        (Fine.presentCut R hV hp (Fine.wordCar P (rl (.D s)).base)
          ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) (pass (rl (.D s)).base) ι')ᴴ *
        ((1 : Matrix (Fine.wordTy Y (rl (.D s)).base) (Fine.wordTy Y (rl (.D s)).base) ℂ) ⊗ₖ
          (ιEᴴ * rangeFrame (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))))ᴴ) =
      ((ιEᴴ * rangeFrame (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))))ᴴ ⊗ₖ
          (1 : Matrix (Fine.wordTy Y (rl (.D s)).base) (Fine.wordTy Y (rl (.D s)).base) ℂ)) *
        Fine.rangePass (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort)
          (padPassMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s))
            (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
              (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) Fm)) ιE :=
  (Fine.rangePass_reduce_adj (Sh.chainPadding_restrict rl s ha hunit rT Fm hr ι' hι iso range pF rangeE)
    (padPass_restrict_unitary _ _ (Sh.rangeActual_padPass rl s ha hunit rT hr) hcard hA h_vv
      (Sh.padPass_unitary s hsd ur) (Sh.padRange_left rl s hk hAp rT) (Sh.padRange_right rl s hk hsd rT) isoE
      rangeE).1 hC).symm

include ha hunit in
/-- **The ordinary passage is the reduction of the restricted full-frame padded passage** (Lemma 15.16, the padding,
in adjoint form): for a unitary passage `F` of the descended probe of the shore through a word `A` read as a
range, the padded square of `F` read through the padded presentations of the shore is the reduction of `c^A` along
`J_Tᴴ`, `J_T = ιᴴ J`, as passages of coordinate spaces (`Shores.padPass_reduce`). -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.chainPadding_reduces (hsd : (Sh.sh s).S.A.SnakeDual)
    {A : Words Sh.read} (rT : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) (Words.real Sh.read A))
    (cP : Passage (ReadWords.dagger Sh.read BimCat.bimMonoidalDagger) (Word.letter (.P s)) A)
    (hr : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.P s)) rT)
      (rangeTensor _ rT (rl (.P s))) cP.map.hom)
    (ι' : (Sh.sh s).S.X.DF.obj ⟶ Fine.FO R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base))
    (hι : (rl (.D s)).j ≫ (Fine.wordIso R hV hp P pass (rl (.D s)).base).hom = ι')
    (iso : ι' ≫ BimCat.adj ι' = 𝟙 _)
    (range : BimCat.adj ι' ≫ ι' =
      unitLeft (Sh.sh s).S.G.p (Fine.FO R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base)))
    (pF : UnitCommutes (Sh.sh s).S.G.p
      (Fine.FO R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base)))
    (hk : BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j ≫ (rl (.D s)).j =
      unitLeft (Sh.sh s).S.G.p (Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base))
    (hAp : UnitCommutes (Sh.sh s).S.G.p (Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base))
    (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : Fine.lastTwo sort 0 ≠ Fine.lastTwo sort 1)
    (h_vv : V * Vᴴ = 1)
    (ur : cP.map.hom ≫ BimCat.bimMonoidalDagger.adjoint cP.map.hom = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint cP.map.hom ≫ cP.map.hom = 𝟙 _)
    {K : Type} [Fintype K] [DecidableEq K]
    {ιE : Matrix (F.Tup sort × Fine.wordTy Y (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))).base) K ℂ}
    (isoE : ιEᴴ * ιE = 1)
    (rangeE : ιE * ιEᴴ = padRangeMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s)))) :
    Detectors.CarrierReduces
      ((Sh.chainPadding R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base) s ι' iso range pF
        hsd).toPaddingData.ordinaryPassage cP).map
      (Detectors.matPassage (Fine.rangePass (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort)
          (padPassMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s))
            (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
              (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) cP.map.hom)) ιE)
        (padPass_restrict_unitary _ _ (Sh.rangeActual_padPass rl s ha hunit rT hr) hcard hA h_vv
          (Sh.padPass_unitary s hsd ur) (Sh.padRange_left rl s hk hAp rT) (Sh.padRange_right rl s hk hsd rT) isoE
          rangeE)).map
      (Coord.dagger.adjoint
        (Coord.ofMat (ιEᴴ * rangeFrame (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s)))))) := by
  have hC := congrArg Coord.mat ((Sh.chainPadding R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base)
    s ι' iso range pF hsd).toPaddingData.ordinaryPassage cP).unitary_right
  change Coord.mat ((Sh.chainPadding R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base)
    s ι' iso range pF hsd).toPaddingData.readSq cP.map) *
      (Coord.mat ((Sh.chainPadding R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base)
        s ι' iso range pF hsd).toPaddingData.readSq cP.map))ᴴ = 1 at hC
  rw [Sh.chainPadding_readSq rl s hsd cP.map ι' iso range pF] at hC
  have e := Sh.padPass_reduce rl s ha hunit hsd rT cP.map.hom hr ι' hι iso range pF hk hAp hcard hA h_vv ur isoE rangeE
    hC
  rw [← Sh.chainPadding_readSq rl s hsd cP.map ι' iso range pF] at e
  exact Coord.hom_ext e

end Shores

end SymPlGH.Evaluation.Odd.Record
