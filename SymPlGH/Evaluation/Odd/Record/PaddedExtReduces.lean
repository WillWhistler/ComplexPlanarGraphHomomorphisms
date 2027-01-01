module

public import SymPlGH.Evaluation.Odd.Record.PaddedBentFrame
public import SymPlGH.Evaluation.Odd.Fine.PaddedFamRule

/-!
# The ordinary passages on the words with the projection letters inside the full frame (Lemma 15.16 and
Section 15)

Lemma 15.16 (the ordinary passage of the probe through the padded word)
and Section 15 (the words with the letters of the actual orthogonal projections), read at the full
frame.

* `Shores.extPadding_reduces`: **at a shore, the ordinary passage of the padding with the projection letters through
  the padded word of a word `A` read as a range is the reduction of the restricted full-frame padded passage `c^A`
  along the adjoint of `J_T`**, as passages of coordinate spaces (`Shores.padPass_reduce` at the padded square of the
  padding, `wordPadding_readSq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces ReadWords
open scoped Kronecker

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
/-- **The ordinary passage with the projection letters is the reduction of the restricted full-frame padded
passage** (Lemma 15.16, the padding, in adjoint form): for a unitary passage `F` of the descended probe of the
shore through a word `A` with projection letters read as a range, the padded square of `F` read through the padded
presentations of the shore on these words is the reduction of `c^A` along `J_Tᴴ`, `J_T = ιᴴ J`, as passages of
coordinate spaces. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadding_reduces (hsd : (Sh.sh s).S.A.SnakeDual)
    {A : Words (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read)}
    (rT : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B)
      (Words.real (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read) A))
    (cP : Passage (ReadWords.dagger (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read) BimCat.bimMonoidalDagger)
      (Word.letter (Sum.inl (.P s))) A)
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
      ((Sh.extPadding R hV hp (Fine.pairOpenedAct R hV hp P pass B) (Fine.wordCar P (rl (.D s)).base)
        (pass (rl (.D s)).base) s ι' iso range pF hsd).toPaddingData.ordinaryPassage cP).map
      (Detectors.matPassage (Fine.rangePass (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort)
          (padPassMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s))
            (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
              (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) cP.map.hom)) ιE)
        (padPass_restrict_unitary _ _ (Sh.rangeActual_padPass rl s ha hunit rT hr) hcard hA h_vv
          (Sh.padPass_unitary s hsd ur) (Sh.padRange_left rl s hk hAp rT) (Sh.padRange_right rl s hk hsd rT) isoE
          rangeE)).map
      (Coord.dagger.adjoint
        (Coord.ofMat (ιEᴴ * rangeFrame (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s)))))) := by
  have hRead : Coord.mat ((Sh.extPadding R hV hp (Fine.pairOpenedAct R hV hp P pass B)
      (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base) s ι' iso range pF hsd).toPaddingData.readSq cP.map) =
      Fine.presentCutRight R hV hp (Fine.wordCar P (rl (.D s)).base)
          ((Sh.read (.M s) ⊗ Words.real (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read) A) ⊗
            Sh.read (.Md s)) (pass (rl (.D s)).base) ι' *
        Fine.balMat (show (Sh.sh s).S.X.DF.obj ⊗ ((Sh.read (.M s) ⊗
              Words.real (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read) A) ⊗ Sh.read (.Md s)) ⟶
            ((Sh.read (.M s) ⊗ Words.real (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read) A) ⊗
              Sh.read (.Md s)) ⊗ (Sh.sh s).S.X.DF.obj from
          Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
            (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) cP.map.hom) *
        (Fine.presentCut R hV hp (Fine.wordCar P (rl (.D s)).base)
          ((Sh.read (.M s) ⊗ Words.real (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read) A) ⊗
            Sh.read (.Md s)) (pass (rl (.D s)).base) ι')ᴴ :=
    wordPadding_readSq R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base) ι'
    (read := extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read) (m := Sum.inl (.M s)) (h := Sum.inl (.Md s))
    (x := Sum.inl (.P s)) (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary (Chains.evMate (Sh.sh s).S.X.chiL)
    (Chains.evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF (Sh.sh s).S.M_supp
    (Chains.unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.extEA (Fine.pairOpenedAct R hV hp P pass B) s).whiskerLeft_injective
      (Sh.extEA_evNorm (Fine.pairOpenedAct R hV hp P pass B) s) e)
    (fun e => (Sh.extEA (Fine.pairOpenedAct R hV hp P pass B) s).whiskerRight_md_injective
      (Sh.extEA_evNorm (Fine.pairOpenedAct R hV hp P pass B) s) e) cP.map
  have hC := congrArg Coord.mat ((Sh.extPadding R hV hp (Fine.pairOpenedAct R hV hp P pass B)
    (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base) s ι' iso range pF hsd).toPaddingData.ordinaryPassage
    cP).unitary_right
  change Coord.mat ((Sh.extPadding R hV hp (Fine.pairOpenedAct R hV hp P pass B) (Fine.wordCar P (rl (.D s)).base)
    (pass (rl (.D s)).base) s ι' iso range pF hsd).toPaddingData.readSq cP.map) *
      (Coord.mat ((Sh.extPadding R hV hp (Fine.pairOpenedAct R hV hp P pass B) (Fine.wordCar P (rl (.D s)).base)
        (pass (rl (.D s)).base) s ι' iso range pF hsd).toPaddingData.readSq cP.map))ᴴ = 1 at hC
  rw [hRead] at hC
  have e := Sh.padPass_reduce rl s ha hunit hsd rT cP.map.hom hr ι' hι iso range pF hk hAp hcard hA h_vv ur isoE rangeE
    hC
  rw [← hRead] at e
  exact Coord.hom_ext e

end SymPlGH.Evaluation.Odd.Record
