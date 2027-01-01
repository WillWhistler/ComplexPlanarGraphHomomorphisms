module

public import SymPlGH.Evaluation.Odd.Record.ExchangeCarrier

/-!
# The ordinary carrier of a shore at the second position (Lemma 15.16)

Lemma 15.16 for two lifts of shores of one sort, at a shore of a frame opened by the slots
before the last two: the probe of the shore sits at a slot `a` of the cell, a carrier `Y_b` of a lift at a slot `b` of
the same sort before the cell is read through an isometry `jY` into the realization word of the lift `Y₀` at `a`, the
range projection of `jY` being the slot conjugate of the range projection of `Y₀` by the exchange `g` of `a` and `b`
(Lemma 13.27).

* `ExchSite`: these data; `ExchProbe`: a range `i` of the probe (for instance in its realization word) for which the
  Morita factor `χ` of the shore and its mate are range-actual (`Shores.exchProbe`: the range of the probe letter);
  `ExchPass`: a passage `F` of the probe through `Y_b`, with a passage `F₀` of the probe through `Y₀` and a relative
  passage `R'` related to the full member of `F₀` with the exchange erased and reading the supported form
  `(i ⊗ jY)ᴴ F (jY ⊗ i)` of `F`;
* `ExchSite.padRange_idem`, `ExchSite.padRange_adjoint`, `ExchPass.gram`, `ExchPass.cogram`, `ExchPass.support`,
  `ExchPass.copy`, `ExchPass.unit`: **the identities of the witnesses `E`, `N` of the padded passage at `b`** on all
  tuples, from their regular readings and the identities at the cell;
* `ExchPass.unitary`, `ExchPass.blocks`, `ExchPass.mem`: the restricted full-frame passage `c^A` of `N` on the range of
  `E` is unitary, with checkerboard block projections (Lemma 13.4), and `N` is a member of the bank;
* `frameIncl_isometry`, `ExchSite.restrictFrame_isometry`, `ExchPass.frame_reduces`: the restricted frame coordinates
  `J_T = ιᴴ J_w jZ` of `Z = M Y_b H` are an isometry, and **every unitary passage of coordinate spaces with the matrix
  of the padded square of `F` reduces to `c^A`** along `J_Tᴴ` (Lemma 15.16).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}

/-- **The frame coordinates of an isometry into a word are an isometry.** -/
theorem frameIncl_isometry {w : Word L} {Z : BimCat (Fine.cornerRefFrobenius hV)}
    {jZ : Z ⟶ Words.real (Fine.letterRead R hV hp P pass) w}
    (hjZ : jZ ≫ BimCat.bimMonoidalDagger.adjoint jZ = 𝟙 Z) :
    (Fine.wordFrameIncl R hV hp P pass w * BimCat.mat jZ)ᴴ * (Fine.wordFrameIncl R hV hp P pass w * BimCat.mat jZ) =
      1 := by
  have h : BimCat.mat (BimCat.bimMonoidalDagger.adjoint jZ) * BimCat.mat jZ = 1 := by
    rw [← BimCat.mat_comp, hjZ, BimCat.mat_id]
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Fine.wordFrameIncl R hV hp P pass w)ᴴ,
    Fine.wordFrameIncl_isometry, Matrix.one_mul]
  exact h

variable (B : Fine.FrameBank (sort := sort) (Y := Y) P) (g : SlotPerm (F.slotCount sort))

/-- **A second position of a lift** (Lemmas 13.27 and 15.16): a carrier `Yb` read through an isometry `jY` into the
realization word of the range of a lift `T₀` at the first position, the range projection of `jY` being the slot
conjugate by `g` of the range projection of `T₀`. -/
structure ExchSite (Yb : BimCat (Fine.cornerRefFrobenius hV)) where
  /-- The lift at the first position. -/
  T₀ : BimCat (Fine.cornerRefFrobenius hV)
  /-- The range of the lift at the first position. -/
  rT₀ : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) T₀
  /-- The isometry of the carrier into the realization word of `T₀`. -/
  jY : Yb ⟶ Words.real (Fine.letterRead R hV hp P pass) rT₀.base
  isoY : jY ≫ BimCat.bimMonoidalDagger.adjoint jY = 𝟙 Yb
  hb₀ : Fine.OpenedCarrierData.IsBimMat (Fine.wordData R hV hp P pass rT₀.base)
    (Fine.wordData R hV hp P pass rT₀.base) (Fine.FrameBank.cmp (R := R) (padRangeMember B rT₀))
  /-- The range projection of `jY` is the slot conjugate of the range projection of `T₀`. -/
  hY : (Fine.slotConjHom hV hp P pass g hb₀).hom = BimCat.bimMonoidalDagger.adjoint jY ≫ jY

variable {act' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))} {τ : Type}
  {Sh : ReadWords.Shores act' τ}
  (rl : ∀ a, ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) (Sh.read a)) (s : τ)

/-- **A range of the probe of a shore for the padding** (Lemma 15.16): a range `rU` of the probe (for
instance in its realization word) for which the Morita factor `χ` of the shore and its genuine mate are
range-actual. -/
structure ExchProbe where
  /-- The range of the probe. -/
  rU : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) (Sh.read (.P s))
  chi : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.D s)) (rl (.M s)))
    (rangeTensor _ (rl (.M s)) rU) (Sh.sh s).S.X.chiL
  mate : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.Md s)) (rl (.D s)))
    (rangeTensor _ rU (rl (.Md s))) (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL)

/-- **A passage of the probe through the carrier at the second position, with its witness** (Section 15): a passage
`F₀` of the probe through the lift at the first position, range-actual, unitary and natural for the product and the
unit of the probe, and a relative passage `R'`, related to the full member of `F₀` with the exchange erased, reading
the supported form `(i ⊗ jY)ᴴ F (jY ⊗ i)` of the passage `F` (`i` the range of the probe). -/
structure ExchPass (U : ExchProbe B rl s) {Yb : BimCat (Fine.cornerRefFrobenius hV)} (W : ExchSite B g Yb)
    (F' : Sh.read (.P s) ⊗ Yb ⟶ Yb ⊗ Sh.read (.P s)) where
  /-- The passage of the probe through the lift at the first position. -/
  F₀ : Sh.read (.P s) ⊗ W.T₀ ⟶ W.T₀ ⊗ Sh.read (.P s)
  hF₀ : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ U.rU W.rT₀) (rangeTensor _ W.rT₀ U.rU) F₀
  uF₀ : F₀ ≫ BimCat.bimMonoidalDagger.adjoint F₀ = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint F₀ ≫ F₀ = 𝟙 _
  mulF₀ : MoritaDict.Rel (MoritaDict.tens F₀ F₀) F₀ (Sh.sh s).S.X.mulP (Sh.sh s).S.X.mulP
  unitF₀ : MoritaDict.Rel (MoritaDict.unitDict W.T₀) F₀ (Sh.sh s).S.X.unitP (Sh.sh s).S.X.unitP
  /-- The relative passage at the second position. -/
  R' : Matrix (F.Tup sort × Fine.wordTy Y (.tensor W.rT₀.base U.rU.base))
    (F.Tup sort × Fine.wordTy Y (.tensor U.rU.base W.rT₀.base)) ℂ
  related : Fine.ExchangeRelated sort g R' (rangeMapMember (rangeTensor _ U.rU W.rT₀) (rangeTensor _ W.rT₀ U.rU) F₀)
  reads : Fine.RegularReads R hV hp P pass B (u := .tensor U.rU.base W.rT₀.base) (v := .tensor W.rT₀.base U.rU.base)
    (BimCat.bimMonoidalDagger.adjoint (U.rU.j ⊗ₘ W.jY) ≫ F' ≫ (W.jY ⊗ₘ U.rU.j)) R'

variable {B g} (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s))
  (hA : Fine.lastTwo sort 0 ≠ Fine.lastTwo sort 1) (h_vv : V * Vᴴ = 1)
  {s₀ : σ} {i₀ i₁ : Fin (F.slotCount sort s₀)} (hi₀ : n ≤ (F.slotAt sort s₀ i₀ : ℕ))
  (hi₁ : (F.slotAt sort s₀ i₁ : ℕ) < n) (hg : g = Fine.slotTransposition sort s₀ i₀ i₁)
  (hS : ∀ u, (F.slotExchange sort g ⊗ₖ (1 : Matrix (Fine.wordTy Y u) (Fine.wordTy Y u) ℂ)) ∈ B.mem u u)

namespace ExchSite

variable {Yb : BimCat (Fine.cornerRefFrobenius hV)} (W : ExchSite B g Yb)

include hcard hA h_vv hi₀ hi₁ hg hS in
/-- **The range projection `E = e_M ⊗ e_Y ⊗ e_H` of the padded carrier at the second position is idempotent.** -/
theorem padRange_idem : exchPadRange rl s g W.rT₀ * exchPadRange rl s g W.rT₀ = exchPadRange rl s g W.rT₀ :=
  exchPadRange_mul_self rl s g W.rT₀ hcard hA h_vv hi₀ hi₁ hg
    (exchPadRange_mul_self_reading rl s g W.rT₀ W.jY hS W.hb₀ W.hY h_vv W.isoY)

include hcard hA h_vv hi₀ hi₁ hg hS in
/-- **The range projection of the padded carrier at the second position is self-adjoint.** -/
theorem padRange_adjoint : (exchPadRange rl s g W.rT₀)ᴴ = exchPadRange rl s g W.rT₀ :=
  exchPadRange_conjTranspose rl s g W.rT₀ hcard hA h_vv hi₀ hi₁ hg
    (exchPadRange_conjTranspose_reading rl s g W.rT₀ W.jY hS W.hb₀ W.hY h_vv W.isoY)

include hS in
/-- **The restricted frame coordinates `J_T = ιᴴ J_w jZ` of `Z = M Y_b H` are an isometry**, on the range of `E`
through an isometry `ι`. -/
theorem restrictFrame_isometry {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (F.Tup sort × Fine.wordTy Y (.tensor (.tensor (rl (.M s)).base W.rT₀.base) (rl (.Md s)).base)) K ℂ}
    (range : ι * ιᴴ = exchPadRange rl s g W.rT₀) :
    (ιᴴ * (Fine.wordFrameIncl R hV hp P pass (.tensor (.tensor (rl (.M s)).base W.rT₀.base) (rl (.Md s)).base) *
        BimCat.mat (((rl (.M s)).j ⊗ₘ W.jY) ⊗ₘ (rl (.Md s)).j)))ᴴ *
      (ιᴴ * (Fine.wordFrameIncl R hV hp P pass (.tensor (.tensor (rl (.M s)).base W.rT₀.base) (rl (.Md s)).base) *
        BimCat.mat (((rl (.M s)).j ⊗ₘ W.jY) ⊗ₘ (rl (.Md s)).j))) = 1 := by
  have hjZ := tensor_isometry BimCat.bimMonoidalDagger
    (tensor_isometry BimCat.bimMonoidalDagger (rl (.M s)).iso W.isoY) (rl (.Md s)).iso
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc ι, range,
    exchPadRange_mul_frame _ (exchPadRange_reads rl s g W.rT₀ W.jY hS W.hb₀ W.hY) hjZ]
  exact frameIncl_isometry hjZ

end ExchSite

namespace ExchPass

variable {rl s} {U : ExchProbe B rl s} {Yb : BimCat (Fine.cornerRefFrobenius hV)} {W : ExchSite B g Yb}
  {F' : Sh.read (.P s) ⊗ Yb ⟶ Yb ⊗ Sh.read (.P s)} (X : ExchPass B g rl s U W F')
  (hsd : (Sh.sh s).S.A.SnakeDual)
  (hk : BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j ≫ (rl (.D s)).j =
    unitLeft (Sh.sh s).S.G.p (Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base))
  (hAp : UnitCommutes (Sh.sh s).S.G.p (Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base))
  (uF : F' ≫ BimCat.bimMonoidalDagger.adjoint F' = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint F' ≫ F' = 𝟙 _)

include hcard hA h_vv hi₀ hi₁ hg hS hsd hk hAp uF in
/-- **The Gram identity of the padded passage at the second position**, `Nᴴ N = T_D (1_D ⊗ E) T_Dᴴ`. -/
theorem gram :
    (exchPadPass rl s W.rT₀ U.rU X.R')ᴴ * exchPadPass rl s W.rT₀ U.rU X.R' =
      Fine.ltensorMat (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort) (exchPadRange rl s g W.rT₀) :=
  exchPadPass_gram rl s g W.rT₀ hcard hA h_vv hi₀ hi₁ hg U.chi U.mate X.hF₀ X.related X.uF₀ hsd hk hAp
    (exchPadPass_gram_reading rl s g W.rT₀ W.jY hS W.hb₀ W.hY h_vv W.isoY U.chi U.mate X.reads uF hsd hk hAp)

include hcard hA h_vv hi₀ hi₁ hg hS hsd hk uF in
/-- **The co-Gram identity of the padded passage at the second position**, `N Nᴴ = E ⊗ 1_D`. -/
theorem cogram :
    exchPadPass rl s W.rT₀ U.rU X.R' * (exchPadPass rl s W.rT₀ U.rU X.R')ᴴ =
      Fine.rtensorMat (exchPadRange rl s g W.rT₀) (Fine.wordTy Y (rl (.D s)).base) :=
  exchPadPass_cogram rl s g W.rT₀ hcard hA h_vv hi₀ hi₁ hg U.chi U.mate X.hF₀ X.related X.uF₀ hsd hk
    (exchPadPass_cogram_reading rl s g W.rT₀ W.jY hS W.hb₀ W.hY h_vv W.isoY U.chi U.mate X.reads uF hsd hk)

include hcard hA h_vv hi₀ hi₁ hg hS in
/-- **The padded passage at the second position lies in the range of `E` on its output.** -/
theorem support : Fine.RangeSupported (exchPadRange rl s g W.rT₀) (exchPadPass rl s W.rT₀ U.rU X.R') :=
  exchPadPass_support rl s g W.rT₀ hcard hA h_vv hi₀ hi₁ hg U.chi U.mate X.hF₀ X.related
    (exchPadPass_support_reading rl s g W.rT₀ W.jY hS W.hb₀ W.hY h_vv W.isoY U.chi U.mate X.reads)

include hcard hA h_vv hi₀ hi₁ hg hS hsd in
/-- **The COPY square of the padded passage at the second position**, for a passage `F` natural for the product of the
probe and the full member `1 ⊗ g` of the opened product `m'` of the base word of `D`. -/
theorem copy (mulF : MoritaDict.Rel (MoritaDict.tens F' F') F' (Sh.sh s).S.X.mulP (Sh.sh s).S.X.mulP)
    (m' : Words.real (Fine.letterRead R hV hp P pass) (.tensor (rl (.D s)).base (rl (.D s)).base) ⟶
      Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base)
    (h1 : m' ≫ BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j =
      (BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j ⊗ₘ BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j) ≫
        (Sh.sh s).S.X.DF.mul)
    (h2 : (Sh.sh s).S.X.DF.mul ≫ (rl (.D s)).j = ((rl (.D s)).j ⊗ₘ (rl (.D s)).j) ≫ m')
    (hμ : baseHom m' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    {gm : Matrix (Fine.wordTy Y (rl (.D s)).base) (Fine.wordTy Y (rl (.D s)).base × Fine.wordTy Y (rl (.D s)).base) ℂ}
    (hfm : Fine.fullMember R hV hp P pass B (baseHom m') = (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ gm) :
    Fine.CopyMember (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort) gm
      (F.framePassage (Fine.wordCar P (.tensor (.tensor (rl (.M s)).base W.rT₀.base) (rl (.Md s)).base)) sort)
      (exchPadPass rl s W.rT₀ U.rU X.R') :=
  exchPadPass_copy rl s g W.rT₀ hcard hA h_vv hi₀ hi₁ hg U.chi U.mate X.hF₀ X.related hsd X.mulF₀ m' h1 h2 hμ hfm
    (exchPadPass_copy_reading rl s g W.rT₀ W.jY hS W.hb₀ W.hY h_vv W.isoY U.chi U.mate X.reads hsd mulF m' h1 h2 hμ
      hfm)

include hcard hA h_vv hi₀ hi₁ hg hS hsd hk in
/-- **The unit square of the padded passage at the second position**, for a passage `F` passing the unit of the probe
and the full member `1 ⊗ η` of the opened unit `u'` of the base word of `D`. -/
theorem unit (unitF : MoritaDict.Rel (MoritaDict.unitDict Yb) F' (Sh.sh s).S.X.unitP (Sh.sh s).S.X.unitP)
    (u' : Words.real (Fine.letterRead R hV hp P pass) Word.empty ⟶
      Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base)
    (h1u : u' ≫ BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j = (Sh.sh s).S.X.DF.unit)
    (hη : baseHom u' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    (hfmη : Fine.fullMember R hV hp P pass B (baseHom u') =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ Fine.onesCol (Fine.wordTy Y (rl (.D s)).base)) :
    Fine.UnitMember
      (F.framePassage (Fine.wordCar P (.tensor (.tensor (rl (.M s)).base W.rT₀.base) (rl (.Md s)).base)) sort)
      (exchPadPass rl s W.rT₀ U.rU X.R') (exchPadRange rl s g W.rT₀) :=
  exchPadPass_unit rl s g W.rT₀ hcard hA h_vv hi₀ hi₁ hg U.chi U.mate X.hF₀ X.related hsd hk X.unitF₀ u' h1u hη hfmη
    (exchPadPass_unit_reading rl s g W.rT₀ W.jY hS W.hb₀ W.hY h_vv W.isoY U.chi U.mate X.reads hsd hk unitF u' h1u hη
      hfmη)

/-- **The padded passage at the second position is a member of the bank.** -/
theorem mem :
    exchPadPass rl s W.rT₀ U.rU X.R' ∈
      B.mem (.tensor (rl (.D s)).base (.tensor (.tensor (rl (.M s)).base W.rT₀.base) (rl (.Md s)).base))
        (.tensor (.tensor (.tensor (rl (.M s)).base W.rT₀.base) (rl (.Md s)).base) (rl (.D s)).base) :=
  exchPadPass_mem rl s W.rT₀ U.chi U.mate X.reads.1

include hcard hA h_vv hi₀ hi₁ hg hS hsd hk hAp uF in
/-- **The restricted full-frame passage `c^A` at the second position is unitary** (Lemma 15.16). -/
theorem unitary {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (F.Tup sort × Fine.wordTy Y (.tensor (.tensor (rl (.M s)).base W.rT₀.base) (rl (.Md s)).base)) K ℂ}
    (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = exchPadRange rl s g W.rT₀) :
    (Fine.rangePass (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort) (exchPadPass rl s W.rT₀ U.rU X.R') ι)ᴴ *
        Fine.rangePass (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort)
          (exchPadPass rl s W.rT₀ U.rU X.R') ι = 1 ∧
      Fine.rangePass (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort)
          (exchPadPass rl s W.rT₀ U.rU X.R') ι *
        (Fine.rangePass (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort)
          (exchPadPass rl s W.rT₀ U.rU X.R') ι)ᴴ = 1 :=
  exchCarrier_unitary (ExchSite.padRange_idem rl s hcard hA h_vv hi₀ hi₁ hg hS W)
    (X.gram hcard hA h_vv hi₀ hi₁ hg hS hsd hk hAp uF)
    (X.cogram hcard hA h_vv hi₀ hi₁ hg hS hsd hk uF) iso range

include hcard hA h_vv hi₀ hi₁ hg hS hsd hk hAp uF in
/-- **The checkerboard block projections of the restricted full-frame passage at the second position** (Lemma 13.4),
for a passage `F` natural for the product and the unit of the probe, when the product and the unit of the cut `D` are
the restrictions of the opened COPY product and unit of the base word of `D`. -/
theorem blocks (mulF : MoritaDict.Rel (MoritaDict.tens F' F') F' (Sh.sh s).S.X.mulP (Sh.sh s).S.X.mulP)
    (unitF : MoritaDict.Rel (MoritaDict.unitDict Yb) F' (Sh.sh s).S.X.unitP (Sh.sh s).S.X.unitP)
    (m' : Words.real (Fine.letterRead R hV hp P pass) (.tensor (rl (.D s)).base (rl (.D s)).base) ⟶
      Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base)
    (h1 : m' ≫ BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j =
      (BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j ⊗ₘ BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j) ≫
        (Sh.sh s).S.X.DF.mul)
    (h2 : (Sh.sh s).S.X.DF.mul ≫ (rl (.D s)).j = ((rl (.D s)).j ⊗ₘ (rl (.D s)).j) ≫ m')
    (hμ : baseHom m' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    (hfm : Fine.fullMember R hV hp P pass B (baseHom m') =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (coordinateCopy (C := Fine.wordTy Y (rl (.D s)).base))ᴴ)
    (hM : ∀ t, Fine.CarrierMagic ((Fine.wordCar P (rl (.D s)).base).pass t))
    (u' : Words.real (Fine.letterRead R hV hp P pass) Word.empty ⟶
      Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base)
    (h1u : u' ≫ BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j = (Sh.sh s).S.X.DF.unit)
    (hη : baseHom u' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    (hfmη : Fine.fullMember R hV hp P pass B (baseHom u') =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ Fine.onesCol (Fine.wordTy Y (rl (.D s)).base))
    (hrow : ∀ t, Fine.CarrierRowUnit ((Fine.wordCar P (rl (.D s)).base).pass t))
    {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (F.Tup sort × Fine.wordTy Y (.tensor (.tensor (rl (.M s)).base W.rT₀.base) (rl (.Md s)).base)) K ℂ}
    (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = exchPadRange rl s g W.rT₀) :
    CheckerboardBlockProjections (Fine.rangePass (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort)
      (exchPadPass rl s W.rT₀ U.rU X.R') ι) :=
  exchCarrier_blocks (ExchSite.padRange_idem rl s hcard hA h_vv hi₀ hi₁ hg hS W)
    (X.gram hcard hA h_vv hi₀ hi₁ hg hS hsd hk hAp uF)
    (X.cogram hcard hA h_vv hi₀ hi₁ hg hS hsd hk uF)
    (X.copy hcard hA h_vv hi₀ hi₁ hg hS hsd mulF m' h1 h2 hμ hfm)
    (X.unit hcard hA h_vv hi₀ hi₁ hg hS hsd hk unitF u' h1u hη hfmη)
    (X.support hcard hA h_vv hi₀ hi₁ hg hS) hM hrow iso range

include hcard hA h_vv hi₀ hi₁ hg hS hsd hk hAp uF in
/-- **The ordinary passage reduces to the restricted full-frame passage at the second position** (Lemma 15.16, the
padding, in adjoint form): every unitary passage `m` of coordinate spaces whose matrix is the padded square
`P' [padPass χ χ' F] Pᴴ` of `F`, read through the cut `ι'` of the base word of `D` (the comparison of the range of `D`
with the opening), reduces to `c^A` along the adjoint of `J_T = ιᴴ J_w jZ`. -/
theorem frame_reduces
    (ι' : (Sh.sh s).S.X.DF.obj ⟶ Fine.FO R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base))
    (hι : (rl (.D s)).j ≫ (Fine.wordIso R hV hp P pass (rl (.D s)).base).hom = ι')
    (iso' : ι' ≫ BimCat.adj ι' = 𝟙 _)
    (range' : BimCat.adj ι' ≫ ι' =
      unitLeft (Sh.sh s).S.G.p (Fine.FO R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base)))
    (pF : UnitCommutes (Sh.sh s).S.G.p
      (Fine.FO R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base)))
    {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (F.Tup sort × Fine.wordTy Y (.tensor (.tensor (rl (.M s)).base W.rT₀.base) (rl (.Md s)).base)) K ℂ}
    (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = exchPadRange rl s g W.rT₀)
    (m : SymPlGH.Evaluation.Odd.Structure.Passage SymPlGH.Evaluation.Frames.Coord.dagger
      (⟨Fine.wordTy Y (rl (.D s)).base⟩ : SymPlGH.Evaluation.Frames.Coord)
      (⟨((Sh.read (.M s) ⊗ Yb) ⊗ Sh.read (.Md s)).bim.ι⟩ : SymPlGH.Evaluation.Frames.Coord))
    (hm : SymPlGH.Evaluation.Frames.Coord.mat m.map =
      Fine.presentCutRight R hV hp (Fine.wordCar P (rl (.D s)).base) ((Sh.read (.M s) ⊗ Yb) ⊗ Sh.read (.Md s))
          (pass (rl (.D s)).base) ι' *
        Fine.balMat (show (Sh.sh s).S.X.DF.obj ⊗ ((Sh.read (.M s) ⊗ Yb) ⊗ Sh.read (.Md s)) ⟶
            ((Sh.read (.M s) ⊗ Yb) ⊗ Sh.read (.Md s)) ⊗ (Sh.sh s).S.X.DF.obj from
          Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
            (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) F') *
        (Fine.presentCut R hV hp (Fine.wordCar P (rl (.D s)).base) ((Sh.read (.M s) ⊗ Yb) ⊗ Sh.read (.Md s))
          (pass (rl (.D s)).base) ι')ᴴ) :
    Detectors.CarrierReduces m.map
      (Detectors.matPassage (Fine.rangePass (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort)
          (exchPadPass rl s W.rT₀ U.rU X.R') ι)
        (X.unitary hcard hA h_vv hi₀ hi₁ hg hS hsd hk hAp uF iso range)).map
      (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint
        (SymPlGH.Evaluation.Frames.Coord.ofMat (X := ⟨((Sh.read (.M s) ⊗ Yb) ⊗ Sh.read (.Md s)).bim.ι⟩) (Y := ⟨K⟩)
          (ιᴴ * (Fine.wordFrameIncl R hV hp P pass (.tensor (.tensor (rl (.M s)).base W.rT₀.base) (rl (.Md s)).base) *
            BimCat.mat (((rl (.M s)).j ⊗ₘ W.jY) ⊗ₘ (rl (.Md s)).j))))) := by
  have hZ : unitLeft (Sh.sh s).S.G.p ((Sh.read (.M s) ⊗ Yb) ⊗ Sh.read (.Md s)) = 𝟙 _ := by
    rw [← unitLeft_whiskerRight, ← unitLeft_whiskerRight]
    change (unitLeft (Sh.sh s).S.G.p (Sh.sh s).S.A.M ▷ Yb) ▷ (Sh.sh s).S.A.Md = _
    rw [(Sh.sh s).S.M_supp, id_whiskerRight, id_whiskerRight]
    rfl
  exact exchPadPass_reduce (u := (rl (.D s)).base)
    (w := .tensor (.tensor (rl (.M s)).base W.rT₀.base) (rl (.Md s)).base) (rl (.D s)).j
    (((rl (.M s)).j ⊗ₘ W.jY) ⊗ₘ (rl (.Md s)).j)
    (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
      (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) F')
    (exchPadPass_reads rl s W.rT₀ W.jY U.chi U.mate X.reads)
    (exchPadRange_reads rl s g W.rT₀ W.jY hS W.hb₀ W.hY) (rl (.D s)).iso
    (tensor_isometry BimCat.bimMonoidalDagger (tensor_isometry BimCat.bimMonoidalDagger (rl (.M s)).iso W.isoY)
      (rl (.Md s)).iso) range ι' hι
    (Fine.presentCut_unitary R hV hp (Fine.wordCar P (rl (.D s)).base) _ (pass (rl (.D s)).base) ι' iso' range' pF
      hZ).1
    (X.unitary hcard hA h_vv hi₀ hi₁ hg hS hsd hk hAp uF iso range) m hm

end ExchPass

end SymPlGH.Evaluation.Odd.Record
