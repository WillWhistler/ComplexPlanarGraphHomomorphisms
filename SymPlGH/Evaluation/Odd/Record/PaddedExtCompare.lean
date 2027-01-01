module

public import SymPlGH.Evaluation.Odd.Record.PaddedExtReduces
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentReads
public import SymPlGH.Evaluation.Odd.Detectors.PaddingCompare
public import SymPlGH.Evaluation.Odd.Detectors.PowerMates
public import SymPlGH.Evaluation.Odd.Fine.PaddedFamLetterReads
public import SymPlGH.Decision.Spaces.Pair.RangeIsometry
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# Two passages of a probe through one word compared at the full frame (Section 15)

Lemma 15.16 (two actual eligible passages of one fine probe through an object `Y` with a common nonzero
transparent state of `Y` agree on every full total-zero word of the probe; at the cut `p` both give, the second
inverted, actual ordinary passages `D ⊗ pY → pY ⊗ D`, which therefore agree on every total-zero word on `D`), on the
words of shores on one wire with the letters of the actual orthogonal projections (Section 15), read at the full
frame.

* `Detectors.CarrierReduces.passes_literally`, `Detectors.CarrierReduces.passes_literally_adj`: if a passage reduced
  from a unitary passage along `J` passes a vector literally, the larger passage passes its image under `J^*`
  literally; `Detectors.mulVec_ne_zero_of_isometry`, `Detectors.exists_coord_isometry`,
  `Detectors.compress_ofMat_eq`: isometries keep nonzero vectors, coordinate projections split, and compressions by a
  coordinate projection compare through their matrices;
* `ReadWords.extRangeLetter`, `ReadWords.rangeActual_ext`: the range letters of the words with the projection letters,
  and the range-actuality of their supported actual maps;
* `Shores.extPadding_commonState`: **a common literal state of the restricted full-frame passages** `c^A` of all the
  passages of the probe through a word that pass a given nonzero state literally (the host flip of the padding,
  `PaddingData.hostFlip_of_transparent`, carried to the frame by the reduction);
* `Shores.extPadding_compress_eq`: **two passages of the probe through a word whose restricted full-frame passages
  have equal compressions by a vacuum `Q` have equal compressions to every sub-object of the probe read as `Q`**
  (`PaddingPresentations.restrict_square_eq` with the readings of the descended cut of `Q`);
* `Shores.extPadding_compare`: **(Section 15) at the frame**: two actual passages of the probe
  through a word, natural for
  the product and the unit of the probe and passing a nonzero state literally, have equal compressions to every
  sub-object read as `Q`, given the comparison of their restricted full-frame passages on `Q` (Lemma 15.16 at the
  frame, supplied by the palette of the chains).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

namespace SymPlGH.Evaluation.Odd.Detectors

/-- **A reduced passage passing a vector literally**: if the passage `m'` is the reduction of the unitary passage `m`
along `J` and passes `y'` literally, then `m` passes `J^* y'` literally. -/
theorem CarrierReduces.passes_literally {Xo Z K : Coord} {m' : Passage Coord.dagger Xo K}
    {m : Passage Coord.dagger Xo Z} {J : Z ⟶ K} (h : CarrierReduces m'.map m.map J) {y' : K.ι → ℂ}
    (hy : ∀ v, Coord.mat m'.map *ᵥ vtens v y' = vtens y' v) (v : Xo.ι → ℂ) :
    Coord.mat m.map *ᵥ vtens v ((Coord.mat J)ᴴ *ᵥ y') = vtens ((Coord.mat J)ᴴ *ᵥ y') v := by
  have hm : Coord.mat m'.map * ((1 : Matrix Xo.ι Xo.ι ℂ) ⊗ₖ Coord.mat J) =
      (Coord.mat J ⊗ₖ (1 : Matrix Xo.ι Xo.ι ℂ)) * Coord.mat m.map := by
    have e := congrArg Coord.mat (show (Xo ◁ J) ≫ m'.map = m.map ≫ (J ▷ Xo) from h)
    simpa only [Coord.mat_comp, Coord.mat_whiskerLeft, Coord.mat_whiskerRight] using e
  have u1 : (Coord.mat m'.map)ᴴ * Coord.mat m'.map = 1 := by
    have e := congrArg Coord.mat m'.unitary_left
    rwa [Coord.mat_comp, mat_dagger_adjoint, Coord.mat_id] at e
  have u2 : Coord.mat m.map * (Coord.mat m.map)ᴴ = 1 := by
    have e := congrArg Coord.mat m.unitary_right
    rwa [Coord.mat_comp, mat_dagger_adjoint, Coord.mat_id] at e
  have hmH : ((1 : Matrix Xo.ι Xo.ι ℂ) ⊗ₖ (Coord.mat J)ᴴ) * (Coord.mat m'.map)ᴴ =
      (Coord.mat m.map)ᴴ * ((Coord.mat J)ᴴ ⊗ₖ (1 : Matrix Xo.ι Xo.ι ℂ)) := by
    have e := congrArg Matrix.conjTranspose hm
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker (1 : Matrix Xo.ι Xo.ι ℂ) (Coord.mat J),
      Matrix.conjTranspose_kronecker (Coord.mat J) (1 : Matrix Xo.ι Xo.ι ℂ), Matrix.conjTranspose_one] at e
    exact e
  have hinv : (Coord.mat m'.map)ᴴ *ᵥ vtens y' v = vtens v y' := by
    rw [← hy v, Matrix.mulVec_mulVec, u1, Matrix.one_mulVec]
  have step : (Coord.mat m.map)ᴴ *ᵥ vtens ((Coord.mat J)ᴴ *ᵥ y') v = vtens v ((Coord.mat J)ᴴ *ᵥ y') := by
    have e : (((1 : Matrix Xo.ι Xo.ι ℂ) ⊗ₖ (Coord.mat J)ᴴ) * (Coord.mat m'.map)ᴴ) *ᵥ vtens y' v =
        ((Coord.mat m.map)ᴴ * ((Coord.mat J)ᴴ ⊗ₖ (1 : Matrix Xo.ι Xo.ι ℂ))) *ᵥ vtens y' v := by rw [hmH]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinv,
      kronecker_mulVec_vtens (1 : Matrix Xo.ι Xo.ι ℂ) (Coord.mat J)ᴴ v y',
      kronecker_mulVec_vtens (Coord.mat J)ᴴ (1 : Matrix Xo.ι Xo.ι ℂ) y' v, Matrix.one_mulVec] at e
    exact e.symm
  calc Coord.mat m.map *ᵥ vtens v ((Coord.mat J)ᴴ *ᵥ y')
      = Coord.mat m.map *ᵥ ((Coord.mat m.map)ᴴ *ᵥ vtens ((Coord.mat J)ᴴ *ᵥ y') v) := by rw [step]
    _ = vtens ((Coord.mat J)ᴴ *ᵥ y') v := by rw [Matrix.mulVec_mulVec, u2, Matrix.one_mulVec]

/-- The same along the adjoint of a coordinate map: the larger passage passes `N y'` literally. -/
theorem CarrierReduces.passes_literally_adj {Xo Z K : Coord} {m' : Passage Coord.dagger Xo K}
    {m : Passage Coord.dagger Xo Z} {N : Matrix Z.ι K.ι ℂ}
    (h : CarrierReduces m'.map m.map (Coord.dagger.adjoint (Coord.ofMat N))) {y' : K.ι → ℂ}
    (hy : ∀ v, Coord.mat m'.map *ᵥ vtens v y' = vtens y' v) (v : Xo.ι → ℂ) :
    Coord.mat m.map *ᵥ vtens v (N *ᵥ y') = vtens (N *ᵥ y') v := by
  have e := h.passes_literally hy v
  rwa [mat_dagger_adjoint, Coord.mat_ofMat, Matrix.conjTranspose_conjTranspose] at e

/-- An isometry keeps nonzero vectors nonzero. -/
theorem mulVec_ne_zero_of_isometry {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {N : Matrix I J ℂ}
    (hN : Nᴴ * N = 1) {y : J → ℂ} (hy : y ≠ 0) : N *ᵥ y ≠ 0 := by
  intro h0
  apply hy
  rw [← Matrix.one_mulVec y, ← hN, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

/-- **A coordinate projection is the range projection of a coordinate isometry.** -/
theorem exists_coord_isometry {X : Coord} (Q : Matrix X.ι X.ι ℂ) (hQh : Qᴴ = Q) (hQi : Q * Q = Q) :
    ∃ (Xo : Coord) (u : Xo ⟶ X), u ≫ Coord.dagger.adjoint u = 𝟙 Xo ∧
      Coord.dagger.adjoint u ≫ u = Coord.ofMat Q := by
  obtain ⟨r', v, hv1, hv2⟩ := SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection Q hQh hQi
  refine ⟨⟨Fin r'⟩, Coord.ofMat v, coord_ofMat_iso hv1, Coord.hom_ext ?_⟩
  rw [Coord.mat_comp, mat_dagger_adjoint, Coord.mat_ofMat, Coord.mat_ofMat]
  exact hv2

/-- The compressions of two squares by a coordinate projection agree when their matrices do. -/
theorem compress_ofMat_eq {Xo Z : Coord} (Q : Matrix Xo.ι Xo.ι ℂ) (m₁ m₂ : Xo ⊗ Z ⟶ Z ⊗ Xo)
    (h : ((1 : Matrix Z.ι Z.ι ℂ) ⊗ₖ Q) * Coord.mat m₁ * (Q ⊗ₖ (1 : Matrix Z.ι Z.ι ℂ)) =
      ((1 : Matrix Z.ι Z.ι ℂ) ⊗ₖ Q) * Coord.mat m₂ * (Q ⊗ₖ (1 : Matrix Z.ι Z.ι ℂ))) :
    (Coord.ofMat Q ▷ Z) ≫ m₁ ≫ (Z ◁ Coord.ofMat Q) = (Coord.ofMat Q ▷ Z) ≫ m₂ ≫ (Z ◁ Coord.ofMat Q) := by
  apply Coord.hom_ext
  simp only [Coord.mat_comp, Coord.mat_whiskerLeft, Coord.mat_whiskerRight, Coord.mat_ofMat]
  exact h

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

section ExtRange

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L₀ : Type} {read₀ : L₀ → BimCat F}
  {act₀ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := F)))} {Lx : Type} {B : Lx → BimCat F}

/-- **The range letters of the words with the projection letters** (Section 15): the range letters of the letters, and
the inclusion of the range of each projection letter into its base word. -/
def extRangeLetter (rl : ∀ a, RangeLetterData act₀ (B a)) : ∀ a, RangeLetterData act₀ (extRead act₀ B a) :=
  fun a => ⟨Sum.elim (fun a => (rl a).base) ProjLetter.base a, jSum (fun a => (rl a).j) projJ a,
    jSum_iso (fun a => (rl a).iso) projJ_iso a, jSum_proj (fun a => (rl a).proj) projJ_proj a⟩

/-- **A supported actual map of the words with the projection letters is range-actual** between the ranges of its
words. -/
theorem rangeActual_ext {rl : ∀ a, RangeLetterData act₀ (B a)} {w w' : Word (Lx ⊕ ProjLetter act₀)}
    {f : @Quiver.Hom (Words (extRead act₀ B)) _ w w'}
    (h : f ∈ (extAct B (fun a => (rl a).base) (fun a => (rl a).j) (fun a => (rl a).iso)
      (fun a => (rl a).proj)).actual) :
    Record.RangeActual act₀ (Record.wordRange (extRead act₀ B) (extRangeLetter rl) w)
      (Record.wordRange (extRead act₀ B) (extRangeLetter rl) w') f.hom :=
  Record.rangeActual_of_rangeLetterAct (B := extRead act₀ B) (rl := extRangeLetter rl) h

end ExtRange

end SymPlGH.Evaluation.Odd.Chains.ReadWords

namespace SymPlGH.Evaluation.Odd.Record

open ReadWords

section FrameCompare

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
  (hsd : (Sh.sh s).S.A.SnakeDual) {A : Words (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read)}
  (rT : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B)
    (Words.real (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read) A))
  {ι' : (Sh.sh s).S.X.DF.obj ⟶ Fine.FO R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base)}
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
  (h_vv : V * Vᴴ = 1) {K : Type} [Fintype K] [DecidableEq K]
  {ιE : Matrix (F.Tup sort × Fine.wordTy Y (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))).base) K ℂ}
  (isoE : ιEᴴ * ιE = 1)
  (rangeE : ιE * ιEᴴ = padRangeMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))))

include ha hunit hι iso range pF in
/-- **A common literal state of the restricted full-frame passages** (Lemma 15.16 at the frame: a common nonzero
transparent state): for a nonzero state `y` of the word `A`, one nonzero vector `y_K` of the range of `E_T` is passed
literally by the restricted full-frame padded passage `c^A` of every unitary range-actual passage of the probe through
`A` that passes `y` literally: `y_K = J_T y⁺ u₀`, with `y⁺ u₀` the padding of `y` at the padded unit `u₀` of the pads
(`PaddingData.hostFlip_of_transparent`, `wordPadding_flipUnit_of_pass`, `wordPadding_padMap_ne_zero`), carried to the
frame by the reduction (`CarrierReduces.passes_literally`). -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadding_commonState
    (yA : 𝟙_ (Words (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read)) ⟶ A) (hy : yA ≠ 0) :
    ∃ yK : K → ℂ, yK ≠ 0 ∧
      ∀ (cP : Passage (ReadWords.dagger (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read)
          BimCat.bimMonoidalDagger) (Word.letter (Sum.inl (.P s))) A)
        (hr : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.P s)) rT)
          (rangeTensor _ rT (rl (.P s))) cP.map.hom)
        (ur : cP.map.hom ≫ BimCat.bimMonoidalDagger.adjoint cP.map.hom = 𝟙 _ ∧
          BimCat.bimMonoidalDagger.adjoint cP.map.hom ≫ cP.map.hom = 𝟙 _),
        cP.Transparent yA → ∀ v,
          Coord.mat (Detectors.matPassage (Fine.rangePass (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort)
              (padPassMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s))
                (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
                  (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) cP.map.hom)) ιE)
            (padPass_restrict_unitary _ _ (Sh.rangeActual_padPass rl s ha hunit rT hr) hcard hA h_vv
              (Sh.padPass_unitary s hsd ur) (Sh.padRange_left rl s hk hAp rT) (Sh.padRange_right rl s hk hsd rT) isoE
              rangeE)).map *ᵥ Detectors.vtens v yK = Detectors.vtens yK v := by
  have hne := Fine.wordPadding_padMap_ne_zero R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base) ι'
    (read := extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read) (m := Sum.inl (.M s)) (h := Sum.inl (.Md s))
    (x := Sum.inl (.P s)) (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary (Chains.evMate (Sh.sh s).S.X.chiL)
    (Chains.evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF (Sh.sh s).S.M_supp
    (Chains.unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.extEA (Fine.pairOpenedAct R hV hp P pass B) s).whiskerLeft_injective
      (Sh.extEA_evNorm (Fine.pairOpenedAct R hV hp P pass B) s) e)
    (fun e => (Sh.extEA (Fine.pairOpenedAct R hV hp P pass B) s).whiskerRight_md_injective
      (Sh.extEA_evNorm (Fine.pairOpenedAct R hV hp P pass B) s) e)
    (Sh.sh s).S.A.unit (Sh.sh s).S.A.ev (Sh.sh s).S.hs yA hy
  refine ⟨_, Detectors.mulVec_ne_zero_of_isometry
    (restrictFrame_isometry (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) rangeE) hne,
    fun cP hr ur transparent v => ?_⟩
  have hred := Sh.extPadding_reduces rl s ha hunit hsd rT cP hr ι' hι iso range pF hk hAp hcard hA h_vv ur isoE
    rangeE
  have hflip := Detectors.PaddingData.hostFlip_of_transparent
      (Sh.extPadding R hV hp (Fine.pairOpenedAct R hV hp P pass B) (Fine.wordCar P (rl (.D s)).base)
        (pass (rl (.D s)).base) s ι' iso range pF hsd).toPaddingData cP yA _ transparent
      (Fine.wordPadding_flipUnit_of_pass R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base) ι'
        (read := extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read) (m := Sum.inl (.M s))
        (h := Sum.inl (.Md s)) (x := Sum.inl (.P s)) (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary
        (Chains.evMate (Sh.sh s).S.X.chiL) (Chains.evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF
        (Sh.sh s).S.M_supp (Chains.unitRight_Md hsd (Sh.sh s).S.M_supp)
        (fun e => (Sh.extEA (Fine.pairOpenedAct R hV hp P pass B) s).whiskerLeft_injective
          (Sh.extEA_evNorm (Fine.pairOpenedAct R hV hp P pass B) s) e)
        (fun e => (Sh.extEA (Fine.pairOpenedAct R hV hp P pass B) s).whiskerRight_md_injective
          (Sh.extEA_evNorm (Fine.pairOpenedAct R hV hp P pass B) s) e)
        (Sh.sh s).S.A.unit (Chains.unit_pass_chiL (Sh.sh s).S.X hsd (Sh.sh s).S.he) (Sh.sh s).S.G.p_idem)
  exact Detectors.CarrierReduces.passes_literally_adj hred (fun x => hflip x) v

set_option maxHeartbeats 800000 in
include ha hunit hι iso range pF in
/-- **Two passages of the probe through a word compared at the full frame** (Section 15): if the restricted
full-frame padded passages `c^A` of two unitary range-actual passages `F₁`, `F₂` of the probe through `A` have equal
compressions `(1 ⊗ Q) c^A (Q ⊗ 1)` by a projection `Q` of the cut, then the compressions `(ι ⊗ 1) Fᵢ (1 ⊗ ι^*)` to
every isometric sub-object `ι` of the probe whose range projection is the descent of the cut of `Q` are equal
(`PaddingPresentations.restrict_square_eq` with the readings `Shores.extPadding_readsL`, `Shores.extPadding_readsR`
and the reductions `Shores.extPadding_reduces`). -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadding_compress_eq
    (cP₁ cP₂ : Passage (ReadWords.dagger (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read)
      BimCat.bimMonoidalDagger) (Word.letter (Sum.inl (.P s))) A)
    (hr₁ : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.P s)) rT)
      (rangeTensor _ rT (rl (.P s))) cP₁.map.hom)
    (hr₂ : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.P s)) rT)
      (rangeTensor _ rT (rl (.P s))) cP₂.map.hom)
    (ur₁ : cP₁.map.hom ≫ BimCat.bimMonoidalDagger.adjoint cP₁.map.hom = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint cP₁.map.hom ≫ cP₁.map.hom = 𝟙 _)
    (ur₂ : cP₂.map.hom ≫ BimCat.bimMonoidalDagger.adjoint cP₂.map.hom = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint cP₂.map.hom ≫ cP₂.map.hom = 𝟙 _)
    {Xs : Words (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read)}
    (ιX : Xs ⟶ Word.letter (Sum.inl (.P s)))
    (isoX : ιX ≫ (ReadWords.dagger (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read)
      BimCat.bimMonoidalDagger).adjoint ιX = 𝟙 Xs)
    {Q : Matrix (Fine.wordTy Y (rl (.D s)).base) (Fine.wordTy Y (rl (.D s)).base) ℂ}
    (hQ : CodeFamily.Carrier.Hom (Fine.wordCar P (rl (.D s)).base) (Fine.wordCar P (rl (.D s)).base) Q)
    (hQh : Qᴴ = Q) (hQi : Q * Q = Q)
    (hg : (Sh.sh s).S.X.HostComm (Fine.carrierCut R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base) ι'
      hQ))
    (hE : (ReadWords.dagger (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read)
        BimCat.bimMonoidalDagger).adjoint ιX ≫ ιX =
      (InducedCategory.homMk ((Sh.sh s).S.X.descend (Fine.carrierCut R hV hp (Fine.wordCar P (rl (.D s)).base)
        (pass (rl (.D s)).base) ι' hQ)) : @Quiver.Hom (Words (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read))
          _ (Word.letter (Sum.inl (.P s))) (Word.letter (Sum.inl (.P s)))))
    (hm : ((1 : Matrix K K ℂ) ⊗ₖ Q) *
        Coord.mat (Detectors.matPassage (Fine.rangePass (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort)
            (padPassMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s))
              (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
                (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) cP₁.map.hom)) ιE)
          (padPass_restrict_unitary _ _ (Sh.rangeActual_padPass rl s ha hunit rT hr₁) hcard hA h_vv
            (Sh.padPass_unitary s hsd ur₁) (Sh.padRange_left rl s hk hAp rT) (Sh.padRange_right rl s hk hsd rT) isoE
            rangeE)).map * (Q ⊗ₖ (1 : Matrix K K ℂ)) =
      ((1 : Matrix K K ℂ) ⊗ₖ Q) *
        Coord.mat (Detectors.matPassage (Fine.rangePass (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort)
            (padPassMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s))
              (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
                (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) cP₂.map.hom)) ιE)
          (padPass_restrict_unitary _ _ (Sh.rangeActual_padPass rl s ha hunit rT hr₂) hcard hA h_vv
            (Sh.padPass_unitary s hsd ur₂) (Sh.padRange_left rl s hk hAp rT) (Sh.padRange_right rl s hk hsd rT) isoE
            rangeE)).map * (Q ⊗ₖ (1 : Matrix K K ℂ))) :
    (ιX ▷ A) ≫ cP₁.map ≫ (A ◁ (ReadWords.dagger (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read)
        BimCat.bimMonoidalDagger).adjoint ιX) =
      (ιX ▷ A) ≫ cP₂.map ≫ (A ◁ (ReadWords.dagger (extRead (Fine.pairOpenedAct R hV hp P pass B) Sh.read)
        BimCat.bimMonoidalDagger).adjoint ιX) := by
  obtain ⟨Xo, u, uiso, hu⟩ := Detectors.exists_coord_isometry
    (X := (Sh.extPadding R hV hp (Fine.pairOpenedAct R hV hp P pass B) (Fine.wordCar P (rl (.D s)).base)
      (pass (rl (.D s)).base) s ι' iso range pF hsd).Xo) Q hQh hQi
  refine Detectors.PaddingPresentations.restrict_square_eq
    (Sh.extPadding R hV hp (Fine.pairOpenedAct R hV hp P pass B) (Fine.wordCar P (rl (.D s)).base)
      (pass (rl (.D s)).base) s ι' iso range pF hsd) ιX isoX u uiso
    (fun A' => by
      rw [hE, hu]
      exact Sh.extPadding_readsL R hV hp (Fine.pairOpenedAct R hV hp P pass B) (Fine.wordCar P (rl (.D s)).base)
        (pass (rl (.D s)).base) s ι' iso range pF hsd hQ hg A')
    (fun A' => by
      rw [hE, hu]
      exact Sh.extPadding_readsR R hV hp (Fine.pairOpenedAct R hV hp P pass B) (Fine.wordCar P (rl (.D s)).base)
        (pass (rl (.D s)).base) s ι' iso range pF hsd hQ hg A')
    cP₁.map cP₂.map _
    (Detectors.coord_adjoint_coiso (Detectors.coord_ofMat_iso
      (restrictFrame_isometry (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) rangeE)))
    _ _ (Sh.extPadding_reduces rl s ha hunit hsd rT cP₁ hr₁ ι' hι iso range pF hk hAp hcard hA h_vv ur₁ isoE rangeE)
    (Sh.extPadding_reduces rl s ha hunit hsd rT cP₂ hr₂ ι' hι iso range pF hk hAp hcard hA h_vv ur₂ isoE rangeE) ?_
  rw [hu]
  exact Detectors.compress_ofMat_eq _ _ _ hm

open scoped Notation.ActF_EActF_etc
set_option hygiene false in
local notation "CA " F:max hF:max ur:max isoE:max rangeE:max =>
  Detectors.matPassage (Fine.rangePass (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort)
      (padPassMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) (WR)) (rl (.Md s))) (rl (.D s))
        (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
          (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) F)) _)
    (padPass_restrict_unitary _ _ (Sh.rangeActual_padPass rl s ha hunit (WR) hF) hcard hA h_vv
      (Sh.padPass_unitary s hsd ur) (Sh.padRange_left rl s hk hAp (WR)) (Sh.padRange_right rl s hk hsd (WR)) isoE
      rangeE)

include ha hunit hι iso range pF in
/-- **Two passages of the probe through a word with projection letters compared at the full frame** (Section 15):
for two actual passages `F₁`, `F₂` of the probe of the shore `s` through a word `A`, natural for the product and the
unit of the probe and passing a nonzero state `y` of `A` literally, if the compressions `(1 ⊗ Q) c^A (Q ⊗ 1)` of the
restricted full-frame passages of any two such passages with a common nonzero literal state agree (`agree`, the
comparison Lemma 15.16 at the frame), then the compressions `(ι ⊗ 1) Fᵢ (1 ⊗ ι^*)` to every isometric sub-object `ι` of
the probe whose range projection is the descent of the cut of `Q` agree. The range of `A` is the range of its word
(`Record.wordRange`, `ReadWords.rangeActual_ext`), the common literal state comes from
`Shores.extPadding_commonState`, and the comparison from `Shores.extPadding_compress_eq`. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadding_compare
    (cP₁ cP₂ : Passage (ReadWords.dagger (extRead (ActF) Sh.read) BimCat.bimMonoidalDagger)
      (Word.letter (Sum.inl (.P s))) A)
    (hA₁ : cP₁.map ∈ (EActF).actual) (hA₂ : cP₂.map ∈ (EActF).actual)
    (hmul₁ : MoritaDict.Rel (MoritaDict.tens cP₁.map cP₁.map) cP₁.map (PrF).mul (PrF).mul)
    (hunit₁ : MoritaDict.Rel (MoritaDict.unitDict A) cP₁.map (PrF).unit (PrF).unit)
    (hmul₂ : MoritaDict.Rel (MoritaDict.tens cP₂.map cP₂.map) cP₂.map (PrF).mul (PrF).mul)
    (hunit₂ : MoritaDict.Rel (MoritaDict.unitDict A) cP₂.map (PrF).unit (PrF).unit)
    (yA : 𝟙_ (Words (extRead (ActF) Sh.read)) ⟶ A) (hy : yA ≠ 0) (tr₁ : cP₁.Transparent yA)
    (tr₂ : cP₂.Transparent yA)
    {Xs : Words (extRead (ActF) Sh.read)} (ιX : Xs ⟶ Word.letter (Sum.inl (.P s)))
    (isoX : ιX ≫ (ReadWords.dagger (extRead (ActF) Sh.read) BimCat.bimMonoidalDagger).adjoint ιX = 𝟙 Xs)
    {Q : Matrix (Fine.wordTy Y (rl (.D s)).base) (Fine.wordTy Y (rl (.D s)).base) ℂ}
    (hQ : CodeFamily.Carrier.Hom (Fine.wordCar P (rl (.D s)).base) (Fine.wordCar P (rl (.D s)).base) Q)
    (hQh : Qᴴ = Q) (hQi : Q * Q = Q)
    (hg : (Sh.sh s).S.X.HostComm (Fine.carrierCut R hV hp (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base) ι'
      hQ))
    (hE : (ReadWords.dagger (extRead (ActF) Sh.read) BimCat.bimMonoidalDagger).adjoint ιX ≫ ιX =
      (InducedCategory.homMk ((Sh.sh s).S.X.descend (Fine.carrierCut R hV hp (Fine.wordCar P (rl (.D s)).base)
        (pass (rl (.D s)).base) ι' hQ)) : @Quiver.Hom (Words (extRead (ActF) Sh.read))
          _ (Word.letter (Sum.inl (.P s))) (Word.letter (Sum.inl (.P s)))))
    (agree : ∀ {K : Type} [Fintype K] [DecidableEq K]
      {ιE : Matrix (F.Tup sort × Fine.wordTy Y (rangeTensor _ (rangeTensor _ (rl (.M s)) (WR)) (rl (.Md s))).base) K ℂ}
      (isoE : ιEᴴ * ιE = 1)
      (rangeE : ιE * ιEᴴ = padRangeMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) (WR)) (rl (.Md s))))
      (F₁ F₂ : Sh.read (.P s) ⊗ Words.real (extRead (ActF) Sh.read) A ⟶
        Words.real (extRead (ActF) Sh.read) A ⊗ Sh.read (.P s))
      (hF₁ : RangeActual (ActF) (rangeTensor _ (rl (.P s)) (WR)) (rangeTensor _ (WR) (rl (.P s))) F₁)
      (hF₂ : RangeActual (ActF) (rangeTensor _ (rl (.P s)) (WR)) (rangeTensor _ (WR) (rl (.P s))) F₂)
      (ur₁ : F₁ ≫ BimCat.bimMonoidalDagger.adjoint F₁ = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint F₁ ≫ F₁ = 𝟙 _)
      (ur₂ : F₂ ≫ BimCat.bimMonoidalDagger.adjoint F₂ = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint F₂ ≫ F₂ = 𝟙 _),
      MoritaDict.Rel (MoritaDict.tens F₁ F₁) F₁ (Sh.sh s).S.X.mulP (Sh.sh s).S.X.mulP →
      MoritaDict.Rel (MoritaDict.unitDict (Words.real (extRead (ActF) Sh.read) A)) F₁ (Sh.sh s).S.X.unitP
        (Sh.sh s).S.X.unitP →
      MoritaDict.Rel (MoritaDict.tens F₂ F₂) F₂ (Sh.sh s).S.X.mulP (Sh.sh s).S.X.mulP →
      MoritaDict.Rel (MoritaDict.unitDict (Words.real (extRead (ActF) Sh.read) A)) F₂ (Sh.sh s).S.X.unitP
        (Sh.sh s).S.X.unitP →
      ∀ yK : K → ℂ, yK ≠ 0 →
      (∀ v, Coord.mat (CA F₁ hF₁ ur₁ isoE rangeE).map *ᵥ Detectors.vtens v yK = Detectors.vtens yK v) →
      (∀ v, Coord.mat (CA F₂ hF₂ ur₂ isoE rangeE).map *ᵥ Detectors.vtens v yK = Detectors.vtens yK v) →
      ((1 : Matrix K K ℂ) ⊗ₖ Q) * Coord.mat (CA F₁ hF₁ ur₁ isoE rangeE).map * (Q ⊗ₖ (1 : Matrix K K ℂ)) =
        ((1 : Matrix K K ℂ) ⊗ₖ Q) * Coord.mat (CA F₂ hF₂ ur₂ isoE rangeE).map * (Q ⊗ₖ (1 : Matrix K K ℂ))) :
    (ιX ▷ A) ≫ cP₁.map ≫ (A ◁ (ReadWords.dagger (extRead (ActF) Sh.read) BimCat.bimMonoidalDagger).adjoint ιX) =
      (ιX ▷ A) ≫ cP₂.map ≫ (A ◁ (ReadWords.dagger (extRead (ActF) Sh.read) BimCat.bimMonoidalDagger).adjoint ιX) := by
  have hr₁ : RangeActual (ActF) (rangeTensor _ (rl (.P s)) (WR)) (rangeTensor _ (WR) (rl (.P s))) cP₁.map.hom :=
    ReadWords.rangeActual_ext (rl := rl) hA₁
  have hr₂ : RangeActual (ActF) (rangeTensor _ (rl (.P s)) (WR)) (rangeTensor _ (WR) (rl (.P s))) cP₂.map.hom :=
    ReadWords.rangeActual_ext (rl := rl) hA₂
  have ur₁ : cP₁.map.hom ≫ BimCat.bimMonoidalDagger.adjoint cP₁.map.hom = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint cP₁.map.hom ≫ cP₁.map.hom = 𝟙 _ :=
    ⟨congrArg InducedCategory.Hom.hom cP₁.unitary_left, congrArg InducedCategory.Hom.hom cP₁.unitary_right⟩
  have ur₂ : cP₂.map.hom ≫ BimCat.bimMonoidalDagger.adjoint cP₂.map.hom = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint cP₂.map.hom ≫ cP₂.map.hom = 𝟙 _ :=
    ⟨congrArg InducedCategory.Hom.hom cP₂.unitary_left, congrArg InducedCategory.Hom.hom cP₂.unitary_right⟩
  rw [Sh.frobeniusInl_mul (ActF) s] at hmul₁ hmul₂
  rw [Sh.frobeniusInl_unit (ActF) s] at hunit₁ hunit₂
  obtain ⟨k, ιE, isoE, rangeE⟩ := SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection
    (padRangeMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) (WR)) (rl (.Md s))))
    (padRangeMember_conjTranspose hcard hA h_vv) (padRangeMember_mul_self hcard hA h_vv)
  obtain ⟨yK, hyK, hpass⟩ := Sh.extPadding_commonState rl s ha hunit hsd (WR) hι iso range pF hk hAp hcard hA h_vv
    isoE rangeE yA hy
  exact Sh.extPadding_compress_eq rl s ha hunit hsd (WR) hι iso range pF hk hAp hcard hA h_vv isoE rangeE cP₁ cP₂ hr₁
    hr₂ ur₁ ur₂ ιX isoX hQ hQh hQi hg hE
    (agree isoE rangeE cP₁.map.hom cP₂.map.hom hr₁ hr₂ ur₁ ur₂ (congrArg InducedCategory.Hom.hom hmul₁)
      (congrArg InducedCategory.Hom.hom hunit₁) (congrArg InducedCategory.Hom.hom hmul₂)
      (congrArg InducedCategory.Hom.hom hunit₂) yK hyK (hpass cP₁ hr₁ ur₁ tr₁) (hpass cP₂ hr₂ ur₂ tr₂))

end FrameCompare

end SymPlGH.Evaluation.Odd.Record
