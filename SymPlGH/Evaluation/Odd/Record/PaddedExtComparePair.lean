module

public import SymPlGH.Evaluation.Odd.Record.PaddedExtCompare
public import SymPlGH.Evaluation.Odd.Detectors.PaddingReads
public import SymPlGH.Evaluation.Odd.Fine.PaddedFamReads
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# Two passages of a probe compared on the square of the probe at the full frame (Lemma 15.16 on `P²`)

Lemma 15.16 (two actual eligible passages of one fine probe through an object `Y` with a common nonzero
transparent state of `Y` agree on every full total-zero word of the probe; at the cut `p` both give, the second
inverted, actual ordinary passages `D ⊗ pY → pY ⊗ D`, which therefore agree on every total-zero word on `D`), on the
square `P ⊗ (P ⊗ 𝟙)` of the probe of a shore (the word of the lifts of length two), read at the full frame; the
presentations iterate on `Pⁿ`.

* `CarrierReduces.tensorLeftMap`, `CarrierReduces.conj`: reductions of passages through one carrier cable, and are kept
  by isomorphisms of the passing object;
* `PaddingPresentations.square`, `PaddingPresentations.squarePassage`: the padded presentations of the square of a
  probe and the passage of the square, factor after factor (`power` and `powerThrough` at `2`);
* `PaddingPresentations.square_readSq`: **the square reads the passage of `P ⊗ P` as the cable of the readings**, when
  the presentations of the probe commute with themselves (`tensor_readSq`, with the unit read as the unitors);
* `PaddingPresentations.restrict_square_eq_two`: **two passages of a probe whose reductions have cables with equal
  compressions have equal compressions on every sub-object of the square read as the compression**
  (`PaddingPresentations.restrict_square_eq` at the square);
* `compress_pair_ofMat_eq`: the compressions of the cables of two passages by a coordinate projection of `Xo ⊗ Xo`,
  read on `Xo ⊗ (Xo ⊗ 𝟙)`, agree when their matrices do;
* `Shores.extPadding_compress_eq_pair`, `Shores.extPadding_compare_pair`: **(Section 15) on the square at the frame**:
  two actual passages of the probe of a shore through a word, natural for the product and the unit of the probe and
  passing a nonzero state literally, have equal compressions of their passages of `P ⊗ (P ⊗ 𝟙)` to every sub-object
  of the square read as a projection `Q₂` of the frame coordinates of `P ⊗ P`, given the comparison on `Q₂` of the
  cables of their restricted full-frame passages (Lemma 15.16 at the frame, `FineCodeData.pairAgree_of_scaled` on the
  total-zero pair).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

namespace SymPlGH.Evaluation.Odd.Detectors

universe u v

/-- **Reductions of passages through one carrier cable**: the passage of `X₁ ⊗ X₂`, factor after factor, reduces
along `J` when both factors do. -/
theorem CarrierReduces.tensorLeftMap {X₁ X₂ Z K : Coord} {m₁' : X₁ ⊗ K ⟶ K ⊗ X₁} {m₁ : X₁ ⊗ Z ⟶ Z ⊗ X₁}
    {m₂' : X₂ ⊗ K ⟶ K ⊗ X₂} {m₂ : X₂ ⊗ Z ⟶ Z ⊗ X₂} {J : Z ⟶ K}
    (h₁ : CarrierReduces m₁' m₁ J) (h₂ : CarrierReduces m₂' m₂ J) :
    CarrierReduces (Detectors.tensorLeftMap m₁' m₂') (Detectors.tensorLeftMap m₁ m₂) J := by
  unfold CarrierReduces at *
  unfold Detectors.tensorLeftMap
  calc ((X₁ ⊗ X₂) ◁ J) ≫ (α_ X₁ X₂ K).hom ≫ (X₁ ◁ m₂') ≫ (α_ X₁ K X₂).inv ≫ (m₁' ▷ X₂) ≫ (α_ K X₁ X₂).hom
      = (α_ X₁ X₂ Z).hom ≫ (X₁ ◁ ((X₂ ◁ J) ≫ m₂')) ≫ (α_ X₁ K X₂).inv ≫ (m₁' ▷ X₂) ≫ (α_ K X₁ X₂).hom := by
        monoidal
    _ = (α_ X₁ X₂ Z).hom ≫ (X₁ ◁ m₂) ≫ (α_ X₁ Z X₂).inv ≫ (((X₁ ◁ J) ≫ m₁') ▷ X₂) ≫ (α_ K X₁ X₂).hom := by
        rw [h₂]; monoidal
    _ = _ := by rw [h₁]; monoidal

/-- **A reduction is kept by an isomorphism of the passing object.** -/
theorem CarrierReduces.conj {X Y Z K : Coord} {m' : X ⊗ K ⟶ K ⊗ X} {m : X ⊗ Z ⟶ Z ⊗ X} {J : Z ⟶ K}
    (h : CarrierReduces m' m J) (g : Y ⟶ X) (g' : X ⟶ Y) :
    CarrierReduces ((g ▷ K) ≫ m' ≫ (K ◁ g')) ((g ▷ Z) ≫ m ≫ (Z ◁ g')) J := by
  unfold CarrierReduces at *
  calc (Y ◁ J) ≫ (g ▷ K) ≫ m' ≫ (K ◁ g') = (g ▷ Z) ≫ ((X ◁ J) ≫ m') ≫ (K ◁ g') := by
        rw [whisker_exchange_assoc, Category.assoc]
    _ = (g ▷ Z) ≫ m ≫ (J ▷ X) ≫ (K ◁ g') := by rw [h, Category.assoc]
    _ = _ := by rw [← whisker_exchange]; simp only [Category.assoc]

/-- **The compressions of the cables of two passages by a coordinate projection of the square agree when their
matrices do**: read on `Xo ⊗ (Xo ⊗ 𝟙)` through the right unitor of the second factor. -/
theorem compress_pair_ofMat_eq {Xo Z : Coord} (Q : Matrix (Xo.ι × Xo.ι) (Xo.ι × Xo.ι) ℂ) (m₁ m₂ : Xo ⊗ Z ⟶ Z ⊗ Xo)
    (h : ((1 : Matrix Z.ι Z.ι ℂ) ⊗ₖ Q) * SymPlGH.CopyPartition.successiveCablePassage (Coord.mat m₁) (Coord.mat m₁) *
        (Q ⊗ₖ (1 : Matrix Z.ι Z.ι ℂ)) =
      ((1 : Matrix Z.ι Z.ι ℂ) ⊗ₖ Q) * SymPlGH.CopyPartition.successiveCablePassage (Coord.mat m₂) (Coord.mat m₂) *
        (Q ⊗ₖ (1 : Matrix Z.ι Z.ι ℂ))) :
    (((Xo ◁ (ρ_ Xo).hom) ≫ Coord.ofMat (X := Xo ⊗ Xo) (Y := Xo ⊗ Xo) Q ≫ (Xo ◁ (ρ_ Xo).inv)) ▷ Z) ≫
        (((Xo ◁ (ρ_ Xo).hom) ▷ Z) ≫ Detectors.tensorLeftMap m₁ m₁ ≫ (Z ◁ (Xo ◁ (ρ_ Xo).inv))) ≫
        (Z ◁ ((Xo ◁ (ρ_ Xo).hom) ≫ Coord.ofMat (X := Xo ⊗ Xo) (Y := Xo ⊗ Xo) Q ≫ (Xo ◁ (ρ_ Xo).inv))) =
      (((Xo ◁ (ρ_ Xo).hom) ≫ Coord.ofMat (X := Xo ⊗ Xo) (Y := Xo ⊗ Xo) Q ≫ (Xo ◁ (ρ_ Xo).inv)) ▷ Z) ≫
        (((Xo ◁ (ρ_ Xo).hom) ▷ Z) ≫ Detectors.tensorLeftMap m₂ m₂ ≫ (Z ◁ (Xo ◁ (ρ_ Xo).inv))) ≫
        (Z ◁ ((Xo ◁ (ρ_ Xo).hom) ≫ Coord.ofMat (X := Xo ⊗ Xo) (Y := Xo ⊗ Xo) Q ≫ (Xo ◁ (ρ_ Xo).inv))) := by
  have e := compress_ofMat_eq (Xo := Xo ⊗ Xo) Q (Detectors.tensorLeftMap m₁ m₁) (Detectors.tensorLeftMap m₂ m₂)
    (by rw [mat_tensorLeftMap, mat_tensorLeftMap]; exact h)
  have h1 : ((Xo ◁ (ρ_ Xo).inv) ▷ Z) ≫ ((Xo ◁ (ρ_ Xo).hom) ▷ Z) = 𝟙 _ := by
    rw [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      id_whiskerRight]
  have h2 : (Z ◁ (Xo ◁ (ρ_ Xo).inv)) ≫ (Z ◁ (Xo ◁ (ρ_ Xo).hom)) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id]
  have key : ∀ T : (Xo ⊗ Xo) ⊗ Z ⟶ Z ⊗ (Xo ⊗ Xo),
      (((Xo ◁ (ρ_ Xo).hom) ≫ Coord.ofMat (X := Xo ⊗ Xo) (Y := Xo ⊗ Xo) Q ≫ (Xo ◁ (ρ_ Xo).inv)) ▷ Z) ≫
        (((Xo ◁ (ρ_ Xo).hom) ▷ Z) ≫ T ≫ (Z ◁ (Xo ◁ (ρ_ Xo).inv))) ≫
        (Z ◁ ((Xo ◁ (ρ_ Xo).hom) ≫ Coord.ofMat (X := Xo ⊗ Xo) (Y := Xo ⊗ Xo) Q ≫ (Xo ◁ (ρ_ Xo).inv))) =
      ((Xo ◁ (ρ_ Xo).hom) ▷ Z) ≫
        ((Coord.ofMat (X := Xo ⊗ Xo) (Y := Xo ⊗ Xo) Q ▷ Z) ≫ T ≫
          (Z ◁ Coord.ofMat (X := Xo ⊗ Xo) (Y := Xo ⊗ Xo) Q)) ≫ (Z ◁ (Xo ◁ (ρ_ Xo).inv)) := by
    intro T
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% h1,
      reassoc_of% h2]
  rw [key, key, e]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}

namespace PaddingPresentations

variable {X₀ : C} (Pr : PaddingPresentations κ M H X₀)

/-- **The padded presentations of the square `X₀ ⊗ (X₀ ⊗ 𝟙)`** of a probe (`power` at `2`). -/
abbrev square : PaddingPresentations κ M H (X₀ ⊗ (X₀ ⊗ 𝟙_ C)) :=
  tensor Pr (tensor Pr (unit Pr.left_cancel Pr.right_cancel))

/-- The passage of the square of a probe through a carrier, factor after factor (`powerThrough` at `2`). -/
abbrev squarePassage {A : C} (c : Passage d X₀ A) : Passage d (X₀ ⊗ (X₀ ⊗ 𝟙_ C)) A :=
  c.tensorLeft (c.tensorLeft (Passage.ofUnit A))

/-- **The square of a probe reads the passage of `P ⊗ P` as the cable of the readings** (the presentations iterate on
`P²`): when the presentations of the probe commute with themselves, the reading of the passage of the square through a
carrier is the passage of `Xo ⊗ Xo`, factor after factor, of the readings of the passage of the probe, read on
`Xo ⊗ (Xo ⊗ 𝟙)` through the right unitor of the second factor. -/
theorem square_readSq (hPP : PresCommute Pr Pr) {A : C} (c : Passage d X₀ A) :
    (square Pr).toPaddingData.readSq (squarePassage c).map =
      ((Pr.Xo ◁ (ρ_ Pr.Xo).hom) ▷ _) ≫
        Detectors.tensorLeftMap (Pr.toPaddingData.readSq c.map) (Pr.toPaddingData.readSq c.map) ≫
        (_ ◁ (Pr.Xo ◁ (ρ_ Pr.Xo).inv)) := by
  have hu := presCommute_unit Pr Pr.left_cancel Pr.right_cancel
  have h1 := tensor_readSq Pr (tensor Pr (unit Pr.left_cancel Pr.right_cancel))
    (presCommute_tensor Pr Pr _ hPP hu) c.map (c.tensorLeft (Passage.ofUnit A)).map
  have h2 := tensor_readSq Pr (unit Pr.left_cancel Pr.right_cancel) hu c.map (Passage.ofUnit (d := d) A).map
  have h3 := unit_ordinaryPassage_map (κ := κ) Pr.left_cancel Pr.right_cancel A
  exact h1.trans ((congrArg (Detectors.tensorLeftMap (Pr.toPaddingData.readSq c.map))
    (h2.trans (congrArg (Detectors.tensorLeftMap (Pr.toPaddingData.readSq c.map)) h3))).trans
      (tensorLeftMap_unitors _ _))

/-- **Two passages of a probe compared on a sub-object of its square** (Lemma 15.16 on `P²`): if the readings of
two passages `c₁`, `c₂` of the probe reduce along one coisometry `J` to passages `m₁`, `m₂` whose cables have equal
compressions `(1 ⊗ Q) (m ⊛ m) (Q ⊗ 1)` by a coordinate projection `Q` of `Xo ⊗ Xo`, then the compressions of the
passages of the square to every sub-object `ι` that both presentations of the square read as `Φ = u^* u`, the reading
of `Q` on `Xo ⊗ (Xo ⊗ 𝟙)`, are equal. -/
theorem restrict_square_eq_two (hPP : PresCommute Pr Pr) {X : C} (ι : X ⟶ X₀ ⊗ (X₀ ⊗ 𝟙_ C))
    (iso : ι ≫ d.adjoint ι = 𝟙 X) {Xo : Coord} (u : Xo ⟶ (square Pr).Xo)
    (uiso : u ≫ Coord.dagger.adjoint u = 𝟙 Xo)
    (hL : (square Pr).ReadsL (d.adjoint ι ≫ ι) (Coord.dagger.adjoint u ≫ u))
    (hR : (square Pr).ReadsR (d.adjoint ι ≫ ι) (Coord.dagger.adjoint u ≫ u))
    {A : C} (c₁ c₂ : Passage d X₀ A) {Z : Coord} (J : Z ⟶ Pr.toPaddingData.padObj A)
    (hJ : Coord.dagger.adjoint J ≫ J = 𝟙 _) (m₁ m₂ : Pr.Xo ⊗ Z ⟶ Z ⊗ Pr.Xo)
    (h₁ : CarrierReduces (Pr.toPaddingData.readSq c₁.map) m₁ J)
    (h₂ : CarrierReduces (Pr.toPaddingData.readSq c₂.map) m₂ J)
    {Q : Matrix (Pr.Xo.ι × Pr.Xo.ι) (Pr.Xo.ι × Pr.Xo.ι) ℂ}
    (hΦ : Coord.dagger.adjoint u ≫ u =
      (Pr.Xo ◁ (ρ_ Pr.Xo).hom) ≫ Coord.ofMat (X := Pr.Xo ⊗ Pr.Xo) (Y := Pr.Xo ⊗ Pr.Xo) Q ≫ (Pr.Xo ◁ (ρ_ Pr.Xo).inv))
    (hm : ((1 : Matrix Z.ι Z.ι ℂ) ⊗ₖ Q) *
        SymPlGH.CopyPartition.successiveCablePassage (Coord.mat m₁) (Coord.mat m₁) * (Q ⊗ₖ (1 : Matrix Z.ι Z.ι ℂ)) =
      ((1 : Matrix Z.ι Z.ι ℂ) ⊗ₖ Q) *
        SymPlGH.CopyPartition.successiveCablePassage (Coord.mat m₂) (Coord.mat m₂) * (Q ⊗ₖ (1 : Matrix Z.ι Z.ι ℂ))) :
    (ι ▷ A) ≫ (squarePassage c₁).map ≫ (A ◁ d.adjoint ι) = (ι ▷ A) ≫ (squarePassage c₂).map ≫ (A ◁ d.adjoint ι) :=
  (square Pr).restrict_square_eq ι iso u uiso hL hR _ _ J hJ _ _
    (by rw [square_readSq Pr hPP c₁]; exact (h₁.tensorLeftMap h₁).conj _ _)
    (by rw [square_readSq Pr hPP c₂]; exact (h₂.tensorLeftMap h₂).conj _ _)
    (by rw [hΦ]; exact compress_pair_ofMat_eq Q m₁ m₂ hm)

end PaddingPresentations

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Record

open ReadWords

section FrameComparePair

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
  (h_vv : V * Vᴴ = 1)

open scoped Notation.ActF_EActF_etc
set_option hygiene false in
local notation "PadS" => Sh.extPadding R hV hp (ActF) (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base) s ι'
  iso range pF hsd
set_option hygiene false in
local notation "DagW" => ReadWords.dagger (extRead (ActF) Sh.read) BimCat.bimMonoidalDagger
set_option hygiene false in
local notation "CAP " rT':max F:max hF:max ur:max isoE:max rangeE:max =>
  Detectors.matPassage (Fine.rangePass (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort)
      (padPassMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT') (rl (.Md s))) (rl (.D s))
        (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
          (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) F)) _)
    (padPass_restrict_unitary _ _ (Sh.rangeActual_padPass rl s ha hunit rT' hF) hcard hA h_vv
      (Sh.padPass_unitary s hsd ur) (Sh.padRange_left rl s hk hAp rT') (Sh.padRange_right rl s hk hsd rT') isoE
      rangeE)

include ha hunit hι iso range pF in
/-- **Two passages of the probe compared on the square of the probe at the full frame** (Lemma 15.16 on `P²`): if
the cables of the restricted full-frame padded passages `c^A` of two unitary range-actual passages `F₁`, `F₂` of the
probe through `A` have equal compressions `(1 ⊗ Q₂) (c^A ⊛ c^A) (Q₂ ⊗ 1)` by a projection `Q₂` of the frame
coordinates of `P ⊗ P`, then the compressions of the passages of `P ⊗ (P ⊗ 𝟙)` to every isometric sub-object of the
square whose range projection the presentations of the square read as `Q₂` are equal
(`PaddingPresentations.restrict_square_eq_two` with the reductions `Shores.extPadding_reduces`). -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadding_compress_eq_pair
    {K : Type} [Fintype K] [DecidableEq K]
    {ιE : Matrix (F.Tup sort × Fine.wordTy Y (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))).base) K ℂ}
    (isoE : ιEᴴ * ιE = 1)
    (rangeE : ιE * ιEᴴ = padRangeMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))))
    (cP₁ cP₂ : Passage (DagW) (Word.letter (Sum.inl (.P s))) A)
    (hr₁ : RangeActual (ActF) (rangeTensor _ (rl (.P s)) rT) (rangeTensor _ rT (rl (.P s))) cP₁.map.hom)
    (hr₂ : RangeActual (ActF) (rangeTensor _ (rl (.P s)) rT) (rangeTensor _ rT (rl (.P s))) cP₂.map.hom)
    (ur₁ : cP₁.map.hom ≫ BimCat.bimMonoidalDagger.adjoint cP₁.map.hom = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint cP₁.map.hom ≫ cP₁.map.hom = 𝟙 _)
    (ur₂ : cP₂.map.hom ≫ BimCat.bimMonoidalDagger.adjoint cP₂.map.hom = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint cP₂.map.hom ≫ cP₂.map.hom = 𝟙 _)
    {Xs : Words (extRead (ActF) Sh.read)}
    (ιX : Xs ⟶ Word.letter (Sum.inl (.P s)) ⊗ (Word.letter (Sum.inl (.P s)) ⊗ 𝟙_ (Words (extRead (ActF) Sh.read))))
    (isoX : ιX ≫ (DagW).adjoint ιX = 𝟙 Xs) {Xo₂ : SymPlGH.Evaluation.Frames.Coord}
    (u : Xo₂ ⟶ (Detectors.PaddingPresentations.square (PadS)).Xo) (uiso : u ≫ Coord.dagger.adjoint u = 𝟙 Xo₂)
    (hL : (Detectors.PaddingPresentations.square (PadS)).ReadsL ((DagW).adjoint ιX ≫ ιX) (Coord.dagger.adjoint u ≫ u))
    (hR : (Detectors.PaddingPresentations.square (PadS)).ReadsR ((DagW).adjoint ιX ≫ ιX) (Coord.dagger.adjoint u ≫ u))
    {Q₂ : Matrix (Fine.wordTy Y (rl (.D s)).base × Fine.wordTy Y (rl (.D s)).base)
      (Fine.wordTy Y (rl (.D s)).base × Fine.wordTy Y (rl (.D s)).base) ℂ}
    (hΦ : Coord.dagger.adjoint u ≫ u = ((PadS).Xo ◁ (ρ_ (PadS).Xo).hom) ≫
      Coord.ofMat (X := (PadS).Xo ⊗ (PadS).Xo) (Y := (PadS).Xo ⊗ (PadS).Xo) Q₂ ≫ ((PadS).Xo ◁ (ρ_ (PadS).Xo).inv))
    (hm : ((1 : Matrix K K ℂ) ⊗ₖ Q₂) *
        SymPlGH.CopyPartition.successiveCablePassage (Coord.mat (CAP rT cP₁.map.hom hr₁ ur₁ isoE rangeE).map)
          (Coord.mat (CAP rT cP₁.map.hom hr₁ ur₁ isoE rangeE).map) * (Q₂ ⊗ₖ (1 : Matrix K K ℂ)) =
      ((1 : Matrix K K ℂ) ⊗ₖ Q₂) *
        SymPlGH.CopyPartition.successiveCablePassage (Coord.mat (CAP rT cP₂.map.hom hr₂ ur₂ isoE rangeE).map)
          (Coord.mat (CAP rT cP₂.map.hom hr₂ ur₂ isoE rangeE).map) * (Q₂ ⊗ₖ (1 : Matrix K K ℂ))) :
    (ιX ▷ A) ≫ (Detectors.PaddingPresentations.squarePassage cP₁).map ≫ (A ◁ (DagW).adjoint ιX) =
      (ιX ▷ A) ≫ (Detectors.PaddingPresentations.squarePassage cP₂).map ≫ (A ◁ (DagW).adjoint ιX) :=
  Detectors.PaddingPresentations.restrict_square_eq_two (PadS)
    (Sh.extPadding_presCommute R hV hp (ActF) (Fine.wordCar P (rl (.D s)).base) (pass (rl (.D s)).base) s ι' iso range
      pF hsd) ιX isoX u uiso hL hR cP₁ cP₂ _
    (Detectors.coord_adjoint_coiso (Detectors.coord_ofMat_iso
      (restrictFrame_isometry (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) rangeE))) _ _
    (Sh.extPadding_reduces rl s ha hunit hsd rT cP₁ hr₁ ι' hι iso range pF hk hAp hcard hA h_vv ur₁ isoE rangeE)
    (Sh.extPadding_reduces rl s ha hunit hsd rT cP₂ hr₂ ι' hι iso range pF hk hAp hcard hA h_vv ur₂ isoE rangeE)
    (Q := Q₂) hΦ hm

set_option maxHeartbeats 300000 in
include ha hunit hι iso range pF in
/-- **(Section 15) on the square of the probe at the frame**: for two actual passages `F₁`, `F₂` of the probe of the
shore `s` through a word `A`, natural for the product and the unit of the probe and passing a nonzero state `y` of `A`
literally, if the cables of the restricted full-frame passages of any two such passages with a common nonzero literal
state have equal compressions by a projection `Q₂` of the frame coordinates of `P ⊗ P` (`agree₂`, the comparison
Lemma 15.16 at the frame on the total-zero pair), then the compressions of the passages of `P ⊗ (P ⊗ 𝟙)` to every
isometric sub-object of the square read as `Q₂` agree. The common literal state comes from
`Shores.extPadding_commonState`, and the comparison from `Shores.extPadding_compress_eq_pair`. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.extPadding_compare_pair
    (cP₁ cP₂ : Passage (DagW) (Word.letter (Sum.inl (.P s))) A)
    (hA₁ : cP₁.map ∈ (EActF).actual) (hA₂ : cP₂.map ∈ (EActF).actual)
    (hmul₁ : MoritaDict.Rel (MoritaDict.tens cP₁.map cP₁.map) cP₁.map (PrF).mul (PrF).mul)
    (hunit₁ : MoritaDict.Rel (MoritaDict.unitDict A) cP₁.map (PrF).unit (PrF).unit)
    (hmul₂ : MoritaDict.Rel (MoritaDict.tens cP₂.map cP₂.map) cP₂.map (PrF).mul (PrF).mul)
    (hunit₂ : MoritaDict.Rel (MoritaDict.unitDict A) cP₂.map (PrF).unit (PrF).unit)
    (yA : 𝟙_ (Words (extRead (ActF) Sh.read)) ⟶ A) (hy : yA ≠ 0) (tr₁ : cP₁.Transparent yA)
    (tr₂ : cP₂.Transparent yA)
    {Xs : Words (extRead (ActF) Sh.read)}
    (ιX : Xs ⟶ Word.letter (Sum.inl (.P s)) ⊗ (Word.letter (Sum.inl (.P s)) ⊗ 𝟙_ (Words (extRead (ActF) Sh.read))))
    (isoX : ιX ≫ (DagW).adjoint ιX = 𝟙 Xs) {Xo₂ : SymPlGH.Evaluation.Frames.Coord}
    (u : Xo₂ ⟶ (Detectors.PaddingPresentations.square (PadS)).Xo) (uiso : u ≫ Coord.dagger.adjoint u = 𝟙 Xo₂)
    (hL : (Detectors.PaddingPresentations.square (PadS)).ReadsL ((DagW).adjoint ιX ≫ ιX) (Coord.dagger.adjoint u ≫ u))
    (hR : (Detectors.PaddingPresentations.square (PadS)).ReadsR ((DagW).adjoint ιX ≫ ιX) (Coord.dagger.adjoint u ≫ u))
    {Q₂ : Matrix (Fine.wordTy Y (rl (.D s)).base × Fine.wordTy Y (rl (.D s)).base)
      (Fine.wordTy Y (rl (.D s)).base × Fine.wordTy Y (rl (.D s)).base) ℂ}
    (hΦ : Coord.dagger.adjoint u ≫ u = ((PadS).Xo ◁ (ρ_ (PadS).Xo).hom) ≫
      Coord.ofMat (X := (PadS).Xo ⊗ (PadS).Xo) (Y := (PadS).Xo ⊗ (PadS).Xo) Q₂ ≫ ((PadS).Xo ◁ (ρ_ (PadS).Xo).inv))
    (agree₂ : ∀ {K : Type} [Fintype K] [DecidableEq K]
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
      (∀ v, Coord.mat (CAP (WR) F₁ hF₁ ur₁ isoE rangeE).map *ᵥ Detectors.vtens v yK = Detectors.vtens yK v) →
      (∀ v, Coord.mat (CAP (WR) F₂ hF₂ ur₂ isoE rangeE).map *ᵥ Detectors.vtens v yK = Detectors.vtens yK v) →
      ((1 : Matrix K K ℂ) ⊗ₖ Q₂) *
          SymPlGH.CopyPartition.successiveCablePassage (Coord.mat (CAP (WR) F₁ hF₁ ur₁ isoE rangeE).map)
            (Coord.mat (CAP (WR) F₁ hF₁ ur₁ isoE rangeE).map) * (Q₂ ⊗ₖ (1 : Matrix K K ℂ)) =
        ((1 : Matrix K K ℂ) ⊗ₖ Q₂) *
          SymPlGH.CopyPartition.successiveCablePassage (Coord.mat (CAP (WR) F₂ hF₂ ur₂ isoE rangeE).map)
            (Coord.mat (CAP (WR) F₂ hF₂ ur₂ isoE rangeE).map) * (Q₂ ⊗ₖ (1 : Matrix K K ℂ))) :
    (ιX ▷ A) ≫ (Detectors.PaddingPresentations.squarePassage cP₁).map ≫ (A ◁ (DagW).adjoint ιX) =
      (ιX ▷ A) ≫ (Detectors.PaddingPresentations.squarePassage cP₂).map ≫ (A ◁ (DagW).adjoint ιX) := by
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
  exact Sh.extPadding_compress_eq_pair rl s ha hunit hsd (WR) hι iso range pF hk hAp hcard hA h_vv isoE rangeE cP₁ cP₂
    hr₁ hr₂ ur₁ ur₂ ιX isoX u uiso hL hR hΦ
    (agree₂ isoE rangeE cP₁.map.hom cP₂.map.hom hr₁ hr₂ ur₁ ur₂ (congrArg InducedCategory.Hom.hom hmul₁)
      (congrArg InducedCategory.Hom.hom hunit₁) (congrArg InducedCategory.Hom.hom hmul₂)
      (congrArg InducedCategory.Hom.hom hunit₂) yK hyK (hpass cP₁ hr₁ ur₁ tr₁) (hpass cP₂ hr₂ ur₂ tr₂))

end FrameComparePair

end SymPlGH.Evaluation.Odd.Record
