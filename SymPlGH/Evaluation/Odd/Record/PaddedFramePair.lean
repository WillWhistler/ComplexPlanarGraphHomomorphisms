module

public import SymPlGH.Evaluation.Odd.Record.PaddedExtComparePair

/-!
# Lemma 15.16 on the square of a probe from a reduction to a frame (Section 44)

Lemma 15.16 (two actual eligible passages of one fine probe through an object `Y` with a common nonzero
transparent state of `Y` agree on every full total-zero word of the probe; at the cut `p` both give, the second
inverted, actual ordinary passages `D ⊗ pY → pY ⊗ D`, which therefore agree on every total-zero word on `D`), on the
square `P ⊗ (P ⊗ 𝟙)` of the probe, for any padding of the probe whose ordinary passages reduce to passages of a frame.

* `PaddingPresentations.compare_square_of_frame`: **two passages `c₁`, `c₂` of a probe through `A` passing a nonzero
  state `y` of `A` literally have equal compressions of their passages of `P ⊗ (P ⊗ 𝟙)` to every isometric sub-object
  of the square read as a projection `Q`**, when their ordinary passages reduce, along the adjoint of one isometry
  `N` of the padded coordinates, to two passages of a frame whose cables have equal compressions by `Q` as soon as
  they pass a common nonzero vector literally. The common vector is `N y⁺ u₀`, the padding of `y` at a padded unit
  `u₀` that the ordinary passage through the unit passes literally (`PaddingData.hostFlip_of_transparent`,
  `CarrierReduces.passes_literally_adj`).
* `Shores.frame_reduces`: **at a shore of a frame opened by the slots before the last two, every unitary passage of
  coordinate spaces whose matrix is the padded square `P' [padPass χ χ' F] Pᴴ` of a range-actual unitary passage `F`
  of the probe through a carrier read as a range reduces to the restricted full-frame padded passage `c^A`** along
  the adjoint of `J_T = ιᴴ J` (`Shores.padPass_reduce`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

namespace SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}

namespace PaddingPresentations

variable {X₀ : C} (Pr : PaddingPresentations κ M H X₀)

/-- **Lemma 15.16 on the square of a probe from a reduction to a frame** (Lemma 15.16 on `P²`): two passages `c₁`,
`c₂` of the probe through `A`, both passing a nonzero state `y` of `A` literally, have equal compressions of their
passages of `P ⊗ (P ⊗ 𝟙)` to every isometric sub-object `ι` of the square that the presentations of the square read
as a coordinate projection `Q` of `Xo ⊗ Xo`, when their ordinary passages reduce along the adjoint of one isometry
`N` of the padded coordinates of `A` to two passages `m₁`, `m₂` of a frame, and the frame compares: the cables of
`m₁`, `m₂` have equal compressions by `Q` whenever both pass a common nonzero vector literally. The vector `N y⁺ u₀`
is such a vector, for a padded unit `u₀` passed literally by the ordinary passage through the unit at which the padding
of `y` is nonzero. -/
theorem compare_square_of_frame (hPP : PresCommute Pr Pr) {X : C} (ι : X ⟶ X₀ ⊗ (X₀ ⊗ 𝟙_ C))
    (iso : ι ≫ d.adjoint ι = 𝟙 X) {Xo : Coord} (u : Xo ⟶ (square Pr).Xo)
    (uiso : u ≫ Coord.dagger.adjoint u = 𝟙 Xo)
    (hL : (square Pr).ReadsL (d.adjoint ι ≫ ι) (Coord.dagger.adjoint u ≫ u))
    (hR : (square Pr).ReadsR (d.adjoint ι ≫ ι) (Coord.dagger.adjoint u ≫ u))
    {Q : Matrix (Pr.Xo.ι × Pr.Xo.ι) (Pr.Xo.ι × Pr.Xo.ι) ℂ}
    (hΦ : Coord.dagger.adjoint u ≫ u =
      (Pr.Xo ◁ (ρ_ Pr.Xo).hom) ≫ Coord.ofMat (X := Pr.Xo ⊗ Pr.Xo) (Y := Pr.Xo ⊗ Pr.Xo) Q ≫ (Pr.Xo ◁ (ρ_ Pr.Xo).inv))
    {A : C} (c₁ c₂ : Passage d X₀ A) (yA : 𝟙_ C ⟶ A) (tr₁ : c₁.Transparent yA) (tr₂ : c₂.Transparent yA)
    (u₀ : (Pr.toPaddingData.padObj (𝟙_ C)).ι → ℂ)
    (flip₀ : ∀ x : Pr.Xo.ι → ℂ, Coord.mat (Pr.toPaddingData.ordinaryPassage (Passage.throughUnit X₀)).map *ᵥ
      (fun p => x p.1 * u₀ p.2) = fun p => u₀ p.1 * x p.2)
    (hne : Coord.mat (Pr.toPaddingData.padMap yA) *ᵥ u₀ ≠ 0)
    {Z : Coord} (N : Matrix Z.ι (Pr.toPaddingData.padObj A).ι ℂ) (hN : Nᴴ * N = 1)
    (m₁ m₂ : Passage Coord.dagger Pr.Xo Z)
    (h₁ : CarrierReduces (Pr.toPaddingData.ordinaryPassage c₁).map m₁.map
      (Coord.dagger.adjoint (Coord.ofMat (X := Pr.toPaddingData.padObj A) (Y := Z) N)))
    (h₂ : CarrierReduces (Pr.toPaddingData.ordinaryPassage c₂).map m₂.map
      (Coord.dagger.adjoint (Coord.ofMat (X := Pr.toPaddingData.padObj A) (Y := Z) N)))
    (agree : ∀ yZ : Z.ι → ℂ, yZ ≠ 0 → (∀ v, Coord.mat m₁.map *ᵥ vtens v yZ = vtens yZ v) →
      (∀ v, Coord.mat m₂.map *ᵥ vtens v yZ = vtens yZ v) →
      ((1 : Matrix Z.ι Z.ι ℂ) ⊗ₖ Q) *
          SymPlGH.CopyPartition.successiveCablePassage (Coord.mat m₁.map) (Coord.mat m₁.map) *
          (Q ⊗ₖ (1 : Matrix Z.ι Z.ι ℂ)) =
        ((1 : Matrix Z.ι Z.ι ℂ) ⊗ₖ Q) *
          SymPlGH.CopyPartition.successiveCablePassage (Coord.mat m₂.map) (Coord.mat m₂.map) *
          (Q ⊗ₖ (1 : Matrix Z.ι Z.ι ℂ))) :
    (ι ▷ A) ≫ (squarePassage c₁).map ≫ (A ◁ d.adjoint ι) = (ι ▷ A) ≫ (squarePassage c₂).map ≫ (A ◁ d.adjoint ι) :=
  restrict_square_eq_two Pr hPP ι iso u uiso hL hR c₁ c₂ _ (coord_adjoint_coiso (coord_ofMat_iso hN)) m₁.map m₂.map
    h₁ h₂ hΦ (agree _ (mulVec_ne_zero_of_isometry hN hne)
      (CarrierReduces.passes_literally_adj h₁ (fun x => Pr.toPaddingData.hostFlip_of_transparent c₁ yA u₀ tr₁ flip₀ x))
      (CarrierReduces.passes_literally_adj h₂ (fun x => Pr.toPaddingData.hostFlip_of_transparent c₂ yA u₀ tr₂ flip₀ x)))

end PaddingPresentations

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Record

open ReadWords

section FrameReduces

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
/-- **A unitary passage with the matrix of the padded square reduces to the restricted full-frame
passage** (Lemma 15.16,
the padding, in adjoint form): at a shore of a frame opened by the slots before the last two, for a unitary
range-actual passage `F` of the descended probe through a carrier `T` read as a range, every unitary passage `m` of
coordinate spaces whose matrix is the padded square `P' [padPass χ χ' F] Pᴴ` of `F` reduces to `c^A` along the adjoint
of `J_T = ιᴴ J` (`Shores.padPass_reduce`). The ordinary passages of every padding whose padded square is read by
the presentations of the cut of the shore are such passages. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.frame_reduces (hsd : (Sh.sh s).S.A.SnakeDual)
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
    (m : SymPlGH.Evaluation.Odd.Structure.Passage SymPlGH.Evaluation.Frames.Coord.dagger
      (⟨Fine.wordTy Y (rl (.D s)).base⟩ : SymPlGH.Evaluation.Frames.Coord)
      (⟨((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)).bim.ι⟩ : SymPlGH.Evaluation.Frames.Coord))
    (hm : Coord.mat m.map =
      Fine.presentCutRight R hV hp (Fine.wordCar P (rl (.D s)).base) ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s))
          (pass (rl (.D s)).base) ι' *
        Fine.balMat (show (Sh.sh s).S.X.DF.obj ⊗ ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) ⟶
            ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)) ⊗ (Sh.sh s).S.X.DF.obj from
          Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
            (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) Fm) *
        (Fine.presentCut R hV hp (Fine.wordCar P (rl (.D s)).base) ((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s))
          (pass (rl (.D s)).base) ι')ᴴ) :
    Detectors.CarrierReduces m.map
      (Detectors.matPassage (Fine.rangePass (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort)
          (padPassMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s))
            (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
              (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) Fm)) ιE)
        (padPass_restrict_unitary _ _ (Sh.rangeActual_padPass rl s ha hunit rT hr) hcard hA h_vv
          (Sh.padPass_unitary s hsd ur) (Sh.padRange_left rl s hk hAp rT) (Sh.padRange_right rl s hk hsd rT) isoE
          rangeE)).map
      (Coord.dagger.adjoint
        (Coord.ofMat (X := ⟨((Sh.read (.M s) ⊗ T) ⊗ Sh.read (.Md s)).bim.ι⟩) (Y := ⟨K⟩)
          (ιEᴴ * rangeFrame (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s)))))) := by
  have hC := congrArg Coord.mat m.unitary_right
  rw [Coord.mat_comp, Detectors.mat_dagger_adjoint, Coord.mat_id, hm] at hC
  have e := Sh.padPass_reduce rl s ha hunit hsd rT Fm hr ι' hι iso range pF hk hAp hcard hA h_vv ur isoE rangeE hC
  rw [← hm] at e
  exact Coord.hom_ext e

end FrameReduces

end SymPlGH.Evaluation.Odd.Record
