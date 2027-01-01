module

public import SymPlGH.Paper.OddMomentShapesLeaves
public import SymPlGH.Paper.OddMomentSharp.E.Supply

/-!
# Detector data with the representatives of the completed shapes

`DetectorSupplyCQ` is the detector data of a branch (`DetectorSupplyC`) with a reference of positive dimension and
the listed data with a property `Q` of the completed shapes (`SkelSupplyQ`); at the one-dimensional frame it comes
from `PointSkelSupplyQ` (`pointInput_supplyQ`), the reference of the corner having positive dimension.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Assembly
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.FrameCat
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)
open SymPlGH.Evaluation.Ordinary SymPlGH.FiniteType SymPlGH.Decision.ReplicaDatum
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Decision.Branch
open SymPlGH.Tensor.Symmetry
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

universe u v

open SymPlGH.Algorithm.Language SymPlGH.Decision.Compile.Bal.OrdPal

/-- **Detector data with the listed data of a branch and a property `Q` of its completed shapes**: `DetectorSupplyC`
with a reference of positive dimension and `SkelSupplyQ` in place of `SkelSupply`. -/
def DetectorSupplyCQ (sps : Branch → BranchSpec) (b : Branch) (bnd : SkelInts → ℕ) (prm : PairInts)
    (c : SheetCode) (L : List ℝ) (Q : Shape → Prop) : Prop :=
  ∃ (C : Type u) (_ : Category.{v} C) (_ : MonoidalCategory C) (_ : Preadditive C)
    (_ : Linear ℂ C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (d : MonoidalDagger C)
    (_ : ∀ X : C, d.toComplexDagger.RowState X) (_ : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (Ξ : Type) (Xs : Ξ → DetectorPassage d) (gens : Set (NaturalCat Xs))
    (_ : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A),
      ∀ j x, (Xs x).Natural (O.ι j))
    (R : DetectorRanges Xs gens) (_ : CentralDuals R.tcRangeCentralLetters)
    (o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens))
    (_ : Fact (UnitProj (tcDagger Xs gens) o)) (_ : CentralUnit (tcDagger Xs gens) o)
    (K : Type) (_ : Ring K) (_ : Algebra ℂ K) (_ : StarRing K) (F : RefFrobenius K)
    (G : BimFunctor (Corner.dagger (d := tcDagger Xs gens) (o := o)) F)
    (Γ : Type) (_ : Fintype Γ) (_ : LinearOrder Γ) (lt : Γ → Ξ)
    (Pc : Γ → Corner (tcDagger Xs gens) o)
    (_ : PairData (Corner.dagger (d := tcDagger Xs gens) (o := o)) Pc
      (fun p => cmp o (R.letter (lt p))))
    (_ : ∀ p, ExactPairing (Pc p) (Pc p)),
    Fintype.card Γ ≤ prm.1 ∧ 0 < F.k ∧ F.k ≤ prm.2.2.1 ∧ prm.2.2.1 ≤ prm.2.1 ∧
    (∀ q, Fintype.card (G.obj (Pc q)).bim.ι ≤ prm.2.1) ∧
    (∀ x : Ξ, Fintype.card (G.obj (cmp o (R.letter x))).bim.ι ≤ prm.2.1 * prm.2.1) ∧
    ∀ (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (κ : Type)
      (_ : Fintype κ) (Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))),
      (∀ p, ∃ (i : κ) (w : incl (Corner.dagger (d := tcDagger Xs gens) (o := o)) (Pc p) ⟶ Rm i),
        IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))) w) →
      SkelSupplyQ G.ranges Rm D id_zeroRangeOf prm bnd ((sps b).valid c) ((sps b).tests c) (· = L) Q


variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : OrdinaryFRT M) (R : Lf.ReplicaDigits) {x₀ : Fin (copyCoordinates (replicaKin Lf hdiag scale frt R)).k}
  (Dr : PhysicalRule (replicaKin Lf hdiag scale frt R) _ x₀) (hlin : Dr.IsLinear) (r₀ : ℕ) (c₀ : ℂ)


/-- The detector of grade zero of the one-dimensional frame. -/
local notation "Zp" => zXs (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
  (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)

/-- The frame input with no frame letters. -/
local notation "Up" => pointInput Lf hdiag scale frt R Dr hlin r₀ c₀


local notation "Sp" => pointGens Lf hdiag scale frt R Dr hlin r₀ c₀

variable {o : 𝟙_ (NaturalComponent (zXs (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)) (pointGens Lf hdiag scale frt R Dr hlin r₀ c₀)) ⟶
    𝟙_ (NaturalComponent (zXs (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)) (pointGens Lf hdiag scale frt R Dr hlin r₀ c₀))}
  [Fact (UnitProj (tcDagger (zXs (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)) (pointGens Lf hdiag scale frt R Dr hlin r₀ c₀)) o)]


/-- `PointSkelSupply` with a property `Q` of the completed shapes. -/
def PointSkelSupplyQ (sps : Branch → BranchSpec) (bnd : SkelInts → ℕ) (prm : PairInts) (c : SheetCode)
    (L : List ℝ) (Q : Shape → Prop) : Prop :=
  ∀ (o : 𝟙_ (NaturalComponent Zp Sp) ⟶ 𝟙_ (NaturalComponent Zp Sp)) [Fact (UnitProj (tcDagger Zp Sp) o)]
    (_ : CentralUnit (tcDagger Zp Sp) o)
    {r : ℕ} {V : Matrix (Fin (Up).N) (Fin r) ℂ} (hV : CornerData (cornerAlg ((Up).B.frame_corner (Up).D (Up).m)) V)
    {hp : V * Vᴴ ∈ cornerAlg ((Up).B.frame_corner (Up).D (Up).m)}
    (hl : CornerLink (towerR (realization Up) (envDetector Up pair) Zp Sp) o hp)
    (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Zp Sp) (o := o))) (κ : Type) (_ : Fintype κ)
    (Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Zp Sp) (o := o))),
    (∀ _ : Unit, ∃ (i : κ) (w : incl (Corner.dagger (d := tcDagger Zp Sp) (o := o))
        (pointStrand Lf hdiag scale frt R Dr hlin r₀ c₀ (o := o)) ⟶ Rm i),
      IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Zp Sp) (o := o))) w) →
    SkelSupplyQ (cornerFunctor (cornerRefFrobenius hV) hl).ranges Rm D id_zeroRangeOf prm bnd
      ((sps .ordinaryOdd).valid c) ((sps .ordinaryOdd).tests c) (· = L) Q

/-- `pointInput_supply` with a property `Q` of the completed shapes and a reference of positive dimension. -/
theorem pointInput_supplyQ {sps : Branch → BranchSpec} {bnd : SkelInts → ℕ} {c : SheetCode} {L : List ℝ}
    {Q : Shape → Prop}
    (prm : PairInts) (h1 : 1 ≤ prm.1) (hK : 1 ≤ prm.2.2.1) (hkp : prm.2.2.1 ≤ prm.2.1)
    (hp : (Lf.replicaMat R).order ≤ prm.2.1)
    (hskel : PointSkelSupplyQ Lf hdiag scale frt R Dr hlin r₀ c₀ sps bnd prm c L Q) :
    DetectorSupplyCQ.{1, 0} sps .ordinaryOdd bnd prm c L Q := by
  obtain ⟨o, ho, hc⟩ := point_exists_centralUnit Lf hdiag scale frt R Dr hlin r₀ c₀
  obtain ⟨r, V, hV, hpV, hl⟩ := exists_cornerLink (towerR (realization Up) (envDetector Up pair) Zp Sp) o
  obtain ⟨hk1, hstrand, hz⟩ := point_link_dims Lf hdiag scale frt R Dr hlin r₀ c₀ hV hl
  refine ⟨Ambient Up pair, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ambientDagger Up pair, ambientRows Up pair, ambient_finiteDimensional Up pair, Unit, Zp, Sp,
    ambient_sums (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
      (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀),
    pointRanges Lf hdiag scale frt R Dr hlin r₀ c₀, pointDuals Lf hdiag scale frt R Dr hlin r₀ c₀, o, ho, hc,
    cornerAlg hV, inferInstance, inferInstance, inferInstance, cornerRefFrobenius hV,
    cornerFunctor (cornerRefFrobenius hV) hl, Unit, inferInstance, inferInstance, fun _ => (),
    fun _ => pointStrand Lf hdiag scale frt R Dr hlin r₀ c₀ (o := o),
    point_pair_data Lf hdiag scale frt R Dr hlin r₀ c₀ hc, fun _ => pointSelfDual Lf hdiag scale frt R Dr hlin r₀ c₀ (o := o),
    by simpa using h1, refFrobenius_k_pos (pos_of_cornerLink hl hc.ne_zero) (cornerRefFrobenius hV), hk1.trans hK, hkp, fun _ => hstrand.trans hp,
    fun _ => hz.trans (by rw [sq]; exact Nat.mul_le_mul hp hp), fun D' κ hκ Rm hw => hskel o hc hV hl D' κ hκ Rm hw⟩

end SymPlGH.Paper.OddMomentSharp
