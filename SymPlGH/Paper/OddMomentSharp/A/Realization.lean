module

public import SymPlGH.Decision.Compile.Bal.OrdinarySupply

/-!
# The ordinary branch with a one-dimensional frame

Theorem 43.9, Step 1: the family of the case of a nonzero moment at an odd degree is formed on strings
of the colour wire of the synchronised power itself, with no numbering. The frame category of the library
(`FrameCat`) reads the maps of the power on words behind a physical frame word with `m` frame letters,
cut down to the realized pointed regular frame, whose dimension is the number `(k - 1)(k - 2) ⋯ (k - m)`
of pointed injective `m`-tuples of the `k` copy points (`frameDim_eq`). With no frame letters (`m = 0`)
the realized frame is one-dimensional: the maps of the frame category are the generated maps of the
alphabet of the power on its colour wire, opened once by the pointed copy point.

The construction of the detector data does not depend on the number of frame letters. So at `m = 0`
(`pointInput`) the detector of grade zero (the pinching by the grades of the power, an orthogonal
projection on two colour wires which passes every wire and passes itself twice trivially), its
conjugate, a central unit component of `Tc`, the isometry `√s (P_zero ⊗ 1)(1 ⊗ COPY)` of two colour wires
into the detector and one colour wire, and the self-duality of the colour wire give all the detector data
of the bounded pair criterion. The reference of the realization has dimension at most one, the colour
wire is realized on at most `n` coordinates and the detector on at most `n²`, where `n` is the order of
the power (`point_link_dims`, `pointInput_supply`). This is the form in which Section 43 uses the family: no numbering,
the colour wire as the one generating wire, and the wire of grade zero inside two colour wires.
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

/-- **A frame with no frame letters is one-dimensional**: the realized pointed regular frame of an input
with `m = 0` has dimension one. -/
theorem frameN_eq_one {U : FrameCat.Input} (hm : U.m = 0) : U.N = 1 := by
  change U.B.frameDim U.D U.m = 1
  rw [U.B.frameDim_eq U.D U.m U.hD, hm, Nat.descFactorial_zero]

/-- **The reference of a frame with no frame letters has dimension at most one.** -/
theorem refFrobenius_k_le_one {U : FrameCat.Input} (hm : U.m = 0) : (refFrobenius U).k ≤ 1 :=
  (refFrobenius_k_le U).trans (frameN_eq_one hm).le

/-- The number of frame letters of the one-dimensional frame: none. -/
@[irreducible] def noLetters : ℕ := 0

theorem noLetters_eq : noLetters = 0 := by unfold noLetters; rfl

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : OrdinaryFRT M) (R : Lf.ReplicaDigits) {x₀ : Fin (copyCoordinates (replicaKin Lf hdiag scale frt R)).k}
  (Dr : PhysicalRule (replicaKin Lf hdiag scale frt R) _ x₀) (hlin : Dr.IsLinear) (r₀ : ℕ) (c₀ : ℂ)

/-- **The frame input of the power with no frame letters**: the alphabet, typed family and code of the
replica lift with digits `R` (the synchronised power), its copy basis with a linear physical rule, no frame
letters, and the extras of the frame ambient for the reference odd residue `r₀` with normalisation `c₀`. -/
def pointInput : FrameCat.Input :=
  { replicaFrameInput Lf hdiag scale frt R Dr hlin r₀ c₀ with m := noLetters }

theorem pointInput_m : (pointInput Lf hdiag scale frt R Dr hlin r₀ c₀).m = 0 := noLetters_eq

theorem pointInput_N : (pointInput Lf hdiag scale frt R Dr hlin r₀ c₀).N = 1 :=
  frameN_eq_one (pointInput_m Lf hdiag scale frt R Dr hlin r₀ c₀)

/-- The pinching by the grades of the power is generated on two colour wires. -/
theorem pointProbe_mem :
    replicaProbe Lf hdiag scale frt R Dr hlin r₀ c₀ ∈
      (pointInput Lf hdiag scale frt R Dr hlin r₀ c₀).F₁.homSpan pair pair :=
  replicaProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀

/-- The pinching by the grades is an idempotent. -/
theorem pointProbe_idem :
    replicaProbe Lf hdiag scale frt R Dr hlin r₀ c₀ ⬝ replicaProbe Lf hdiag scale frt R Dr hlin r₀ c₀ = replicaProbe Lf hdiag scale frt R Dr hlin r₀ c₀ :=
  replicaProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀

/-- The pinching by the grades is self-adjoint. -/
theorem pointProbe_sa : (replicaProbe Lf hdiag scale frt R Dr hlin r₀ c₀)ᴴ = replicaProbe Lf hdiag scale frt R Dr hlin r₀ c₀ :=
  replicaProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀

/-- The double passage of two colour wires through two is trivial on the square of the pinching. -/
theorem pointProbe_symm :
    ((pointInput Lf hdiag scale frt R Dr hlin r₀ c₀).Φ.passage.c pair pair ⬝ (pointInput Lf hdiag scale frt R Dr hlin r₀ c₀).Φ.passage.c pair pair) ⬝
        (replicaProbe Lf hdiag scale frt R Dr hlin r₀ c₀ ⊗ₖ replicaProbe Lf hdiag scale frt R Dr hlin r₀ c₀) = replicaProbe Lf hdiag scale frt R Dr hlin r₀ c₀ ⊗ₖ replicaProbe Lf hdiag scale frt R Dr hlin r₀ c₀ :=
  replicaProbe_symm Lf hdiag scale frt R Dr hlin r₀ c₀

/-- The pinching by the grades is its own mate under the nested cup of two colour wires. -/
theorem pointProbe_mate :
    (replicaProbe Lf hdiag scale frt R Dr hlin r₀ c₀ ⊗ₖ (1 : Word.Mat (pointInput Lf hdiag scale frt R Dr hlin r₀ c₀).F₁.dim pair pair)) ⬝ pairCup (pointInput Lf hdiag scale frt R Dr hlin r₀ c₀) =
      ((1 : Word.Mat (pointInput Lf hdiag scale frt R Dr hlin r₀ c₀).F₁.dim pair pair) ⊗ₖ replicaProbe Lf hdiag scale frt R Dr hlin r₀ c₀) ⬝ pairCup (pointInput Lf hdiag scale frt R Dr hlin r₀ c₀) :=
  replicaProbe_mate Lf hdiag scale frt R Dr hlin r₀ c₀

/-- COPY is generated on the colour wire. -/
theorem pointCopy_mem :
    copyMatrix (Fin ((pointInput Lf hdiag scale frt R Dr hlin r₀ c₀).F₁.dim ())) ∈
      (pointInput Lf hdiag scale frt R Dr hlin r₀ c₀).F₁.homSpan strand (.tensor strand strand) :=
  replica_copy_mem Lf hdiag scale frt R Dr hlin r₀ c₀

/-- The unit of COPY is generated on the colour wire. -/
theorem pointUnit_mem :
    (Matrix.of fun (_ : Fin ((pointInput Lf hdiag scale frt R Dr hlin r₀ c₀).F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈
      (pointInput Lf hdiag scale frt R Dr hlin r₀ c₀).F₁.homSpan .empty strand :=
  replica_unit_mem Lf hdiag scale frt R Dr hlin r₀ c₀

/-- The isometry `√s (P_zero ⊗ 1)(1 ⊗ COPY)` is generated. -/
theorem pointJ_mem :
    replicaJ Lf hdiag scale frt R Dr hlin r₀ c₀ ∈ (pointInput Lf hdiag scale frt R Dr hlin r₀ c₀).F₁.homSpan (.tensor strand strand) (.tensor pair strand) :=
  replicaJ_mem Lf hdiag scale frt R Dr hlin r₀ c₀

/-- The detector of grade zero of the one-dimensional frame. -/
local notation "Zp" => zXs (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
  (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)

/-- The frame input with no frame letters. -/
local notation "Up" => pointInput Lf hdiag scale frt R Dr hlin r₀ c₀

/-- **The generator of the family**: the colour wire. -/
def pointGens : Set (NaturalCat Zp) := {⟨wordRange (Up) pair strand⟩}

local notation "Sp" => pointGens Lf hdiag scale frt R Dr hlin r₀ c₀

theorem pointStrand_mem : (⟨wordRange (Up) pair strand⟩ : NaturalCat Zp) ∈ Sp := Set.mem_singleton _

theorem pointGens_mem : TcProp Zp Sp ⟨(zDetector (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)).obj⟩ :=
  zDetector_mem_pair (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀) Sp (Set.mem_singleton _)

/-- **The detector range of grade zero** at the one-dimensional frame. -/
def pointRanges : DetectorRanges Zp Sp :=
  zRanges (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀) Sp (pointGens_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointProbe_symm Lf hdiag scale frt R Dr hlin r₀ c₀)

/-- The pairing of the colour wire with its dual is the identity. -/
theorem pointPairing (x : Fin ((pointInput Lf hdiag scale frt R Dr hlin r₀ c₀).F₁.dim ())) :
    (pointInput Lf hdiag scale frt R Dr hlin r₀ c₀).Φ.duals.pair ()
      ((pointInput Lf hdiag scale frt R Dr hlin r₀ c₀).Φ.duals.pair () x) = x :=
  rfl

/-- **The detector of grade zero is its own conjugate** under the nested cup of two colour wires. -/
def pointDuals : CentralDuals (pointRanges Lf hdiag scale frt R Dr hlin r₀ c₀).tcRangeCentralLetters :=
  pairCentralDuals (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀) (pointPairing Lf hdiag scale frt R Dr hlin r₀ c₀) _
    (pointGens_mem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_symm Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointProbe_mate Lf hdiag scale frt R Dr hlin r₀ c₀)

/-- **A central unit component of `Tc`** at the one-dimensional frame. -/
theorem point_exists_centralUnit :
    ∃ o : 𝟙_ (NaturalComponent Zp Sp) ⟶ 𝟙_ (NaturalComponent Zp Sp),
      Fact (UnitProj (tcDagger Zp Sp) o) ∧ CentralUnit (tcDagger Zp Sp) o :=
  exists_tcCentralUnit (ambientRows _ _) (ambient_finiteDimensional _ _)
    (ambient_unit_ne_zero (frameUnit_ne_zero (frameN_pos (by rw [pointInput_m]; exact Nat.zero_le _))))

variable {o : 𝟙_ (NaturalComponent (zXs (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)) (pointGens Lf hdiag scale frt R Dr hlin r₀ c₀)) ⟶
    𝟙_ (NaturalComponent (zXs (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)) (pointGens Lf hdiag scale frt R Dr hlin r₀ c₀))}
  [Fact (UnitProj (tcDagger (zXs (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)) (pointGens Lf hdiag scale frt R Dr hlin r₀ c₀)) o)]

/-- The colour wire, compressed to the unit component `o`. -/
abbrev pointStrand : Corner (tcDagger Zp Sp) o :=
  Pair.cmp o (incl (tcDagger Zp Sp) (frameStrandTc (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)
    Sp (pointStrand_mem Lf hdiag scale frt R Dr hlin r₀ c₀)))

/-- **The pair data of the colour wire and the wire of grade zero** at a central unit component: the
isometry `√s (P_zero ⊗ 1)(1 ⊗ COPY)` from two colour wires to the wire of grade zero and a colour wire, the
four-cycle reordering two colour wires and the passage of the wire of grade zero. -/
theorem point_pair_data (hc : CentralUnit (tcDagger Zp Sp) o) :
    PairData (Ltr := Unit) (Corner.dagger (d := tcDagger Zp Sp) (o := o))
      (fun _ => pointStrand Lf hdiag scale frt R Dr hlin r₀ c₀ (o := o))
      (fun _ => Pair.cmp o ((pointRanges Lf hdiag scale frt R Dr hlin r₀ c₀).letter ())) :=
  zPairData (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀) Sp (pointStrand_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointGens_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointProbe_symm Lf hdiag scale frt R Dr hlin r₀ c₀) (pointJ_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pinchJ_cut _) (pinchJ_isometry _ (replica_diag Lf frt R)) hc

/-- **The colour wire is its own dual** in the corner of a unit component. -/
@[instance_reducible]
def pointSelfDual :
    ExactPairing (pointStrand Lf hdiag scale frt R Dr hlin r₀ c₀ (o := o))
      (pointStrand Lf hdiag scale frt R Dr hlin r₀ c₀ (o := o)) :=
  zSelfDual (pointCopy_mem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointUnit_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
    (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀) Sp (pointStrand_mem Lf hdiag scale frt R Dr hlin r₀ c₀)

/-- **The listed data of the ordinary branch at the one-dimensional frame**: at every central unit
component `o` of `Tc`, every link of `o` to a central projection of the reference (so that the corner is
realized over the corner of the reference by `cornerFunctor`), and every unitary inclusion of the colour wire
in remainders `Rm`, the listed data of the branch at the code `c` and the literals `L` within the integers
`prm` (`SkelSupply`). -/
def PointSkelSupply (sps : Branch → BranchSpec) (bnd : SkelInts → ℕ) (prm : PairInts) (c : SheetCode)
    (L : List ℝ) : Prop :=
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
    SkelSupply (cornerFunctor (cornerRefFrobenius hV) hl).ranges Rm D id_zeroRangeOf prm bnd
      ((sps .ordinaryOdd).valid c) ((sps .ordinaryOdd).tests c) (· = L)

/-- **The dimensions of the realization at the one-dimensional frame** (Theorem 43.9, Step 1): at a unit
component `o` of `Tc` linked to a central projection of the reference, the realization of the corner of `o`
by the corner functor has a reference of dimension at most one, the colour wire on at most `n` coordinates
and the wire of grade zero on at most `n²`, for the order `n` of the power. -/
theorem point_link_dims {r : ℕ} {V : Matrix (Fin (Up).N) (Fin r) ℂ}
    (hV : CornerData (cornerAlg ((Up).B.frame_corner (Up).D (Up).m)) V)
    {hp : V * Vᴴ ∈ cornerAlg ((Up).B.frame_corner (Up).D (Up).m)}
    (hl : CornerLink (towerR (realization Up) (envDetector Up pair) Zp Sp) o hp) :
    (cornerRefFrobenius hV).k ≤ 1 ∧
      Fintype.card ((cornerFunctor (cornerRefFrobenius hV) hl).obj
        (pointStrand Lf hdiag scale frt R Dr hlin r₀ c₀ (o := o))).bim.ι ≤ (Lf.replicaMat R).order ∧
      Fintype.card ((cornerFunctor (cornerRefFrobenius hV) hl).obj
        (Pair.cmp o ((pointRanges Lf hdiag scale frt R Dr hlin r₀ c₀).letter ()))).bim.ι ≤ (Lf.replicaMat R).order ^ 2 := by
  have hN := pointInput_N Lf hdiag scale frt R Dr hlin r₀ c₀
  refine ⟨(cornerRefFrobenius_k_le _ hV).trans (refFrobenius_k_le_one (pointInput_m Lf hdiag scale frt R Dr hlin r₀ c₀)), ?_, ?_⟩
  · refine (card_cornerStrand_le (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
      (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀) Sp hl
      (pointStrand_mem Lf hdiag scale frt R Dr hlin r₀ c₀)).trans ?_
    have hS : Fintype.card (Word.Index (Up).F₁.dim strand) = (Lf.replicaMat R).order := Fintype.card_fin _
    rw [hS, hN, one_mul]
  · refine (card_cornerDetector_le (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
      (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀) Sp hl
      (pointGens_mem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_symm Lf hdiag scale frt R Dr hlin r₀ c₀) ()).trans ?_
    have hP2 : Fintype.card (Word.Index (Up).F₁.dim pair) = (Lf.replicaMat R).order * (Lf.replicaMat R).order := by
      rw [show Fintype.card (Word.Index (Up).F₁.dim pair) =
        Fintype.card (Fin (Lf.replicaMat R).order × Fin (Lf.replicaMat R).order) from rfl, Fintype.card_prod,
        Fintype.card_fin]
    rw [hP2, hN, one_mul, sq]

/-- **The detector data of the ordinary branch at the one-dimensional frame** (Theorem 43.9, Step 1):
`DetectorSupplyC` at integers `prm` with one generator, reference dimension at least one and bimodule
dimension at least the order `n` of the power, from the listed data of the branch at this frame. In
`DetectorSupplyC` the wire of grade zero is bounded by `prm.2.1 ^ 2`; its realization has at most `n²`
coordinates (`point_link_dims`). -/
theorem pointInput_supply {sps : Branch → BranchSpec} {bnd : SkelInts → ℕ} {c : SheetCode} {L : List ℝ}
    (prm : PairInts) (h1 : 1 ≤ prm.1) (hK : 1 ≤ prm.2.2.1) (hkp : prm.2.2.1 ≤ prm.2.1)
    (hp : (Lf.replicaMat R).order ≤ prm.2.1)
    (hskel : PointSkelSupply Lf hdiag scale frt R Dr hlin r₀ c₀ sps bnd prm c L) :
    DetectorSupplyC.{1, 0} sps .ordinaryOdd bnd prm c L := by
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
    by simpa using h1, hk1.trans hK, hkp, fun _ => hstrand.trans hp,
    fun _ => hz.trans (by rw [sq]; exact Nat.mul_le_mul hp hp), fun D' κ hκ Rm hw => hskel o hc hV hl D' κ hκ Rm hw⟩

end SymPlGH.Paper.OddMomentSharp
