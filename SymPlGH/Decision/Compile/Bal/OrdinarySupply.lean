module

public import SymPlGH.Decision.Compile.Bal.OrdinaryBounds
public import SymPlGH.Decision.Compile.Bal.OrdinaryCentral
public import SymPlGH.Decision.Bounded.PairSkel
public import SymPlGH.Decision.Compile.Bal.TowerChart
public import SymPlGH.Decision.Compile.Bal.OrdPal.ReplicaNormal

/-!
# The detector data of the ordinary branch at the replica of a normal form

Sections 43 and 17, Lemma 43.6 and Theorem 45.2.

At the frame input of the replica of a normal lift (`replicaFrameInput`), the frame ambient with its row states,
finite Hom spaces and orthogonal sums, the detector of the pair with its detector ranges and conjugates, a
central unit component `o` of `Tc`, the corner of `o` realized over the corner of the reference of the frame by
the corner functor of a link of `o` (`exists_cornerLink`, `cornerFunctor`), the strand as the single self-dual
generator with its pair data, and the dimension bounds of Theorem 43.9 give all the data `DetectorSupplyC` asks for
except the listed data of the branch at that realization and at the unitary inclusions of the strand in
remainders (`ReplicaSkelSupply`). The corner functor realizes the compressed strand and detector on at most
`N · |A|` and `N · |A A|` coordinates (`card_cornerStrand_le`, `card_cornerDetector_le`). The bounds are read off
the order `n` of the replica lift: the reference has dimension at most `N = (k - 1)! ≤ n!`, the strand is
realized on at most `n! · n` coordinates and the detector on at most `(n! · n)²` (`replica_detectorSupplyC`).

At a normal form of a sheet of the ordinary branch whose scaled entries are `l`-th roots of unity the mixed replica
has the digits `ordDigits` (`ordDeg c` digits) and order at most `ordQ c`, so the integers `ordParams (ints c)` bound it
whenever the bound `q` of `ints c` is at least `ordQ c`
(`ordinary_hrows`, the hypothesis `hrows` of `ordinary_branchCompleteC_of_rows_rep`). With the bounded pair theorem
`pair_shapeDataC`, the ordinary branch is complete at the size `ordSize pairNorm ints` given the listed data at the
replica of every normal form (`OrdinarySkelSupply`, `ordinary_branchCompleteC_of_replica`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Assembly
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.FrameCat
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)
open SymPlGH.Evaluation.Ordinary SymPlGH.FiniteType SymPlGH.Decision.ReplicaDatum
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Decision.Branch
open SymPlGH.Tensor.Symmetry SymPlGH.GHStatement
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

section FrameBounds

variable {U : FrameCat.Input} {P : Word.Mat U.F₁.dim pair pair} (hP : P ∈ U.F₁.homSpan pair pair)
  (hPP : P ⬝ P = P) (hPs : Pᴴ = P) (gens : Set (NaturalCat (zXs hP hPP hPs)))
  {o : 𝟙_ (NaturalComponent (zXs hP hPP hPs) gens) ⟶ 𝟙_ (NaturalComponent (zXs hP hPP hPs) gens)}
  [Fact (UnitProj (tcDagger (zXs hP hPP hPs) gens) o)] {r : ℕ} {V : Matrix (Fin U.N) (Fin r) ℂ}
  {hV : CornerData (cornerAlg (U.B.frame_corner U.D U.m)) V} {hp : V * Vᴴ ∈ cornerAlg (U.B.frame_corner U.D U.m)}
  (hl : CornerLink (towerR (realization U) (envDetector U pair) (zXs hP hPP hPs) gens) o hp)

/-- **The compressed strand is realized on at most `N · |A|` coordinates** by the corner functor of a link of a
central unit component of `Tc` at the frame ambient. -/
theorem card_cornerStrand_le (hA : (⟨wordRange U pair strand⟩ : NaturalCat (zXs hP hPP hPs)) ∈ gens) :
    Fintype.card ((cornerFunctor (cornerRefFrobenius hV) hl).obj
      (Pair.cmp o (incl _ (frameStrandTc hP hPP hPs gens hA)))).bim.ι ≤
      U.N * Fintype.card (Word.Index U.F₁.dim strand) :=
  (card_robj_le (towerR (realization U) (envDetector U pair) (zXs hP hPP hPs) gens) _).trans
    (ambient_wordRange_card_le U pair strand)

/-- **The compressed detector is realized on at most `N · |A A|` coordinates** by the corner functor of a link
of a central unit component of `Tc` at the frame ambient. -/
theorem card_cornerDetector_le (hmem : TcProp (zXs hP hPP hPs) gens ⟨(zDetector hP hPP hPs).obj⟩)
    (hsymm : (U.Φ.passage.c pair pair ⬝ U.Φ.passage.c pair pair) ⬝ (P ⊗ₖ P) = P ⊗ₖ P) (x : Unit) :
    Fintype.card ((cornerFunctor (cornerRefFrobenius hV) hl).obj
      (Pair.cmp o ((zRanges hP hPP hPs gens hmem hsymm).letter x))).bim.ι ≤
      U.N * Fintype.card (Word.Index U.F₁.dim pair) :=
  (card_robj_le (towerR (realization U) (envDetector U pair) (zXs hP hPP hPs) gens) _).trans
    (ambient_zDetector_card_le hP hPP hPs)

end FrameBounds

section Replica

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : OrdinaryFRT M) (R : Lf.ReplicaDigits) {x₀ : Fin (copyCoordinates (replicaKin Lf hdiag scale frt R)).k}
  (Dr : PhysicalRule (replicaKin Lf hdiag scale frt R) _ x₀) (hlin : Dr.IsLinear) (r₀ : ℕ) (c₀ : ℂ)

/-- The detector of the frame ambient of the replica. -/
local notation "Zr" => zXs (replicaProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
  (replicaProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (replicaProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)

/-- The generators of `Tc` at the frame ambient of the replica: the strand. -/
local notation "Sr" => replicaGens Lf hdiag scale frt R Dr hlin r₀ c₀

/-- The frame input of the replica. -/
local notation "Ur" => replicaFrameInput Lf hdiag scale frt R Dr hlin r₀ c₀

/-- **The listed data of the ordinary branch at the replica** (Theorems 43.9 and 45.2): at every central unit
component `o` of `Tc` at the frame ambient of the replica, every link of `o` to a central projection of the
reference of the frame (so that the corner is realized over the corner of the reference by `cornerFunctor`), and
every unitary inclusion of the strand in remainders `Rm`, the listed data of the branch at the code `c` and the
literals `L` within the integers `prm` (`SkelSupply`). -/
def ReplicaSkelSupply (sps : Branch → BranchSpec) (bnd : SkelInts → ℕ) (prm : PairInts) (c : SheetCode)
    (L : List ℝ) : Prop :=
  ∀ (o : 𝟙_ (NaturalComponent Zr Sr) ⟶ 𝟙_ (NaturalComponent Zr Sr)) [Fact (UnitProj (tcDagger Zr Sr) o)]
    (_ : CentralUnit (tcDagger Zr Sr) o)
    {r : ℕ} {V : Matrix (Fin (Ur).N) (Fin r) ℂ} (hV : CornerData (cornerAlg ((Ur).B.frame_corner (Ur).D (Ur).m)) V)
    {hp : V * Vᴴ ∈ cornerAlg ((Ur).B.frame_corner (Ur).D (Ur).m)}
    (hl : CornerLink (towerR (realization Ur) (envDetector Ur pair) Zr Sr) o hp)
    (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Zr Sr) (o := o))) (κ : Type) (_ : Fintype κ)
    (Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Zr Sr) (o := o))),
    (∀ _ : Unit, ∃ (i : κ) (w : incl (Corner.dagger (d := tcDagger Zr Sr) (o := o))
        (Pair.cmp o (incl _ (frameStrandTc _ _ _ Sr (replica_strand_mem Lf hdiag scale frt R Dr hlin r₀ c₀)))) ⟶
          Rm i),
      IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Zr Sr) (o := o))) w) →
    SkelSupply (cornerFunctor (cornerRefFrobenius hV) hl).ranges Rm D id_zeroRangeOf prm bnd
      ((sps .ordinaryOdd).valid c) ((sps .ordinaryOdd).tests c) (· = L)

/-- **The detector data of the ordinary branch at the replica** (for Theorem 43.9): `DetectorSupplyC` at the
frame ambient of the replica, at integers `prm` with one generator, reference dimension at least `n!` and
bimodule dimension at least `n! · n` for the order `n` of the replica lift, from the listed data of the branch
at the replica. -/
theorem replica_detectorSupplyC {sps : Branch → BranchSpec} {bnd : SkelInts → ℕ} {c : SheetCode} {L : List ℝ}
    (prm : PairInts) (h1 : 1 ≤ prm.1) (hK : (Lf.replicaMat R).order.factorial ≤ prm.2.2.1)
    (hkp : prm.2.2.1 ≤ prm.2.1) (hp : (Lf.replicaMat R).order.factorial * (Lf.replicaMat R).order ≤ prm.2.1)
    (hskel : ReplicaSkelSupply Lf hdiag scale frt R Dr hlin r₀ c₀ sps bnd prm c L) :
    DetectorSupplyC.{1, 0} sps .ordinaryOdd bnd prm c L := by
  obtain ⟨o, ho, hc⟩ := replica_exists_centralUnit Lf hdiag scale frt R Dr hlin r₀ c₀
  obtain ⟨r, V, hV, hpV, hl⟩ := exists_cornerLink (towerR (realization Ur) (envDetector Ur pair) Zr Sr) o
  have hN : (Ur).N ≤ (Lf.replicaMat R).order.factorial := by
    rw [frameN_full _ rfl]
    exact Nat.factorial_le ((Nat.sub_le _ _).trans (replica_k_le Lf hdiag scale frt R Dr hlin r₀ c₀))
  have hstrand : Fintype.card ((cornerFunctor (cornerRefFrobenius hV) hl).obj
      (Pair.cmp o (incl _ (frameStrandTc _ _ _ Sr (replica_strand_mem Lf hdiag scale frt R Dr hlin r₀ c₀))))).bim.ι ≤
      prm.2.1 := by
    refine (card_cornerStrand_le (replicaProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
      (replicaProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (replicaProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀) Sr hl
      (replica_strand_mem Lf hdiag scale frt R Dr hlin r₀ c₀)).trans ?_
    have hS : Fintype.card (Word.Index (Ur).F₁.dim strand) = (Lf.replicaMat R).order := Fintype.card_fin _
    rw [hS]
    exact (Nat.mul_le_mul_right _ hN).trans hp
  have hz : ∀ x : Unit, Fintype.card ((cornerFunctor (cornerRefFrobenius hV) hl).obj
      (Pair.cmp o ((replicaRanges Lf hdiag scale frt R Dr hlin r₀ c₀).letter x))).bim.ι ≤ prm.2.1 * prm.2.1 := by
    intro x
    refine (card_cornerDetector_le (replicaProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
      (replicaProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (replicaProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀) Sr hl
      (replicaGens_mem Lf hdiag scale frt R Dr hlin r₀ c₀) (replicaProbe_symm Lf hdiag scale frt R Dr hlin r₀ c₀)
      x).trans ?_
    have hP2 : Fintype.card (Word.Index (Ur).F₁.dim pair) = (Lf.replicaMat R).order * (Lf.replicaMat R).order := by
      rw [show Fintype.card (Word.Index (Ur).F₁.dim pair) =
        Fintype.card (Fin (Lf.replicaMat R).order × Fin (Lf.replicaMat R).order) from rfl, Fintype.card_prod,
        Fintype.card_fin]
    rw [hP2, ← Nat.mul_assoc]
    exact Nat.mul_le_mul ((Nat.mul_le_mul_right _ hN).trans hp)
      ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans hp)
  exact ⟨Ambient Ur pair, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ambientDagger Ur pair, ambientRows Ur pair, ambient_finiteDimensional Ur pair, Unit, Zr, Sr,
    ambient_sums (replicaProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
      (replicaProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (replicaProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀),
    replicaRanges Lf hdiag scale frt R Dr hlin r₀ c₀, replicaDuals Lf hdiag scale frt R Dr hlin r₀ c₀, o, ho, hc,
    cornerAlg hV, inferInstance, inferInstance, inferInstance, cornerRefFrobenius hV,
    cornerFunctor (cornerRefFrobenius hV) hl, Unit, inferInstance, inferInstance, fun _ => (),
    fun _ => Pair.cmp o (incl _ (frameStrandTc _ _ _ Sr (replica_strand_mem Lf hdiag scale frt R Dr hlin r₀ c₀))),
    replicaPairData Lf hdiag scale frt R Dr hlin r₀ c₀ hc, fun _ => replicaSelfDual Lf hdiag scale frt R Dr hlin r₀ c₀,
    by simpa using h1, ((cornerRefFrobenius_k_le _ hV).trans ((refFrobenius_k_le _).trans hN)).trans hK, hkp,
    fun _ => hstrand, hz, fun D' κ hκ Rm hw => hskel o hc hV hl D' κ hκ Rm hw⟩

end Replica

/-- **The listed data of the ordinary branch at the replica of every normal form** (for Theorem 43.9): at
every code of the branch denoting a sheet at FRT and every normal form of the sheet presented over a number field of
degree at most `ordL c` (a matrix `M` whose entries are `μ ≠ 0` times the entries of the sheet, a lift `Lf` of `M`
with scale one and core diagonal one, `M` at FRT, its entries `l`-th roots of unity), the listed data of the branch
at the mixed replica with the digits `ordDigits c Lf _ _ _` within the integers `ordParams (ints c)`, for some linear
physical rule and reference odd residue (`ReplicaSkelSupply`). -/
def OrdinarySkelSupplyAt (sps : Branch → BranchSpec) (bnd : SkelInts → ℕ) (ints : SheetCode → OrdInts) : Prop :=
  ∀ (c : SheetCode) {q : ℕ} (P : Presentation q) (L : List ℝ), branchOf c = .ordinaryOdd →
    Denotes c (.ordinary P) → (EdgeProblem.ordinary P).IsSheet → (EdgeProblem.ordinary P).FRT →
    Described c (.ordinary P) L →
    ∀ {K : Type} [Field K] [NumberField K] (_ : Module.finrank ℚ K ≤ OrdPal.ordLAt pf c) (ι : K →+* ℂ)
      (M : Matrix (Fin q) (Fin q) K) (μ : ℂ) (_ : μ ≠ 0)
      (_ : ∀ x y, ι (M x y) = μ * P.field.complexEmbedding (P.interaction.table x y))
      (Lf : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
      (frt : OrdinaryFRT M) (hroot : ∀ x y, ι (M x y) ^ OrdPal.ordLAt pf c = 1),
      ∃ (x₀ : Fin (copyCoordinates (replicaKin Lf hdiag scale frt (ordDigitsAt pf c Lf hdiag scale hroot))).k)
        (Dr : PhysicalRule (replicaKin Lf hdiag scale frt (ordDigitsAt pf c Lf hdiag scale hroot)) _ x₀)
        (hlin : Dr.IsLinear) (r₀ : ℕ) (c₀ : ℂ),
        ReplicaSkelSupply Lf hdiag scale frt (ordDigitsAt pf c Lf hdiag scale hroot) Dr hlin r₀ c₀ sps bnd
          (ordParams (ints c)) c L

/-- `OrdinarySkelSupplyAt` at the period of the procedure. -/
abbrev OrdinarySkelSupply := @OrdinarySkelSupplyAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

/-- **The detector data of the ordinary branch at every normal form** (for Theorem 43.9):
the hypothesis `hrows` of `ordinary_branchCompleteC_of_rows_rep` at integers `ints` whose bound `q` is at least
`ordQ`, from the listed data of the branch at the replica of every normal form. -/
theorem ordinary_hrowsAt {sps : Branch → BranchSpec} {bnd : SkelInts → ℕ} (ints : SheetCode → OrdInts)
    (hQ : ∀ c, ordQAt pf c ≤ (ints c).2.1) (hskel : OrdinarySkelSupplyAt pf sps bnd ints)
    (c : SheetCode) {q : ℕ} (P : Presentation q) (L : List ℝ) (hb : branchOf c = .ordinaryOdd)
    (hd : Denotes c (.ordinary P)) (hS : (EdgeProblem.ordinary P).IsSheet) (hF : (EdgeProblem.ordinary P).FRT)
    (hL : Described c (.ordinary P) L) (s : P.field.K) (hs : s ≠ 0)
    (Lf : OrdinaryLift fun x y => P.field.complexEmbedding ((s • Matrix.of P.interaction.table) x y))
    (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1) (frt : OrdinaryFRT (s • Matrix.of P.interaction.table))
    (hroot : ∀ x y, P.field.complexEmbedding ((s • Matrix.of P.interaction.table) x y) ^ OrdPal.ordLAt pf c = 1) :
    DetectorSupplyC.{1, 0} sps .ordinaryOdd bnd (ordParams (ints c)) c L := by
  obtain ⟨K, _, _, ι, M, hfin, hM⟩ := OrdPal.exists_rootPresentation (lt_trans Nat.zero_lt_one (ordL_one_ltAt pf c))
    (fun x y => P.field.complexEmbedding ((s • Matrix.of P.interaction.table) x y)) hroot
  have hμ : P.field.complexEmbedding s ≠ 0 := (map_ne_zero _).mpr hs
  have hMs : ∀ x y, ι (M x y) = P.field.complexEmbedding s * P.field.complexEmbedding (P.interaction.table x y) :=
    fun x y => by rw [hM, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, map_mul]
  have hmap : M.map ι = (s • Matrix.of P.interaction.table).map P.field.complexEmbedding :=
    Matrix.ext fun x y => hM x y
  have frt' : OrdinaryFRT M :=
    (ordinaryFRT_map_iff M ι).mp (hmap ▸ (ordinaryFRT_map_iff _ P.field.complexEmbedding).mpr frt)
  have hroot' : ∀ x y, ι (M x y) ^ OrdPal.ordLAt pf c = 1 := fun x y => by rw [hM]; exact hroot x y
  let Lf' : OrdinaryLift fun x y => ι (M x y) := OrdPal.ordinaryLiftCongr Lf hM
  obtain ⟨x₀, Dr, hlin, r₀, c₀, hsk⟩ := hskel c P L hb hd hS hF hL hfin ι M _ hμ hMs Lf' hdiag scale frt' hroot'
  have hn : (Lf'.replicaMat (ordDigitsAt pf c Lf' hdiag scale hroot')).order ≤ (ints c).2.1 :=
    (replica_order_le_ordQAt pf hd hs Lf (ordDigitsAt pf c Lf hdiag scale hroot) rfl).trans (hQ c)
  exact replica_detectorSupplyC Lf' hdiag scale frt' _ Dr hlin r₀ c₀ (ordParams (ints c)) le_rfl
    (Nat.factorial_le hn) (ordDimK_le_ordDimP (ints c).2.1) (Nat.mul_le_mul (Nat.factorial_le hn)
      (hn.trans (le_max_right 1 _))) hsk

/-- **Bounded completeness of the ordinary branch from the listed data at the replica** (for
Theorem 43.9): with the bounded pair theorem without a simple unit (`pair_shapeDataC`), the ordinary
branch is complete at the size `ordSize pairNorm ints`, for integers `ints` whose bound `q` is at least `ordQ`,
given the listed data of the branch at the replica of every normal form. -/
theorem ordinary_branchCompleteC_of_replicaAt {sps : Branch → BranchSpec} {spec : Branch → BoundedSpec}
    (ints : SheetCode → OrdInts) (hints : Computable ints) (hQ : ∀ c, ordQAt pf c ≤ (ints c).2.1)
    (he : spec .ordinaryOdd = ofBranchSpec (sps .ordinaryOdd) (ordSize pairNorm ints)
      (ordSize_computable pairNorm_computable hints))
    (hskel : OrdinarySkelSupplyAt pf sps pairBnd ints) : BranchCompleteB spec .ordinaryOdd :=
  ordinary_branchCompleteC_of_rows_repAt.{1, 0} pf pairNorm pairBnd pairNorm_computable ints hints he pair_shapeDataC
    (ordinary_hrowsAt pf ints hQ hskel)

/-- `ordinary_branchCompleteC_of_replicaAt` at the period of the procedure. -/
theorem ordinary_branchCompleteC_of_replica {sps : Branch → BranchSpec} {spec : Branch → BoundedSpec}
    (ints : SheetCode → OrdInts) (hints : Computable ints) (hQ : ∀ c, ordQ c ≤ (ints c).2.1)
    (he : spec .ordinaryOdd = ofBranchSpec (sps .ordinaryOdd) (ordSize pairNorm ints)
      (ordSize_computable pairNorm_computable hints))
    (hskel : OrdinarySkelSupply sps pairBnd ints) : BranchCompleteB spec .ordinaryOdd :=
  ordinary_branchCompleteC_of_replicaAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (sps := sps) (spec := spec) (ints := ints) (hints := hints) (hQ := hQ) (he := he) (hskel := hskel)

end SymPlGH.Decision.Compile.Bal
