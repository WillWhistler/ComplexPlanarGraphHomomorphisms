module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPresentSquare
public import SymPlGH.Evaluation.Odd.Record.PresentWhisker
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentRight
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastNative
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCable
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The per-lift identity of the projection rule at the cell (Section 15)

Lemma 15.16 (the passage of `X^c` through this object uses its passage through `A` and then through `T`;
`(A X^c) (x)_A F_A(T) = X^c (x)_(K') F_A(T)`; the two free presentations carry the identity back to `A`),
Lemmas 13.19 and 15.17.

At the cell, for the vacuum lift `x` and a word `V` beside the cell word of the new points:

* `cellLiftGV`, `cellLiftGV_leftLin`: the transported passage of the strand of `x` through `V`, on the pairs of
  coordinates; it commutes with the left multiplications of the reference;
* `cellLiftLc`: **the merged passage of the lift through `V` beside the cell word**, the left tensor rule of the merged
  copies through the passage `Π′` of the cell word (`cellWordPass`);
* `cellLiftLc_present`: **the presentation carries it to the realization along the chain** (C3,
  `adjoinedPresentReg_realizeMat_of`): `Lc (i_R ⊗ 1) = (ι ⊗ 1) RG`, `ι = i_R ⊗ 1_V`;
* `cellLift_present`: **the per-lift identity**: a cable `Lc (Old ⊗ 1_V)` through the cell word and `V`, with
  `Old (1 ⊗ i_R) = (i_R ⊗ 1) EF` (C2), carries `1 ⊗ ι` to `(ι ⊗ 1) (RG (EF ⊗ 1_V))`;
* `cellLift_square`: **the per-lift square**: if that cable is natural for the compression `J′` of the lift of a
  full-power representative `Gm` with restriction `Jp`, then `RG (EF ⊗ 1_V)` is natural for `Jp`;
* `cellPinOldW`, `cellPin_square`: **the pin cable of the lift through the cell word of the new points and `V`**
  (the cell word read at the pins, `V` at the cell pair), and the per-lift square for it, with C2 (`CellC2`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record


without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.PcY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.LiftsY_2

without_info_trees
open scoped Notation.URealY_2

without_info_trees
open scoped Notation.FixY_2

without_info_trees
open scoped Notation.HutY_2

without_info_trees
open scoped Notation.StrandY_2

without_info_trees
open scoped Notation.bw

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.VacY

without_info_trees
open scoped Notation.Xc

without_info_trees
open scoped Notation.Wv

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The transported passage of a strand `A` through a word** `V`, the passage `g : A ⊗ V ⟶ V ⊗ A`, on the pairs of
coordinates. -/
def strandGV (A V : Detectors.Alpha.AWords (LObjY)) (g : A ⊗ V ⟶ V ⊗ A) :
    Matrix (Fin Y.O.k × (Wv V × Wv A)) (Fin Y.O.k × (Wv A × Wv V)) ℂ :=
  reix (cellAppendEquiv Y A V).symm (cellAppendEquiv Y V A).symm ((CTY) g)

/-- The transported passage of a strand commutes with the left multiplications of the reference. -/
theorem strandGV_leftLin {A V : Detectors.Alpha.AWords (LObjY)} {g : A ⊗ V ⟶ V ⊗ A} (hg : g.hom ∈ (EActY).actual) :
    LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (strandGV Y A V g) :=
  leftLin_reix (realNat_leftLin Y hg) _ _

/-- The passages of the strand of a vacuum lift of the cell through words are actual. -/
theorem cellLiftPass_actual (x : Bool) (V : Detectors.Alpha.AWords (LObjY)) :
    ((StrandY x).pass V).hom ∈ (EActY).actual :=
  Detectors.Alpha.liftVacPassages_actual (D := ExtCY) (S := (ExtCY).side)
    (side := id) (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY)
    (fun k => ((URealY) k).unit_retract) (FixY) (HutY) Y.vacLaw (VacY) x V

/-- **The transported passage of the strand of the vacuum lift `x` through a word**, on the pairs of coordinates. -/
abbrev cellLiftGV (x : Bool) (V : Detectors.Alpha.AWords (LObjY)) :
    Matrix (Fin Y.O.k × (Wv V × Xc x)) (Fin Y.O.k × (Xc x × Wv V)) ℂ :=
  strandGV Y (cellLiftLetter Y x) V ((StrandY x).pass V)

/-- The transported passage of a strand commutes with the left multiplications of the reference. -/
theorem cellLiftGV_leftLin (x : Bool) (V : Detectors.Alpha.AWords (LObjY)) :
    LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (cellLiftGV Y x V) :=
  strandGV_leftLin Y (cellLiftPass_actual Y x V)

section Frame


without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "TAY" => Fine.wordTy (YB) (FrameChain.newCellWord S.outer G M Cc (fun t => (CBaseY) (Sw t)))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "KY" => Fin Y.O.k × ((Σ t, Cc.X (Sum.inr t)) → S.outer.X false × S.outer.X true)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "iRY" => FrameChain.adjoinedPresentReg S.outer G M Cc Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R''

without_info_trees
variable {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ) (M : FrobMixedCrossing S.outer.toFrob G)
  (Cc : (S.outer.toFrob.sum G M).Coords) {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (emb : ∀ t, Matrix (I t) (G.code t).H ℂ) (Sw : τ → Detectors.Alpha.AWords (LObjY))
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  {k' : ℕ} (R'' : Cc.FrameResolution k')

/-- **The merged passage of a strand `A` through a word beside the cell word of the new points**: the left tensor rule
of the merged copies of its transported passage `g` through the passage `Π′` of the cell word, on the coordinates of
the cable. -/
def strandLc (A V : Detectors.Alpha.AWords (LObjY)) (g : A ⊗ V ⟶ V ⊗ A) :
    Matrix (((KY) × ((TAY) × Wv V)) × Wv A) (((KY) × (TAY)) × (Wv A × Wv V)) ℂ :=
  (openWhiskerLeft (FrameChain.cellWordPass S.outer G M Cc Y.O (PcY) (fun t => (CBaseY) (Sw t)))
    (mergedMap (mergeCoord S.outer Y.O (Σ t, Cc.X (Sum.inr t)) (Cc).newEnum) (strandGV Y A V g))).submatrix
    (fun p => (p.1.1, (p.1.2.1, (p.1.2.2, p.2)))) (Equiv.prodAssoc _ _ _)

/-- **The realization along the chain of the transported passage of a strand through a word**, on the coordinates of
the cable. -/
def strandRG (A V : Detectors.Alpha.AWords (LObjY)) (g : A ⊗ V ⟶ V ⊗ A) :
    Matrix ((Fin k' × Wv V) × Wv A) (Fin k' × (Wv A × Wv V)) ℂ :=
  ((FrameChain.frameChainOf S.outer G M Cc Y.O R'').realizeMat (strandGV Y A V g)).submatrix
    (Equiv.prodAssoc _ _ _) id

/-- The presentation beside a strand, on the right. -/
def strandPresentR (A : Detectors.Alpha.AWords (LObjY)) : Matrix (Wv A × ((KY) × (TAY))) (Wv A × Fin k') ℂ :=
  (1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ (iRY)

/-- The presentation beside a strand, on the left. -/
def strandPresentL (A : Detectors.Alpha.AWords (LObjY)) : Matrix (((KY) × (TAY)) × Wv A) (Fin k' × Wv A) ℂ :=
  (iRY) ⊗ₖ (1 : Matrix (Wv A) (Wv A) ℂ)

/-- The presentation beside a word, beside a strand on the right. -/
def strandPresentWR (A V : Detectors.Alpha.AWords (LObjY)) :
    Matrix (Wv A × ((KY) × ((TAY) × Wv V))) (Wv A × (Fin k' × Wv V)) ℂ :=
  (1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ presentW (W := Wv V) (iRY)

/-- The presentation beside a word, beside a strand on the left. -/
def strandPresentWL (A V : Detectors.Alpha.AWords (LObjY)) :
    Matrix (((KY) × ((TAY) × Wv V)) × Wv A) ((Fin k' × Wv V) × Wv A) ℂ :=
  presentW (W := Wv V) (iRY) ⊗ₖ (1 : Matrix (Wv A) (Wv A) ℂ)

/-- **The presentation carries the merged passage of a strand to its realization along the chain** (Lemma 15.16):
`Lc (i_R ⊗ 1) = (ι ⊗ 1) RG`. -/
theorem strandLc_present (hm : FrameChain.RelMixOpened S.outer G M (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    {A V : Detectors.Alpha.AWords (LObjY)} {g : A ⊗ V ⟶ V ⊗ A} (hg : g.hom ∈ (EActY).actual) :
    strandLc Y G M Cc Sw A V g * ((iRY) ⊗ₖ (1 : Matrix (Wv A × Wv V) (Wv A × Wv V) ℂ)) =
      strandPresentWL Y G M Cc emb Sw eI R'' A V * strandRG Y G M Cc R'' A V g :=
  openWhiskerLeft_presentW _ _ _ _ (openWhiskerLeft_present _ _ _ _
    (FrameChain.adjoinedPresentReg_realizeMat_of S.outer G M Cc Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI hm R''
      (strandGV_leftLin Y hg)))

/-- **The cable of a strand through the cell word and a word, from a cable through the cell word**: the merged
passage of the strand through `V` after the cable `Old` beside `V`. -/
def strandCableW (A V : Detectors.Alpha.AWords (LObjY)) (g : A ⊗ V ⟶ V ⊗ A)
    (Old : Matrix (((KY) × (TAY)) × Wv A) (Wv A × ((KY) × (TAY))) ℂ) :
    Matrix (((KY) × ((TAY) × Wv V)) × Wv A) (Wv A × ((KY) × ((TAY) × Wv V))) ℂ :=
  strandLc Y G M Cc Sw A V g * (cableBesideW (W := Wv V) Old).submatrix id
    ((Equiv.refl _).prodCongr (Equiv.prodAssoc (KY) (TAY) (Wv V))).symm

/-- **The per-strand identity** (Section 15): the cable `strandCableW A V g Old`, with `Old (1 ⊗ i_R) = (i_R ⊗ 1) EF`
(C2), carries `1 ⊗ ι` to `(ι ⊗ 1) (RG (EF ⊗ 1_V))`, `ι = i_R ⊗ 1_V`. -/
theorem strand_present (hm : FrameChain.RelMixOpened S.outer G M (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    {A V : Detectors.Alpha.AWords (LObjY)} {g : A ⊗ V ⟶ V ⊗ A} (hg : g.hom ∈ (EActY).actual)
    {Old : Matrix (((KY) × (TAY)) × Wv A) (Wv A × ((KY) × (TAY))) ℂ} {EF : Matrix (Fin k' × Wv A) (Wv A × Fin k') ℂ}
    (hC : Old * strandPresentR Y G M Cc emb Sw eI R'' A = strandPresentL Y G M Cc emb Sw eI R'' A * EF) :
    strandCableW Y G M Cc Sw A V g Old * strandPresentWR Y G M Cc emb Sw eI R'' A V =
      strandPresentWL Y G M Cc emb Sw eI R'' A V * (strandRG Y G M Cc R'' A V g * cableBesideW (W := Wv V) EF) :=
  by
  classical
  exact liftCable_present (iRY) (Pre := 1) (by rw [Matrix.one_mul]; rfl)
    (strandLc_present Y G M Cc emb Sw eI R'' hm hg) hC (Matrix.one_mul _)

/-- The compression of the lift beside a strand, on the right. -/
def strandCompressR (A V : Detectors.Alpha.AWords (LObjY))
    (Gm : Matrix (Cc.frameCode.H × Wv V) (Cc.frameCode.H × Wv V) ℂ) :
    Matrix (Wv A × ((KY) × ((TAY) × Wv V))) (Wv A × ((KY) × ((TAY) × Wv V))) ℂ :=
  (1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ pairsCompressAssoc S.outer Y.O (Σ t, Cc.X (Sum.inr t)) (Cc).newEnum
    (FrameChain.adjoinedLift S.outer G M Cc Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI Gm)

/-- The compression of the lift beside a strand, on the left. -/
def strandCompressL (A V : Detectors.Alpha.AWords (LObjY))
    (Gm : Matrix (Cc.frameCode.H × Wv V) (Cc.frameCode.H × Wv V) ℂ) :
    Matrix (((KY) × ((TAY) × Wv V)) × Wv A) (((KY) × ((TAY) × Wv V)) × Wv A) ℂ :=
  pairsCompressAssoc S.outer Y.O (Σ t, Cc.X (Sum.inr t)) (Cc).newEnum
    (FrameChain.adjoinedLift S.outer G M Cc Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI Gm) ⊗ₖ
    (1 : Matrix (Wv A) (Wv A) ℂ)

/-- **The per-strand square** (Lemma 15.16 at `K′` carried back): if the cable `strandCableW A V g Old` is
natural for the compression `J′` of the lift of a full-power representative `Gm` with restriction `Jp`, the map
`RG (EF ⊗ 1_V)` is natural for `Jp`. -/
theorem strand_square (hm : FrameChain.RelMixOpened S.outer G M (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1) {A V : Detectors.Alpha.AWords (LObjY)} {g : A ⊗ V ⟶ V ⊗ A}
    (hg : g.hom ∈ (EActY).actual)
    {c : Matrix (Wv V × Cc.frameCode.H) (Cc.frameCode.H × Wv V) ℂ} {Jp : Matrix (Fin k' × Wv V) (Fin k' × Wv V) ℂ}
    {Gm : Matrix (Cc.frameCode.H × Wv V) (Cc.frameCode.H × Wv V) ℂ} (hG : FullPowerRep Cc.fullMul c R''.ι Jp Gm)
    {Old : Matrix (((KY) × (TAY)) × Wv A) (Wv A × ((KY) × (TAY))) ℂ} {EF : Matrix (Fin k' × Wv A) (Wv A × Fin k') ℂ}
    (hC : Old * strandPresentR Y G M Cc emb Sw eI R'' A = strandPresentL Y G M Cc emb Sw eI R'' A * EF)
    (hsq : strandCableW Y G M Cc Sw A V g Old * strandCompressR Y G M Cc emb Sw eI A V Gm =
      strandCompressL Y G M Cc emb Sw eI A V Gm * strandCableW Y G M Cc Sw A V g Old) :
    strandRG Y G M Cc R'' A V g * cableBesideW (W := Wv V) EF * ((1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ Jp) =
      (Jp ⊗ₖ (1 : Matrix (Wv A) (Wv A) ℂ)) * (strandRG Y G M Cc R'' A V g * cableBesideW (W := Wv V) EF) :=
  FrameChain.adjoinedLift_present_natural S.outer G M Cc Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R'' hemb hG
    (strand_present Y G M Cc emb Sw eI R'' hm hg hC) hsq

/-! ### The vacuum lifts -/

/-- **The merged passage of the vacuum lift `x` through a word beside the cell word of the new points**: the left
tensor rule of the merged copies of its transported passage through the passage `Π′` of the cell word, on the
coordinates of the cable. -/
abbrev cellLiftLc (x : Bool) (V : Detectors.Alpha.AWords (LObjY)) :
    Matrix (((KY) × ((TAY) × Wv V)) × Xc x) (((KY) × (TAY)) × (Xc x × Wv V)) ℂ :=
  strandLc Y G M Cc Sw (cellLiftLetter Y x) V ((StrandY x).pass V)

/-- **The realization along the chain of the transported passage of the lift through a word**, on the coordinates
of the cable. -/
abbrev cellLiftRG (x : Bool) (V : Detectors.Alpha.AWords (LObjY)) :
    Matrix ((Fin k' × Wv V) × Xc x) (Fin k' × (Xc x × Wv V)) ℂ :=
  strandRG Y G M Cc R'' (cellLiftLetter Y x) V ((StrandY x).pass V)

/-- The presentation beside the lift, on the right. -/
abbrev cellPresentR (x : Bool) : Matrix (Xc x × ((KY) × (TAY))) (Xc x × Fin k') ℂ :=
  strandPresentR Y G M Cc emb Sw eI R'' (cellLiftLetter Y x)

/-- The presentation beside the lift, on the left. -/
abbrev cellPresentL (x : Bool) : Matrix (((KY) × (TAY)) × Xc x) (Fin k' × Xc x) ℂ :=
  strandPresentL Y G M Cc emb Sw eI R'' (cellLiftLetter Y x)

/-- The presentation beside a word, beside the lift on the right. -/
abbrev cellPresentWR (x : Bool) (V : Detectors.Alpha.AWords (LObjY)) :
    Matrix (Xc x × ((KY) × ((TAY) × Wv V))) (Xc x × (Fin k' × Wv V)) ℂ :=
  strandPresentWR Y G M Cc emb Sw eI R'' (cellLiftLetter Y x) V

/-- The presentation beside a word, beside the lift on the left. -/
abbrev cellPresentWL (x : Bool) (V : Detectors.Alpha.AWords (LObjY)) :
    Matrix (((KY) × ((TAY) × Wv V)) × Xc x) ((Fin k' × Wv V) × Xc x) ℂ :=
  strandPresentWL Y G M Cc emb Sw eI R'' (cellLiftLetter Y x) V

/-- **The presentation carries the merged passage of the lift to its realization along the chain** (Lemma 15.16):
`Lc (i_R ⊗ 1) = (ι ⊗ 1) RG`. -/
theorem cellLiftLc_present (hm : FrameChain.RelMixOpened S.outer G M (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (x : Bool) (V : Detectors.Alpha.AWords (LObjY)) :
    cellLiftLc Y G M Cc Sw x V * ((iRY) ⊗ₖ (1 : Matrix (Xc x × Wv V) (Xc x × Wv V) ℂ)) =
      cellPresentWL Y G M Cc emb Sw eI R'' x V * cellLiftRG Y G M Cc R'' x V :=
  strandLc_present Y G M Cc emb Sw eI R'' hm (cellLiftPass_actual Y x V)

/-- **The cable of the lift through the cell word and a word, from a cable through the cell word**: the merged
passage of the lift through `V` after the cable `Old` beside `V`. -/
abbrev cellLiftCable (x : Bool) (V : Detectors.Alpha.AWords (LObjY))
    (Old : Matrix (((KY) × (TAY)) × Xc x) (Xc x × ((KY) × (TAY))) ℂ) :
    Matrix (((KY) × ((TAY) × Wv V)) × Xc x) (Xc x × ((KY) × ((TAY) × Wv V))) ℂ :=
  strandCableW Y G M Cc Sw (cellLiftLetter Y x) V ((StrandY x).pass V) Old

/-- **The per-lift identity** (Section 15): the cable `cellLiftCable x V Old`, with `Old (1 ⊗ i_R) = (i_R ⊗ 1) EF`
(C2), carries `1 ⊗ ι` to `(ι ⊗ 1) (RG (EF ⊗ 1_V))`, `ι = i_R ⊗ 1_V`. -/
theorem cellLift_present (hm : FrameChain.RelMixOpened S.outer G M (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (x : Bool) (V : Detectors.Alpha.AWords (LObjY)) {Old : Matrix (((KY) × (TAY)) × Xc x) (Xc x × ((KY) × (TAY))) ℂ}
    {EF : Matrix (Fin k' × Xc x) (Xc x × Fin k') ℂ}
    (hC : Old * cellPresentR Y G M Cc emb Sw eI R'' x = cellPresentL Y G M Cc emb Sw eI R'' x * EF) :
    cellLiftCable Y G M Cc Sw x V Old * cellPresentWR Y G M Cc emb Sw eI R'' x V =
      cellPresentWL Y G M Cc emb Sw eI R'' x V * (cellLiftRG Y G M Cc R'' x V * cableBesideW (W := Wv V) EF) :=
  strand_present Y G M Cc emb Sw eI R'' hm (cellLiftPass_actual Y x V) hC

/-- The compression of the lift beside the lift, on the right. -/
abbrev cellCompressR (x : Bool) (V : Detectors.Alpha.AWords (LObjY))
    (Gm : Matrix (Cc.frameCode.H × Wv V) (Cc.frameCode.H × Wv V) ℂ) :
    Matrix (Xc x × ((KY) × ((TAY) × Wv V))) (Xc x × ((KY) × ((TAY) × Wv V))) ℂ :=
  strandCompressR Y G M Cc emb Sw eI (cellLiftLetter Y x) V Gm

/-- The compression of the lift beside the lift, on the left. -/
abbrev cellCompressL (x : Bool) (V : Detectors.Alpha.AWords (LObjY))
    (Gm : Matrix (Cc.frameCode.H × Wv V) (Cc.frameCode.H × Wv V) ℂ) :
    Matrix (((KY) × ((TAY) × Wv V)) × Xc x) (((KY) × ((TAY) × Wv V)) × Xc x) ℂ :=
  strandCompressL Y G M Cc emb Sw eI (cellLiftLetter Y x) V Gm

/-- **The per-lift square** (Lemma 15.16 at `K′` carried back): if the cable `cellLiftCable x V Old` is
natural for the compression `J′` of the lift of a full-power representative `Gm` with restriction `Jp`, the map
`RG (EF ⊗ 1_V)` is natural for `Jp`. -/
theorem cellLift_square (hm : FrameChain.RelMixOpened S.outer G M (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1) (x : Bool) (V : Detectors.Alpha.AWords (LObjY))
    {c : Matrix (Wv V × Cc.frameCode.H) (Cc.frameCode.H × Wv V) ℂ} {Jp : Matrix (Fin k' × Wv V) (Fin k' × Wv V) ℂ}
    {Gm : Matrix (Cc.frameCode.H × Wv V) (Cc.frameCode.H × Wv V) ℂ} (hG : FullPowerRep Cc.fullMul c R''.ι Jp Gm)
    {Old : Matrix (((KY) × (TAY)) × Xc x) (Xc x × ((KY) × (TAY))) ℂ} {EF : Matrix (Fin k' × Xc x) (Xc x × Fin k') ℂ}
    (hC : Old * cellPresentR Y G M Cc emb Sw eI R'' x = cellPresentL Y G M Cc emb Sw eI R'' x * EF)
    (hsq : cellLiftCable Y G M Cc Sw x V Old * cellCompressR Y G M Cc emb Sw eI x V Gm =
      cellCompressL Y G M Cc emb Sw eI x V Gm * cellLiftCable Y G M Cc Sw x V Old) :
    cellLiftRG Y G M Cc R'' x V * cableBesideW (W := Wv V) EF * ((1 : Matrix (Xc x) (Xc x) ℂ) ⊗ₖ Jp) =
      (Jp ⊗ₖ (1 : Matrix (Xc x) (Xc x) ℂ)) * (cellLiftRG Y G M Cc R'' x V * cableBesideW (W := Wv V) EF) :=
  strand_square Y G M Cc emb Sw eI R'' hm hemb (cellLiftPass_actual Y x V) hG hC hsq

end Frame


section Pin

without_info_trees
variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Sw : N.τ → Detectors.Alpha.AWords (LObjY)) {I : N.τ → Type} [∀ t, Fintype (I t)]
  [∀ t, DecidableEq (I t)] (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

end Pin

end RNatCell

end SymPlGH.Evaluation.Odd.Record
