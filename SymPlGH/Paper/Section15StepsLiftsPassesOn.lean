module

public import SymPlGH.Paper.Section15StepsLiftsLaws

/-!
# Section 15.11, (7h): a wire that the fine classes pass, given as the range of a projection

A wire that the fine classes pass in the sense of (7h) need not be a whole string returning to the place: it may be
the range of a realisable projection `Q` of a string `T` with lists adjoined, below the string returning to the
place and commuting with the two actions of the list algebra. The passages of the fine classes are then passages
on the range of `Q`.

* `FinePassesOn K sort Fw pc T Q`: the fields of `FinePasses` with the range of `Q` in place of `T^c`.
* `FinePasses.toOn`: a wire `T^c` that the fine classes pass is the case `Q = l(p_c) r(p_c)`.
* `finePassOfOn`: the passages of the fine classes of the side `b`, at the matrices of the shores.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool) (Fw : FineWires R)

local notation "G" => F.Tup sort

/-- **A wire that the fine classes pass, as the range of a projection** (7h): a realisable orthogonal projection
`Q` of `𝒩 ⊗ T`, below the string `T^c` returning to the place and commuting with the two actions of the list
algebra, and realisable passages `c_L`, `c_R` of the fine wires of rows and of columns on the range of `Q`, that
commute with the two actions of the list algebra, satisfy the Yang–Baxter relation with the passage of the fine
classes of rows through those of columns, and have a nonzero transparent vector in the range of `Q`. -/
structure FinePassesOn (pc : G → ℂ) (T : List Bool) (Q : Matrix (G × strType q T) (G × strType q T) ℂ) where
  Q_real : K.Realisable sort T T Q
  Q_herm : Qᴴ = Q
  Q_idem : Q * Q = Q
  Q_below : returning K sort pc T * Q = Q
  Q_comm : ∀ η, Q * adjLeft F sort η = adjLeft F sort η * Q ∧
    Q * adjRight F sort (K.strCarrier T) η = adjRight F sort (K.strCarrier T) η * Q
  cL : Matrix ((G × strType q T) × Fw.SL) (Fw.SL × (G × strType q T)) ℂ
  cR : Matrix ((G × strType q T) × Fw.SR) (Fw.SR × (G × strType q T)) ℂ
  realL : ((K.listChart sort).tensor (K.legString T)).tensor Fw.wordL |>.Realisable
    (Fw.wordL.tensor ((K.listChart sort).tensor (K.legString T))) cLᴴ
  realR : ((K.listChart sort).tensor (K.legString T)).tensor Fw.wordR |>.Realisable
    (Fw.wordR.tensor ((K.listChart sort).tensor (K.legString T))) cRᴴ
  onRangeL : PassageOnRange Q cL
  onRangeR : PassageOnRange Q cR
  /-- The passages of the fine wires of rows and of columns through the list wire. -/
  ρL : Matrix (G × Fw.SL) (Fw.SL × G) ℂ
  ρR : Matrix (G × Fw.SR) (Fw.SR × G) ℂ
  /-- The two actions of the list algebra commute with the passages, the fine classes passing the list by `ρ`. -/
  actionsL : CommutesPass (successiveCarrierPassage ρL cL) cL (leftActMap sort (strType q T)) ∧
    CommutesPass (successiveCarrierPassage cL ρL) cL (rightActMap sort (K.strCarrier T))
  actionsR : CommutesPass (successiveCarrierPassage ρR cR) cR (leftActMap sort (strType q T)) ∧
    CommutesPass (successiveCarrierPassage cR ρR) cR (rightActMap sort (K.strCarrier T))
  /-- The Yang–Baxter relation with the passage of the fine classes through each other. -/
  braid : ProbeHalfBraid Fw.cross cL cR
  seed : G × strType q T → ℂ
  seed_mem : Q *ᵥ seed = seed
  seed_ne : seed ≠ 0
  seed_transparentL : Transparent cL seed
  seed_transparentR : Transparent cR seed

variable {K sort Fw}

/-- **A wire `T^c` that the fine classes pass** is the range of the projection `l(p_c) r(p_c)` that the fine
classes pass, at a place `p_c` with `p_c p_c = p_c`, central in the list algebra and with `l(p_c)` realisable
and self-adjoint. -/
def FinePasses.toOn {pc : G → ℂ} {T : List Bool} (W : FinePasses K sort Fw pc T)
    (hreal : K.Realisable sort T T (returning K sort pc T))
    (hherm : (returning K sort pc T)ᴴ = returning K sort pc T)
    (hidem : returning K sort pc T * returning K sort pc T = returning K sort pc T)
    (hcomm : ∀ η, returning K sort pc T * adjLeft F sort η = adjLeft F sort η * returning K sort pc T ∧
      returning K sort pc T * adjRight F sort (K.strCarrier T) η =
        adjRight F sort (K.strCarrier T) η * returning K sort pc T) :
    FinePassesOn K sort Fw pc T (returning K sort pc T) where
  Q_real := hreal
  Q_herm := hherm
  Q_idem := hidem
  Q_below := hidem
  Q_comm := hcomm
  cL := W.cL
  cR := W.cR
  realL := W.realL
  realR := W.realR
  onRangeL := W.onRangeL
  onRangeR := W.onRangeR
  ρL := W.ρL
  ρR := W.ρR
  actionsL := W.actionsL
  actionsR := W.actionsR
  braid := W.braid
  seed := W.seed
  seed_mem := W.seed_mem
  seed_ne := W.seed_ne
  seed_transparentL := W.seed_transparentL
  seed_transparentR := W.seed_transparentR

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

/-- **The passages of the fine classes of the side `b`** through a wire that they pass, given as the range of a
projection. -/
def finePassOfOn {T : List Bool}
    {Q : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T) (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ}
    (W : FinePassesOn (shoreKindCharts M) sort (shoreFineWires M d) pc T Q) : (b : Bool) →
    Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q T) × fineWire d b)
      (fineWire d b × (CodeFamily.Tup (shoreFamily M) sort × strType q T)) ℂ
  | false => W.cL
  | true => W.cR

end Shores

end SymPlGH.Paper.Section15Steps
