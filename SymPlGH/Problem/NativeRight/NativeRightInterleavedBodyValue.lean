module

public import SymPlGH.Problem.NativeRight.NativeRightInterleavedBody
public import SymPlGH.Problem.NativeRight.NativeRightFineInterleavedPayment
public import SymPlGH.Problem.NativeRight.NativeRightHostLeafAction
public import SymPlGH.Problem.Marked.MarkedParallelColumnAction

/-!
# Exact normalized columns of the whole paid right-site body

Each old carrier keeps its own chart length in its boundary
column. The physical split passes an occupied class and host
to both children and contributes only its original field unit.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.RightCarryLabel SymPlGH.Envelope SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

local notation "Label" => RightCarryLabel period phasePeriod
local notation "Colour" => Fin q ⊕ Fin q
local notation "K" => D.presentation.field.K
local notation "embed" => D.presentation.field.complexEmbedding
local notation "cut[" a "]" => C.rightFinePacketCut DL DR a
local notation "host" => DR.control.hostPacketCut
local notation "rows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2
local notation "classAt" => fieldReaderClass rows
local notation "enc[" a "]" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) a
local notation "Body" => RightSiteBodyRectangle DL DR C

/-- The common input column of one work pair on the live
fine-class diagonal. Its original chart length is included. -/
def rightMatchedColumn (tag : Label) (i : Fin q) : (Fin ((enc[tag]).arity+1) → Colour) → ℂ :=
  let A := (cut[tag]).tensor host
  (A.gauge : ℂ) • A.chart.col (classAt i,i)

/-- The matched column is the ordered column of the gauged class column and the host column. -/
theorem rightMatchedColumn_read (tag : Label) (i : Fin q) :
    C.rightMatchedColumn DL DR tag i =
      orderedColumn ((↑(cut[tag]).gauge : ℂ) • (cut[tag]).chart.col (classAt i)) ((host).chart.col i) := by
  unfold rightMatchedColumn
  dsimp only [NativePacketCut.tensor,CheckerboardEncoderControl.hostPacketCut,Units.val_mul]
  rw [orderedProductChart_col,Units.val_one,mul_one]
  funext pin
  unfold orderedColumn
  exact (mul_assoc _ _ _).symm

/-- The interleaved split maps matched columns to scaled ordered columns. -/
theorem rightInterleavedSplit_column (s : Adjacent period phasePeriod) (i : Fin q) :
    (C.interleavedRightSplit DL DR s).table.map embed *ᵥ C.rightMatchedColumn DL DR (joined s) i =
      embed ((C.paidRightFineInterleavedSplit DL DR s).2.scale : K) •
        orderedColumn (C.rightMatchedColumn DL DR s.val.1 i) (C.rightMatchedColumn DL DR s.val.2 i) := by
  unfold rightMatchedColumn
  dsimp only
  rw [C.paidRightFineInterleavedSplit_normalized DL DR s i,orderedColumn_smul]
  rfl

/-- The exact field unit and output columns of an actual
right-site body. The normalized columns are defined by the
physical sequence of its original arm encodings and host leaves. -/
structure RightSiteBodyRead (tag : Label) (B : Body tag) where
  gain : Kˣ
  column : Fin q → (Fin B.arity → Colour) → ℂ
  read : ∀ i : Fin q,
    B.placed.table.map embed *ᵥ C.rightMatchedColumn DL DR tag i = embed (gain : K) • column i

def measuredLeaf (tag : Label) : Body tag :=
  ⟨_,_,_,(C.paidRightSuffixComparison DL DR tag).parallel C.rightEntranceHostLeaf⟩

/-- The last original arm retains its paid occupied comparison
and the host's original signed primal and dual reading. -/
def rightSiteLeafRead (tag : Label) : C.RightSiteBodyRead DL DR tag (C.measuredLeaf DL DR tag) where
  gain := (cut[tag]).projectorScale * C.rightEntranceHostLeafUnit
  column i := orderedColumn ((↑(cut[tag]).gauge : ℂ) • (cut[tag]).chart.col (classAt i))
    (rightEntranceHostLeafChart (D := D) (period := period) |>.col i)
  read i := by
    let A := cut[tag]
    let x := (A.gauge : ℂ) • A.chart.col (classAt i)
    let y := (host).chart.col i
    rw [rightMatchedColumn_read]
    change ((A.projector).parallel C.rightEntranceHostLeaf).table.map embed *ᵥ orderedColumn x y = _
    rw [table_map_parallel_mulVec]
    have self : A.projector.table.map embed *ᵥ x = embed (A.projectorScale : K) • x := by
      have iso : A.chartᴴ *ᵥ A.chart.col (classAt i) = Pi.single (classAt i) 1 := by
        rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,A.isometry,Matrix.one_mulVec]
      dsimp only [x]
      rw [A.projectorRead,Matrix.mulVec_smul,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,iso,
        Matrix.mulVec_single_one,smul_smul,smul_smul,mul_comm]
    have leaf := congrArg (fun M : Matrix (Fin (1+1) → Colour) (Fin q) ℂ => M.col i)
      C.rightEntranceHostLeafChart_read
    change (C.rightEntranceHostLeaf).table.map embed *ᵥ y =
      embed (C.rightEntranceHostLeafUnit : K) •
        (rightEntranceHostLeafChart (D := D) (period := period)).col i at leaf
    rw [self,leaf,orderedColumn_smul,Units.val_mul,map_mul]

def measuredBranch (s : Adjacent period phasePeriod) (rest : Body s.val.2) : Body (joined s) :=
  ⟨_,_,_,(C.interleavedRightSplit DL DR s).series ((C.measuredLeaf DL DR s.val.1).placed.parallel rest.placed)⟩

/-- A branch joins exactly the paid normalized split and its
ordered old arm and remaining suffix. -/
def rightSiteBranchRead (s : Adjacent period phasePeriod) (rest : Body s.val.2)
    (readRest : C.RightSiteBodyRead DL DR s.val.2 rest) :
    C.RightSiteBodyRead DL DR (joined s) (C.measuredBranch DL DR s rest) where
  gain := (C.paidRightFineInterleavedSplit DL DR s).2.scale *
    ((C.rightSiteLeafRead DL DR s.val.1).gain * readRest.gain)
  column i := orderedColumn ((C.rightSiteLeafRead DL DR s.val.1).column i) (readRest.column i)
  read i := by
    let L := C.measuredLeaf DL DR s.val.1
    let readL := C.rightSiteLeafRead DL DR s.val.1
    change ((C.interleavedRightSplit DL DR s).series (L.placed.parallel rest.placed)).table.map embed *ᵥ
        C.rightMatchedColumn DL DR (joined s) i = _
    rw [table_map_series,← Matrix.mulVec_mulVec,C.rightInterleavedSplit_column DL DR s i,Matrix.mulVec_smul,
      table_map_parallel_mulVec,readL.read,readRest.read,orderedColumn_smul,smul_smul,Units.val_mul,Units.val_mul,
      map_mul,map_mul]

def retypeRead {a b : Label} (h : a = b) (B : Body a)
    (X : C.RightSiteBodyRead DL DR a B) : C.RightSiteBodyRead DL DR b (h ▸ B) := by
  subst b
  exact X

variable (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (last : NativeSourceUnit period phasePeriod) (m : ℕ)

local notation "now[" i "]" => endsAt divides twoPower last (m-i)
local notation "s[" i "]" => tailSplitNode divides twoPower last m i

/-- The original finite tail recursion builds the normalized
columns and field unit of the exact placed right body. -/
def interleavedRightBodyRead : (k i : ℕ) → (enough : i+k+1 = m) →
    C.RightSiteBodyRead DL DR now[i] (C.interleavedRightBody DL DR divides twoPower last m k i enough)
  | 0,i,enough => by
    have equal : endsAt divides twoPower last 1 = now[i] := by
      rw [show m-i = 1 by omega]
    exact C.retypeRead DL DR equal _ (C.rightSiteLeafRead DL DR (endsAt divides twoPower last 1))
  | k+1,i,enough => by
    let tail : Body (s[i]).val.2 := C.interleavedRightBody DL DR divides twoPower last m k (i+1) (by omega)
    let readTail : C.RightSiteBodyRead DL DR (s[i]).val.2 tail :=
      interleavedRightBodyRead k (i+1) (by omega)
    exact C.retypeRead DL DR (tailSplitNode_parent divides twoPower last (m := m) (i := i) (by omega))
      _ (C.rightSiteBranchRead DL DR s[i] tail readTail)

/-- Use the complete right-site body, including exactly one
leaf when the selected original arm count is one. -/
def interleavedFullRightBodyRead (positive : 0 < m) :
    C.RightSiteBodyRead DL DR (endsAt divides twoPower last m)
      (C.interleavedFullRightBody DL DR divides twoPower last m positive) :=
  C.retypeRead DL DR (congrArg (endsAt divides twoPower last) (Nat.sub_zero m)) _
    (C.interleavedRightBodyRead DL DR divides twoPower last m (m-1) 0 (by omega))

@[simp] theorem retypeRead_gain {a b : Label} (h : a = b) (B : Body a)
    (X : C.RightSiteBodyRead DL DR a B) : (C.retypeRead DL DR h B X).gain = X.gain := by
  subst b
  rfl

local notation "tag[" j "]" => rightTailArmLabel divides twoPower last m j

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
