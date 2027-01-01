module

public import SymPlGH.Problem.Native.NativeBasedCarryInterleaving
public import SymPlGH.Problem.Initial.InitialLeftMirrorHostLeaf
public import SymPlGH.Problem.NativeRight.NativeRightInterleavedBodyValue

/-!
# Assemble the whole original left output in counted arm order

Every counted split keeps its first original carrier and the
two physical copied host rails. Its suffix recurses on the same
paid fine and host pair, until the original last arm.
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
  {L : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData L) (MR : NativeBankShoreData Q)
  (C : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (base : NativeSourceUnit period phasePeriod) (hadamard : D.presentation.complexMatrix.IsHadamard)

local notation "pal" => D.transpose.residuePalette
local notation "K" => D.transpose.presentation.field.K
local notation "emb" => D.transpose.presentation.field.complexEmbedding
local notation "host" => MR.control.hostPacketCut
local notation "Label" => RightCarryLabel period phasePeriod
local notation "Colour" => Fin q ⊕ Fin q
local notation "fine" => rightPowerConjugateRows (P := D.transpose.presentation) MR.control.conjugate 2
local notation "classAt" => fieldReaderClass fine
local notation "enc[" t "]" => ((C.carryRosterAt ML MR base).encoding t)
local notation "cut[" t "]" => C.basedFinePacketCut ML MR base t
local notation "A[" t "]" => (cut[t]).tensor host

/-- The entering based chart of the matching original old and
neutral physical host coordinate. -/
def leftMirrorInputColumn (tag : Label) (i : Fin q) :
    (Fin (((C.carryRosterAt ML MR base).encoding tag).arity+1) → Colour) → ℂ :=
  (A[tag].gauge : ℂ) • A[tag].chart.col ((classAt) i,i)

/-- The left mirror input column at `i` is the ordered column of the gauged cut chart column of the
    class of `i` and the host chart column of `i`. -/
theorem leftMirrorInputColumn_read (tag : Label) (i : Fin q) :
    C.leftMirrorInputColumn ML MR base tag i =
      orderedColumn ((↑cut[tag].gauge : ℂ) • cut[tag].chart.col ((classAt) i)) ((host).chart.col i) := by
  unfold leftMirrorInputColumn
  dsimp only [NativePacketCut.tensor,CheckerboardEncoderControl.hostPacketCut,Units.val_mul]
  rw [orderedProductChart_col,Units.val_one,mul_one]
  funext pins
  unfold orderedColumn
  exact (mul_assoc _ _ _).symm

/-- An actual left body, keeping its full outside signature
and the exact paid field factor on every matched input column. -/
structure LeftMirrorBody (tag : Label) where
  arity : ℕ
  word : Fin arity → Bool
  currents : Fin arity → (pal).PortCurrent
  placed : MarkedRectangularOperator (pal) (Fin.append (enc[tag]).word (fun _ : Fin 1 => true)) word
    (Fin.append (enc[tag]).currents (0 : Fin 1 → (pal).PortCurrent)) currents
  scale : Kˣ
  column : Fin q → (Fin arity → Colour) → ℂ
  read : ∀ i, placed.table.map emb *ᵥ C.leftMirrorInputColumn ML MR base tag i =
    emb (scale : K) • column i

include hadamard in
/-- The terminal old arm and its two rails use the paid occupied
comparison and the original left coordinate columns. -/
def leftMirrorBodyLeaf (tag : Label) : LeftMirrorBody ML MR C base tag where
  arity := (enc[tag]).arity+2
  word := Fin.append (enc[tag]).word (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true))
  currents := Fin.append (enc[tag]).currents (Fin.append (fun _ : Fin 1 => 1) (fun _ : Fin 1 => -1))
  placed := cut[tag].projector.parallel C.leftMirrorEntranceHostLeaf
  scale := cut[tag].projectorScale * (show Kˣ from C.originalLeftEntranceHostLeafUnit)
  column i := orderedColumn ((↑cut[tag].gauge : ℂ) • cut[tag].chart.col ((classAt) i))
    ((leftMirrorEntranceHostLeafChart (q := q)).col i)
  read i := by
    let A := cut[tag]
    let x := (A.gauge : ℂ) • A.chart.col ((classAt) i)
    let y := (host).chart.col i
    rw [C.leftMirrorInputColumn_read ML MR base]
    change ((A.projector).parallel C.leftMirrorEntranceHostLeaf).table.map emb *ᵥ orderedColumn x y = _
    refine (table_map_parallel_mulVec A.projector C.leftMirrorEntranceHostLeaf emb x y).trans ?_
    have self : A.projector.table.map emb *ᵥ x = emb (A.projectorScale : K) • x := by
      have iso : A.chartᴴ *ᵥ A.chart.col ((classAt) i) = Pi.single ((classAt) i) 1 := by
        rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,A.isometry,Matrix.one_mulVec]
      dsimp only [x]
      rw [A.projectorRead,Matrix.mulVec_smul,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,iso,
        Matrix.mulVec_single_one,smul_smul,smul_smul]
      exact congrArg (fun c : ℂ => c • A.chart.col ((classAt) i)) (mul_comm _ _)
    have leaf := congrArg (fun M : Matrix (Fin (1+1) → Colour) (Fin q) ℂ => M.col i)
      (C.leftMirrorEntranceHostLeafChart_read hadamard)
    change (C.leftMirrorEntranceHostLeaf).table.map emb *ᵥ y =
      emb (show K from (C.originalLeftEntranceHostLeafUnit : D.presentation.field.K)) •
        (leftMirrorEntranceHostLeafChart (q := q)).col i at leaf
    rw [self,leaf,orderedColumn_smul,Units.val_mul,map_mul]

set_option maxHeartbeats 900000 in
/-- Attach the selected first original arm and remaining body at
one paid split, each on its own exact physical output. -/
def leftMirrorBodyJoin (s : Adjacent period phasePeriod)
    (first : LeftMirrorBody ML MR C base s.val.1)
    (rest : LeftMirrorBody ML MR C base s.val.2) : LeftMirrorBody ML MR C base (joined s) where
  arity := first.arity+rest.arity
  word := Fin.append first.word rest.word
  currents := Fin.append first.currents rest.currents
  placed := (C.basedFineInterleavedSplit ML MR base s).2.placed.series
    (first.placed.parallel rest.placed)
  scale := (C.basedFineInterleavedSplit ML MR base s).2.scale * (first.scale * rest.scale)
  column i := orderedColumn (first.column i) (rest.column i)
  read i := by
    let split := (C.basedFineInterleavedSplit ML MR base s).2
    change (split.placed.series (first.placed.parallel rest.placed)).table.map emb *ᵥ
        C.leftMirrorInputColumn ML MR base (joined s) i = _
    rw [table_map_series,← Matrix.mulVec_mulVec]
    have front : split.placed.table.map emb *ᵥ C.leftMirrorInputColumn ML MR base (joined s) i =
      emb (split.scale : K) • orderedColumn
        (C.leftMirrorInputColumn ML MR base s.val.1 i) (C.leftMirrorInputColumn ML MR base s.val.2 i) := by
      unfold leftMirrorInputColumn
      dsimp only [split]
      rw [C.basedFineInterleavedSplit_normalized ML MR base s i,orderedColumn_smul]
      rfl
    rw [front,Matrix.mulVec_smul,table_map_parallel_mulVec,first.read,rest.read,orderedColumn_smul,
      smul_smul,Units.val_mul,Units.val_mul,map_mul,map_mul]

variable (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a) (m : ℕ)

local notation "now[" i "]" => endsAt divides twoPower base (m-i)
local notation "split[" i "]" => tailSplitNode divides twoPower base m i

/-- Consume the literal remaining interval of old arms and
place their specified paid outputs, including the terminal arm. -/
def leftMirrorBodyIntervalOf (leaf : ∀ tag, LeftMirrorBody ML MR C base tag) :
    (k i : ℕ) → i+k+1 = m → LeftMirrorBody ML MR C base now[i]
  | 0, i, fit =>
    (show endsAt divides twoPower base 1 = now[i] by rw [show m-i = 1 by omega]) ▸
      leaf (endsAt divides twoPower base 1)
  | k+1, i, fit =>
    let rest : LeftMirrorBody ML MR C base (split[i]).val.2 :=
      leftMirrorBodyIntervalOf leaf k (i+1) (by omega)
    tailSplitNode_parent divides twoPower base (m := m) (i := i) (by omega) ▸
      C.leftMirrorBodyJoin ML MR base split[i] (leaf (split[i]).val.1) rest

/-- The full old word at the actual nonempty original site. -/
def leftMirrorWholeBodyOf (leaf : ∀ tag, LeftMirrorBody ML MR C base tag) (positive : 0 < m) :
    LeftMirrorBody ML MR C base (endsAt divides twoPower base m) :=
  (Nat.sub_zero m) ▸ C.leftMirrorBodyIntervalOf ML MR base divides twoPower m leaf (m-1) 0 (by omega)

/-- The original full nonempty left-site body on its based cuts. -/
def leftMirrorWholeBody (positive : 0 < m) : LeftMirrorBody ML MR C base (endsAt divides twoPower base m) :=
  C.leftMirrorWholeBodyOf ML MR base divides twoPower m (C.leftMirrorBodyLeaf ML MR base hadamard) positive

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
