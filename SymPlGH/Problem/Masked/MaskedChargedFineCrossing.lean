module

public import SymPlGH.Problem.Masked.MaskedReferenceFourCycle
public import SymPlGH.Problem.Placed.PlacedUnaryWireAction
public import SymPlGH.Problem.Marked.MarkedFiniteProjectionTransport
public import SymPlGH.Core.SquareBundlePassage
public import SymPlGH.Core.Checkerboard.CheckerboardReverseEndDiagonal
public import SymPlGH.Core.JointTransparentCablePoint

/-!
# The fine crossing after the original charged state

The diagonal action of the flat state transports the mask to its
charged copy. The transported passage fixes the original state
on the carrier, and its genuine mate defines the endomorphism cable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
  {C : MaskedHadamardClassNumbering H S} (F : MaskedDoubleHadamardForm C)

local notation "A" => F.columnFactor C.referenceClass

/-- The actual charged carrier is read in the same mask numbering
as the neutral reference class. Its copied state is `w`. -/
def chargedFineCrossing (w : S → ℂ) : Matrix (S × S) (S × S) ℂ :=
  transportCodePassage (Matrix.diagonal w) (checkerboardSourceCrossing Aᵀ)

/-- The charged fine crossing has projection blocks for unimodular weights. -/
theorem chargedFineCrossing_blocks (w : S → ℂ) (unit : ∀ j, star (w j) * w j = 1) :
    CheckerboardBlockProjections (F.chargedFineCrossing w) := by
  have iso : (Matrix.diagonal w)ᴴ * Matrix.diagonal w = 1 := by
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    exact (congrArg Matrix.diagonal (funext unit)).trans Matrix.diagonal_one
  exact F.referenceCrossing_blocks.1.transport_unitary (Matrix.diagonal w) iso
    ((Matrix.mul_eq_one_comm_of_equiv (Equiv.refl S)).mp iso)

/-- The original charge state is transparent to the fine code.
The uniform fine unit is transparent on the other strand. -/
theorem chargedFineCrossing_units (w : S → ℂ) (unit : ∀ j, star (w j) * w j = 1) :
    let c := F.chargedFineCrossing w
    (∀ a b, passageBlock c a b *ᵥ w = if a = b then w else 0) ∧
      MatrixPassNatural unitCarrierPassage c (Matrix.of fun (_ : S) (_ : Unit) => 1) := by
  intro c
  let W := checkerboardSourceCrossing Aᵀ
  let D := Matrix.diagonal w
  let v : S → ℂ := fun _ => 1
  have toUnit : Dᴴ *ᵥ w = v := by
    funext i
    rw [Matrix.diagonal_conjTranspose,Matrix.mulVec_diagonal]
    exact unit i
  have fromUnit : D *ᵥ v = w := by
    funext i
    rw [Matrix.mulVec_diagonal]
    exact mul_one _
  constructor
  · intro a b
    have uniform : passageBlock W a b *ᵥ v = if a = b then v else 0 := by
      funext z
      have row := congrFun₂ (F.referenceCrossing_blocks.2.rowSum z) a b
      simp only [Matrix.sum_apply] at row
      change (∑ i : S, W (z,a) (b,i)) = (1 : Matrix S S ℂ) a b at row
      by_cases h : a = b <;> simpa [h,v,Matrix.mulVec,dotProduct,passageBlock,Matrix.one_apply] using row
    change passageBlock (transportCodePassage D W) a b *ᵥ w = _
    rw [transportCodePassage_block,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,toUnit,uniform]
    by_cases h : a = b
    · rw [ite_eq_left h,ite_eq_left h]
      exact fromUnit
    · simp [h]
  · rw [matrixPassNatural_unitPoint_iff]
    intro a
    simpa only [Matrix.of_apply,one_smul] using (F.chargedFineCrossing_blocks w unit).rowSum a

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

local notation "emb" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b : Fin q => emb (P.block a b))
local notation "rsite" => (fun _ : Fin 1 => true)
local notation "lsite" => (fun _ : Fin 1 => false)
local notation "zero" => (0 : Fin 1 → R.PortCurrent)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "L" => physicalPinChart (leftColourEmbedding q q)

namespace MaskedHadamardClassNumbering

/-- If `w` vanishes outside `S`, the reference mask inclusion `J` satisfies `J diag(w₀) Jᴴ =
    diag(w)`, with `w₀` the restriction of `w` to the reference class. -/
theorem referenceMaskInclusion_diagonal {M : Matrix (Fin q) (Fin q) ℂ}
    (C : MaskedHadamardClassNumbering M S) (w : Fin q → ℂ) (outside : ∀ a, a ∉ S → w a = 0) :
    let J := C.referenceMaskInclusion
    let w₀ := fun s : S => w (C.column.symm (C.referenceClass,s))
    J * Matrix.diagonal w₀ * Jᴴ = Matrix.diagonal w := by
  intro J w₀
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  by_cases hit : (C.column a).1 = C.referenceClass
  · let j := (C.column a).2
    have old : C.column.symm (C.referenceClass,j) = a := by
      apply C.column.injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext hit.symm rfl
    have Jleft (i : S) : J a i = if j = i then 1 else 0 := by
      change (if C.column a = (C.referenceClass,i) then (1 : ℂ) else 0) = _
      apply if_congr _ rfl rfl
      exact ⟨fun h => congrArg Prod.snd h,fun h => Prod.ext hit h⟩
    have Jright : J b j = if b = a then 1 else 0 := by
      rw [show J b j = C.referenceMaskInclusion b j from rfl,referenceMaskInclusion_apply,old]
    rw [Finset.sum_eq_single j]
    · rw [Jleft,Jright,ite_eq_left rfl,one_mul,show w₀ j = w a from congrArg w old]
      by_cases same : a = b
      · subst b
        simp
      · simp [same,Ne.symm same]
    · intro i _ diff
      simp [Jleft,Ne.symm diff]
    · simp
  · have off : a ∉ S := fun h => hit ((C.maskClass a).mpr h)
    have Jleft (i : S) : J a i = 0 := by
      change (if C.column a = (C.referenceClass,i) then (1 : ℂ) else 0) = _
      rw [ite_eq_right (fun h => hit (congrArg Prod.fst h))]
    simp [Jleft,outside a off]

end MaskedHadamardClassNumbering

section Actual

variable {C : MaskedHadamardClassNumbering
  (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b)) S}

/-- The original supported unary acts diagonally on the occupied
mask chart, with its literal output current. -/
theorem PlacedUnaryField.paid_referenceMaskDiagonal
    {grade : ZMod (R.shoreOrder true)} {f : Fin q → P.field.K}
    (F₀ : PlacedUnaryField R true grade (f ∘ rightUnaryIndex))
    (off : ∀ a, a ∉ S → f a = 0)
    (wire : (1 : Matrix (Fin q) (Fin q) ℂ) ∈ R.currentCodeMapBank rsite rsite zero zero K K) :
    let J := K * C.referenceMaskInclusion
    let w := fun s : S => emb (f (C.column.symm (C.referenceClass,s)))
    Matrix.diagonal w ∈ R.currentCodeMapBank rsite rsite zero (fun _ => F₀.gadget.portCurrent 0) J J := by
  intro J w
  obtain ⟨G,s,sLive,read⟩ := F₀.diagonal_mem_currentCodeMapBank (controlEmbedding q q)
    (fun _ => rfl) controlEmbedding_complete wire
  have current : (fun i : Fin 1 => zero i + F₀.gadget.portCurrent 0) =
      fun _ => F₀.gadget.portCurrent 0 := funext fun _ => zero_add _
  refine ⟨G.castWordsAndCurrents rfl rfl rfl current,s,sLive,?_⟩
  rw [table_castWordsAndCurrents]
  have diag := C.referenceMaskInclusion_diagonal (emb ∘ f) (fun a h => by rw [Function.comp_apply,off a h,map_zero])
  have onFull : G.table.map emb = emb s • (K * Matrix.diagonal (emb ∘ f) * Kᴴ) := read
  rw [onFull,← diag,show J = K * C.referenceMaskInclusion from rfl,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rfl

/-- A zero-current indicator gives the original support projector on
the full colour chart. The irrelevant current component may be dropped. -/
theorem PlacedUnaryField.paid_referenceMaskProjection
    {f : Fin q → P.field.K} (F₀ : PlacedUnaryField R true 0 (f ∘ rightUnaryIndex))
    (readMask : ∀ a, emb (f a) = if a ∈ S then 1 else 0)
    (wire : (1 : Matrix (Fin q) (Fin q) ℂ) ∈ R.currentCodeMapBank rsite rsite zero zero K K) :
    C.referenceMaskInclusion * C.referenceMaskInclusionᴴ ∈ R.currentCodeMapBank rsite rsite zero zero K K := by
  have off (a : Fin q) (away : a ∉ S) : f a = 0 :=
    P.field.complexEmbedding.injective ((readMask a).trans (by rw [ite_eq_right away,map_zero]))
  obtain ⟨G,s,sLive,read⟩ := F₀.paid_referenceMaskDiagonal (C := C) off wire
  have on (i : S) : C.column.symm (C.referenceClass,i) ∈ S := by
    apply (C.maskClass _).mp
    rw [Equiv.apply_symm_apply]
  have D : Matrix.diagonal (fun i : S => emb (f (C.column.symm (C.referenceClass,i)))) = 1 := by
    simpa only [readMask,on,ite_true] using (Matrix.diagonal_one : Matrix.diagonal (1 : S → ℂ) = 1)
  have charge : (F₀.gadget.portCurrent 0).2 = 0 := by
    rw [← F₀.gadget.unaryCurrent_right]
    exact neg_eq_zero.mp F₀.compensated
  let G₀ : MarkedRectangularOperator R rsite rsite zero zero := {
    gadget := G.gadget
    entry := G.entry
    exit := fun i => by simpa [ResiduePalette.CurrentNeutral,charge] using G.exit i }
  refine ⟨G₀,s,sLive,?_⟩
  change G.table.map emb = _
  rw [read,D,Matrix.mul_one,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The masked crossing and its diagonal charge transports are
placed on the original occupied fine and mask cuts. -/
theorem PlacedFineClassProjection.paid_chargedFineCrossing
    (Q : PlacedFineClassProjection R C) (F : MaskedDoubleHadamardForm C)
    (hadamard : Matrix.IsHadamard H) (M : MarkedMirrorPlacement R)
    (power : ∀ a b, P.block a b ^ M.period = 1)
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (conj : P.field.K →+* P.field.K) (keep : ∀ a, emb (conj a) = star (emb a))
    {maskTable fieldTable : Fin q → P.field.K}
    (mask : PlacedUnaryField R true 0 (maskTable ∘ rightUnaryIndex))
    (readMask : ∀ a, emb (maskTable a) = if a ∈ S then 1 else 0)
    {grade : ZMod (R.shoreOrder true)}
    (field : PlacedUnaryField R true grade (fieldTable ∘ rightUnaryIndex))
    (off : ∀ a, a ∉ S → fieldTable a = 0)
    (wire : (1 : Matrix (Fin q) (Fin q) ℂ) ∈ R.currentCodeMapBank rsite rsite zero zero K K) :
    let JL := L * C.fineInclusion
    let JR := K * C.referenceMaskInclusion
    let p := fun _ : Fin 1 => field.gadget.portCurrent 0
    let w := fun s : S => emb (fieldTable (C.column.symm (C.referenceClass,s)))
    F.chargedFineCrossing w ∈ R.currentCodeMapBank (Fin.append lsite rsite) (Fin.append rsite lsite)
      (Fin.append zero p) (Fin.append p zero) (orderedProductChart JL JR) (orderedProductChart JR JL) := by
  intro JL JR p w
  let E := C.referenceMaskInclusion
  let D := Matrix.diagonal w
  let W₀ := checkerboardSourceCrossing (F.columnFactor C.referenceClass)ᵀ
  let I := (1 : Matrix S S ℂ)
  have lSource : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank lsite lsite zero zero JL JL :=
    ⟨Q.rectangular,Q.scalar⁻¹,inv_ne_zero Q.scalarLive,by simpa only [Matrix.mul_one] using Q.rectangular_table⟩
  have lIso : JLᴴ * JL = 1 := by
    rw [show JL = L * C.fineInclusion from rfl,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc Lᴴ L C.fineInclusion,physicalPinChart_isometry,Matrix.one_mul,C.fineInclusion_isometry]
  have rIso : JRᴴ * JR = 1 := by
    rw [show JR = K * E from rfl,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc Kᴴ K E,physicalPinChart_isometry,Matrix.one_mul,C.referenceMaskInclusion_isometry]
  have supported := mask.paid_referenceMaskProjection (C := C) readMask wire
  have core := Q.paid_fineFourCycle F hadamard M power edge wire
  have raw := R.currentCodeMapBank_restrictCarrier lIso (physicalPinChart_isometry (controlEmbedding q q))
    E F.fineFourCycle lSource supported core
  have comparison : restrictBetweenCurrentCharts E E F.fineFourCycle = W₀ := by
    have slide : F.fineFourCycle * (I ⊗ₖ E) = (E ⊗ₖ I) * W₀ := F.fineFourCycle_referenceMask_slide
    change (E ⊗ₖ I)ᴴ * (F.fineFourCycle * (I ⊗ₖ E)) = W₀
    rw [slide,← Matrix.mul_assoc,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.mul_one,C.referenceMaskInclusion_isometry,Matrix.one_kronecker_one,Matrix.one_mul]
  have paid : W₀ ∈ R.currentCodeMapBank (Fin.append lsite rsite) (Fin.append rsite lsite)
      (Fin.append zero zero) (Fin.append zero zero) (orderedProductChart JL JR) (orderedProductChart JR JL) :=
    comparison ▸ raw
  have fieldAction : D ∈ R.currentCodeMapBank rsite rsite zero p JR JR :=
    field.paid_referenceMaskDiagonal (C := C) off wire
  have fieldAdjoint := R.currentCodeMapBank_adjoint M edge left right conj keep fieldAction
  have first := R.currentCodeMapBank_series
    (by convert orderedProductChart_isometry JL JR lIso rIso)
    (R.currentCodeMapBank_parallel lSource fieldAdjoint) paid
  have last := R.currentCodeMapBank_series
    (by convert orderedProductChart_isometry JR JL rIso lIso)
    first (R.currentCodeMapBank_parallel fieldAction lSource)
  simpa only [MaskedDoubleHadamardForm.chargedFineCrossing,transportCodePassage,Matrix.mul_assoc] using last

end Actual
end SymPlGH.TwoSorted
