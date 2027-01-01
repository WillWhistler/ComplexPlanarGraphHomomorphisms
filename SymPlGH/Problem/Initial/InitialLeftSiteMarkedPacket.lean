module

public import SymPlGH.Problem.Initial.InitialLeftPrintedHostReplay
public import SymPlGH.Problem.Initial.InitialNativeSiteArmCount
public import SymPlGH.Problem.NativeRight.NativeRightFieldInclusion

/-!
# The original left mark and its source-one decoder at any degree

The original reversed arm count fixes the mirrored return. The
executed field label keeps the whole original mark word, and the
matched decoder uses the genuine mirrored source and its adjoint.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.CopyPartition
open scoped Matrix Kronecker Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R) (x : FieldedNonzeroConnectedInput D.residuePalette)
  (v : Fin x.val.val.val.val.graph.val.leftVertices)

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "site" => (.inl v : PublicExteriorSite graph)
local notation "m" => (checkerboardArmWord (checkerboardPrintedSiteRow graph site)).length

/-- The literal combined field chosen by the number of the
unchanged original left vertex. -/
def initialLeftSiteMark : Fin D.presentation.leftFields.length :=
  D.leftFramedWordLabelProgram.run (x.val.val.val.val.leftMarks v)

/-- The left site has a positive number of arms. -/
theorem initialLeftSiteArmCount_pos : 0 < m :=
  checkerboardNativeSiteArmCount_pos graph (run).success x.val.property.1.1 site (x.val.property.2 site)

/-- The grade of a left site mark is twice its arm count modulo the left order. -/
theorem initialLeftSiteMark_grade :
    D.residuePalette.left_grade (initialLeftSiteMark D x v) = (2*m) % D.residuePalette.leftOrder := by
  have count : 2*m = (graph).val.leftDegree v := by
    let seed := (fieldedNonzeroConnectedSeedProgram D.residuePalette).run x
    exact checkerboardPrintedArmCount_twice_degree D.presentation seed.val site (seed.property.2 site)
  rw [count]
  exact (D.leftFramedWordLabelProgram_spec (x.val.val.val.val.leftMarks v)).1.trans (x.val.val.val.property.1.1 v)

/-- The left field of the initial left site mark is the graded product of the left fields of the
    vertex's marks. -/
theorem initialLeftSiteMark_table :
    D.presentation.leftFields.get (initialLeftSiteMark D x v) =
      gradedProductTable D.presentation.leftFields (x.val.val.val.val.leftMarks v) :=
  (D.leftFramedWordLabelProgram_spec (x.val.val.val.val.leftMarks v)).2

variable {period phasePeriod : ℕ}

/-- The return at an original left site is the genuine mate of
its whole mirrored carry, based at mirror minus one. -/
def leftMirrorReturnAt (wide : 1 < period) (divides : phasePeriod ∣ period)
    (twoPower : ∃ a : ℕ, phasePeriod = 2^a) (arms : ℕ) : RightCarryLabel period phasePeriod :=
  (RightCarryLabel.endsAt divides twoPower (leftMirrorBase wide divides) arms).mate

section Charge

variable {D x v} (wide : 1 < period) (divides : phasePeriod ∣ period)
  (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (dl : D.transpose.residuePalette.leftOrder ∣ period) (dr : D.transpose.residuePalette.rightOrder ∣ period)

local notation "pal" => D.transpose.residuePalette
local notation "mark" => initialLeftSiteMark D x v
local notation "ret" => leftMirrorReturnAt wide divides twoPower m

include dl dr in
/-- The mirrored return compensates the actual original left
mark, with the full original count before taking its residue. -/
theorem initialLeftMirrorReturn_compensates :
    (pal).right_grade mark + 2*(ret).power.val ≡ 0 [MOD (pal).rightOrder] := by
  let A := RightCarryLabel.endsAt divides twoPower (leftMirrorBase wide divides) m
  have mate := congrArg Prod.snd (RightCarryLabel.mate_currents (R := pal) dl dr A)
  change ((2*(ret).power.val : ℕ) : ZMod (pal).rightOrder) =
    -((2*A.power.val : ℕ) : ZMod (pal).rightOrder) at mate
  have count : ((2*A.power.val : ℕ) : ZMod (pal).rightOrder) = ((2*m : ℕ) : ZMod (pal).rightOrder) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (((Nat.mod_modEq m period).mul_left 2).of_dvd dr)
  have grade : (pal).right_grade mark = (2*m) % (pal).rightOrder := initialLeftSiteMark_grade D x v
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_add,Nat.cast_zero,grade,
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq (2*m) (pal).rightOrder),mate,count,add_neg_cancel]

include dl dr in
theorem left_mirror_field_current :
    shoreComponent (pal) true ((2*(ret).power.val : ℕ) : (pal).PortCurrent) =
      -(EffectiveProduct.markGrade (pal) true (x.val.val.val.val.leftMarks v) : ZMod (pal).rightOrder) := by
  have closes := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (initialLeftMirrorReturn_compensates (D := D)
    (x := x) (v := v) wide divides twoPower dl dr)
  rw [Nat.cast_add,Nat.cast_zero] at closes
  have written := (D.leftFramedWordLabelProgram_spec (x.val.val.val.val.leftMarks v)).1
  have reads : ((EffectiveProduct.markGrade (pal) true (x.val.val.val.val.leftMarks v) : ℕ) :
      ZMod (pal).rightOrder) = ((pal).right_grade mark : ZMod (pal).rightOrder) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    change ((x.val.val.val.val.leftMarks v).map D.residuePalette.left_grade).sum ≡ D.residuePalette.left_grade mark
      [MOD D.residuePalette.leftOrder]
    rw [initialLeftSiteMark,written]
    exact (Nat.mod_modEq _ _).symm
  change ((2*(ret).power.val : ℕ) : ZMod (pal).rightOrder) = _
  rw [reads]
  exact eq_neg_iff_add_eq_zero.mpr (by rwa [add_comm])

/-- The single original marked point on the matched mirrored
field pin, before its paid decoder. -/
def initialLeftMirrorSiteFieldState :
    MarkedRectangularOperator (pal) Fin.elim0 (fun _ : Fin 1 => true) Fin.elim0
      (fun _ => ((2*(ret).power.val : ℕ) : (pal).PortCurrent)) :=
  markedPointState (pal) true (x.val.val.val.val.leftMarks v) _
    (left_mirror_field_current (D := D) (x := x) (v := v) wide divides twoPower dl dr)

/-- The left mirror site field state has, at colour `j`, the entry of the marked left field at `j`. -/
theorem initialLeftMirrorSiteFieldState_table (j : Fin q) :
    (initialLeftMirrorSiteFieldState (D := D) (x := x) (v := v) wide divides twoPower dl dr).table
      (fun _ => Sum.inr j) Fin.elim0 = D.presentation.leftFields.get mark j := by
  rw [initialLeftMirrorSiteFieldState,markedPointState_table,
    dite_eq_left (show shoreSide (Sum.inr j : Fin q ⊕ Fin q) = true from rfl),shoreWordValue_right]
  exact congrFun (initialLeftSiteMark_table D x v).symm j

end Charge

variable {D x v}
  {L : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData L) (MR : NativeBankShoreData T)
  (C : D.transpose.RightEntranceCarriers MR.control period phasePeriod) (B : FramedCyclicPresentation D phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "pal" => D.transpose.residuePalette
local notation "mark" => initialLeftSiteMark D x v
local notation "f" => D.transpose.presentation.rightFields.get mark
local notation "src" => C.source ML.control
local notation "ret" => leftMirrorReturnAt C.large divides twoPower m
local notation "h" => (fun _ : Fin 1 => -((2*(ret).power.val : ℕ) : (pal).PortCurrent))
local notation "W" => (C.packetAt ML.control ret).val
local notation "oneSite" => (fun _ : Fin 1 => true)
local notation
    "rows" => rightRequestedRows (P := D.transpose.presentation) MR.control.conjugate f (ret).finish.val (ret).start.val
local notation "mass" => Finset.card (Finset.filter (fun j : Fin q => f j ≠ 0) Finset.univ)
local notation "J" =>
  (D.transpose.rightCarryChartForControl (half := (ret).power.val) MR.control C.positive C.hadamard C.fine
    (C.coarse (ret).power)).carryChart

end SymPlGH.Record
