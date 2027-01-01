module

public import SymPlGH.Problem.Native.NativeUnmirrorControl
public import SymPlGH.Problem.NativeRight.NativeRightEntranceCarriers
public import SymPlGH.Problem.BlackFace.BlackFaceCyclicCap
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardLeaf

/-!
# The two direct host rails at the original left site

The neutral original left colour is copied into two genuine signed
equality paths. Both physical output pins stay on the original
left shore, with opposite currents and their exact field payments.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
open scoped Classical Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {control : CheckerboardEncoderControl (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (C : D.transpose.RightEntranceCarriers control period phasePeriod)

local notation "K" => D.presentation.field.K
local notation "emb" => D.presentation.field.complexEmbedding
local notation "pal" => D.residuePalette
local notation "Colour" => Fin q ⊕ Fin q
local notation "site" => (fun _ : Fin 1 => false)
local notation "oldControl" => D.unmirrorControl control

abbrev periodPositive := Nat.zero_lt_of_lt C.large
abbrev InitialLeftHostLeaf.primal := signedLeftPath (pal) period (periodPositive C) C.leftDivides C.rightDivides
open InitialLeftHostLeaf
abbrev InitialLeftHostLeaf.dual := negativeSignedLeftPath (pal) period (periodPositive C) C.leftDivides C.rightDivides

/-- The original host factor with exactly its two physical left
outlets in primal-then-dual order. -/
def originalLeftEntranceHostLeaf :
    MarkedRectangularOperator (pal) site (Fin.append site site) 0
      (Fin.append (fun _ : Fin 1 => (1 : (pal).PortCurrent)) (fun _ : Fin 1 => -1)) :=
  nativeCheckerboardLeaf (oldControl).wire (primal C) (dual C)

private theorem wireRead (x z : Colour) :
    (oldControl).wire.table (fun _ => x) (fun _ => z) =
      if z = x ∧ shoreSide x = false then ((oldControl).wireScale : K) else 0 := by
  rcases x with i | i
  · rcases z with j | j
    · change (oldControl).wire.table
        (singleHostNumbering (oppositePacketColour (rightCarryColour q q)) i)
        (singleHostNumbering (oppositePacketColour (rightCarryColour q q)) j) = _
      rw [(oldControl).readWire]
      by_cases same : i = j
      · subst j
        rw [ite_eq_left rfl,ite_eq_left ⟨rfl,rfl⟩]
      · rw [ite_eq_right same,ite_eq_right (fun hit => same (Sum.inl.inj hit.1).symm)]
    · rw [(oldControl).wire.table_eq_zero_of_wrong_input]
      · rfl
      · intro left
        cases left 0
  · rw [(oldControl).wire.table_eq_zero_of_wrong_output]
    · exact (ite_eq_right (fun typed => Bool.noConfusion typed.2)).symm
    · intro left
      cases left 0

/-- Includes the neutral control payment and the two signed equality
paths on the fixed exact coefficient field. -/
def originalLeftEntranceHostLeafUnit : Kˣ :=
  Units.mk0 (((oldControl).wireScale : K) * ((q : K)*(q : K))^2) (by
    let _ : CharZero K := D.presentation.field.intoQbar.charZero
    have live : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr C.positive.ne'
    exact mul_ne_zero (oldControl).wireScale.ne_zero (pow_ne_zero _ (mul_ne_zero live live)))

/-- The two retained left host rails are the original coordinate
columns after paying the one exact nonzero field unit. -/
theorem originalLeftEntranceHostLeaf_table
    (hadamard : D.presentation.complexMatrix.IsHadamard) (i a b : Fin q) :
    (C.originalLeftEntranceHostLeaf).table
      (Fin.append (fun _ => (Sum.inl a : Colour)) (fun _ => Sum.inl b)) (fun _ => Sum.inl i) =
      (C.originalLeftEntranceHostLeafUnit : K) * (if a = i ∧ b = i then 1 else 0) := by
  have torsion (x y : Fin q) : D.presentation.block x y ^ period = 1 := by
    have h := C.torsion y x
    rwa [D.transpose_block] at h
  have path (x y : Fin q) :
      parallelPathConnector D.presentation.block period x y = scaledEqualityConnector (q : K) x y := by
    simpa only [one_pow,mul_one] using cyclicParallelPath_eq_scaledEquality (P := D.presentation)
      (H := D.presentation) period (periodPositive C) (RingHom.id K) 1 (by intro x y; simp) torsion hadamard x y
  rw [originalLeftEntranceHostLeaf,table_nativeCheckerboardLeaf _ _ _ _ (wireRead (D := D)) _ _ _ rfl,
    signedLeftPath_table _ _ _ _ _ _ path,negativeSignedLeftPath_table _ _ _ _ _ _ path]
  by_cases left : a = i <;> by_cases right : b = i <;>
    simp [left,right,originalLeftEntranceHostLeafUnit,shoreSide,pow_two]

/-- The normalized left coordinate chart on the two direct host
rails, including pins outside their physical shore. -/
def originalLeftEntranceHostLeafChart : Matrix (Fin (1+1) → Colour) (Fin q) ℂ :=
  Matrix.of fun pins i => if pins 0 = Sum.inl i ∧ pins 1 = Sum.inl i then 1 else 0

/-- For a Hadamard presentation, the embedded left entrance host leaf times the packet chart is the
    embedded leaf unit times the left entrance host leaf chart. -/
theorem originalLeftEntranceHostLeafChart_read
    (hadamard : D.presentation.complexMatrix.IsHadamard) :
    (C.originalLeftEntranceHostLeaf).table.map emb * (oldControl).hostPacketCut.chart =
      emb (C.originalLeftEntranceHostLeafUnit : K) • (originalLeftEntranceHostLeafChart (q := q)) := by
  ext pins i
  let E := (C.originalLeftEntranceHostLeaf).table.map emb
  let h := singleHostNumbering (oppositePacketColour (rightCarryColour q q))
  have input : (oldControl).hostPacketCut.chart.col i = Pi.single (h i) 1 := by
    funext a
    change (if a = h i then (1 : ℂ) else 0) = _
    simp [Pi.single_apply]
  change (E *ᵥ (oldControl).hostPacketCut.chart.col i) pins = _
  rw [input,Matrix.mulVec_single_one]
  obtain ⟨⟨f,g⟩,rfl⟩ := (Fin.appendEquiv 1 1).surjective pins
  have names (v : Fin 1 → Colour) : v = fun _ => v 0 := by funext j; rw [Fin.eq_zero j]
  rw [names f,names g]
  rcases f 0 with a | a <;> rcases g 0 with b | b
  · change emb ((C.originalLeftEntranceHostLeaf).table
      (Fin.append (fun _ => Sum.inl a) (fun _ => Sum.inl b)) (fun _ => Sum.inl i)) =
      emb (C.originalLeftEntranceHostLeafUnit : K) * if Sum.inl a = Sum.inl i ∧ Sum.inl b = Sum.inl i then 1 else 0
    rw [C.originalLeftEntranceHostLeaf_table hadamard,map_mul]
    by_cases same : a = i ∧ b = i <;> simp [same]
  · change emb ((C.originalLeftEntranceHostLeaf).table
      (Fin.append (fun _ => Sum.inl a) (fun _ => Sum.inr b)) (fun _ => Sum.inl i)) = _
    rw [(C.originalLeftEntranceHostLeaf).table_eq_zero_of_wrong_output, map_zero]
    · change (0 : ℂ) = emb (C.originalLeftEntranceHostLeafUnit : K) *
        (if (Sum.inl a : Colour) = .inl i ∧ (Sum.inr b : Colour) = .inl i then 1 else 0)
      simp
    · intro typed
      exact Bool.false_ne_true (typed (Fin.natAdd 1 0)).symm
  · change emb ((C.originalLeftEntranceHostLeaf).table
      (Fin.append (fun _ => Sum.inr a) (fun _ => Sum.inl b)) (fun _ => Sum.inl i)) = _
    rw [(C.originalLeftEntranceHostLeaf).table_eq_zero_of_wrong_output, map_zero]
    · change (0 : ℂ) = emb (C.originalLeftEntranceHostLeafUnit : K) *
        (if (Sum.inr a : Colour) = .inl i ∧ (Sum.inl b : Colour) = .inl i then 1 else 0)
      simp
    · intro typed
      exact Bool.false_ne_true (typed (Fin.castAdd 1 0)).symm
  · change emb ((C.originalLeftEntranceHostLeaf).table
      (Fin.append (fun _ => Sum.inr a) (fun _ => Sum.inr b)) (fun _ => Sum.inl i)) = _
    rw [(C.originalLeftEntranceHostLeaf).table_eq_zero_of_wrong_output, map_zero]
    · change (0 : ℂ) = emb (C.originalLeftEntranceHostLeafUnit : K) *
        (if (Sum.inr a : Colour) = .inl i ∧ (Sum.inr b : Colour) = .inl i then 1 else 0)
      simp
    · intro typed
      exact Bool.false_ne_true (typed (Fin.castAdd 1 0)).symm

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
