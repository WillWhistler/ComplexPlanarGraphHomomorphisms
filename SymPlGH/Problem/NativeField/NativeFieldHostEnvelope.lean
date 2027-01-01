module

public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Problem.NativeField.NativeFieldSourceCable
public import SymPlGH.Problem.Placed.PlacedFieldRange
public import SymPlGH.Problem.Marked.MarkedRectangularReflection

/-!
# The selected field envelope in original host order

The conjugated literal reader sends the occupied charged right cut
into the left matrix host. Reflect its two-port output so its first
algebraic coordinate is on the first source rail. The one-port
source and all field labels and currents are retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent} {mass : ℕ}
  {conj : P.field.K →+* P.field.K} {rows : Fin q → Fin q × Fin q → P.field.K}

local notation "embed" => P.field.complexEmbedding
local notation "X" => FieldReaderClass rows
local notation "host" => neutralChannelWord false
local notation "H" => physicalPinChart (physicalChannelNumbering (leftFieldHostColours q))
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "pins" => physicalChannelNumbering (leftFieldHostColours q)

private theorem fieldOutput_reflect (t : Fin q × Fin q) :
    outputEmbedding q q t ∘ Fin.rev = pins t := by
  funext i
  fin_cases i <;> rfl

theorem fieldSingleton_reflect {S : Type*} (x : Fin 1 → S) : x ∘ Fin.rev = x :=
  funext fun i => congrArg x (Subsingleton.elim i.rev i)

/-- The conjugated reader has the charged field source and the
neutral matrix-host target, in the original boundary order. -/
def placedFieldHostEnvelope (F : MarkedRectangularOperator R rightControl leftOutputs p 0)
    (M : MarkedMirrorPlacement R) : MarkedRectangularOperator R rightControl host (-p) 0 :=
  (F.conjugate M).reflect.castWordsAndCurrents rfl (funext fun i => by fin_cases i <;> rfl)
    (fieldSingleton_reflect (-p)) (by rw [neg_zero]; rfl)

/-- The marked host envelope is the occupied class chart into the
ordered matrix range, with its unchanged original field coefficient. -/
theorem placedFieldHostEnvelope_table
    (F : MarkedRectangularOperator R rightControl leftOutputs p 0) (M : MarkedMirrorPlacement R)
    (chart : FieldReaderClassChart conj rows mass) (positive : 0 < mass)
    [Fintype X]
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ i j, P.block i j ^ (M.period-1) = conj (P.block i j))
    (left : ∀ m i, P.leftFields.get (M.leftLabel m) i = conj (P.leftFields.get m i))
    (right : ∀ m j, P.rightFields.get (M.rightLabel m) j = conj (P.rightFields.get m j))
    (read : ∀ y x, F.table (outputEmbedding q q x) (controlEmbedding q q y) = (q : P.field.K) * rows y x) :
    let J := fieldClassInclusion chart embed
    let root : ℂ := (Real.sqrt (mass : ℝ) : ℂ) * (Real.sqrt (chart.width : ℝ) : ℂ)
    (placedFieldHostEnvelope F M).table.map embed = embed q •
      (H * (root • fieldRangeInclusion embed rows mass) * (K * J)ᴴ) := by
  intro J root
  let U := fieldRangeInclusion embed rows mass
  let T := conjugatedFieldMatrix embed rows
  let E := placedFieldHostEnvelope F M
  have unreflect : (E.table.submatrix pins (controlEmbedding q q)).map embed =
      ((F.conjugate M).table.submatrix (outputEmbedding q q) (controlEmbedding q q)).map embed := by
    ext t j
    simp only [E,placedFieldHostEnvelope,table_castWordsAndCurrents,Matrix.map_apply,Matrix.submatrix_apply]
    simpa only [fieldOutput_reflect,fieldSingleton_reflect] using
      congrArg embed ((F.conjugate M).table_reflect (outputEmbedding q q t) (controlEmbedding q q j))
  have base : (E.table.submatrix pins (controlEmbedding q q)).map embed = embed q • T := by
    rw [unreflect]
    simpa only [T,map_natCast,star_natCast] using placedConjugateFieldMatrix_table F M embed conj
      compatible edge left right rows (q : P.field.K) read
  change E.table.map embed = _
  rw [table_map_numberedSupport E (controlEmbedding q q) pins controlEmbedding_complete
    (physicalChannelNumbering_complete (leftFieldHostColours q) (leftFieldHostColours_complete q)) embed T q base]
  have factor : T = root • (U * Jᴴ) := conjugatedFieldMatrix_factor chart embed positive
  rw [factor,Matrix.conjTranspose_mul]
  simp only [U,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

/-- The return through the same genuine reader closes its charged
line and retains the two neutral left sites in their original order. -/
def orderedFieldHostReturn (F : MarkedRectangularOperator R rightControl leftOutputs p 0)
    (M : MarkedMirrorPlacement R) : MarkedRectangularOperator R host host 0 0 :=
  let word : leftOutputs ∘ Fin.rev = host := funext fun i => by fin_cases i <;> rfl
  let current : (- (0 : Fin 2 → R.PortCurrent)) ∘ Fin.rev = 0 := by rw [neg_zero]; rfl
  (placedFieldHostReturn F M).reflect.castWordsAndCurrents word word current current

/-- The original host return is the projection onto the individual
field range, with a scalar entirely in the original coefficient field. -/
theorem orderedFieldHostReturn_table
    (F : MarkedRectangularOperator R rightControl leftOutputs p 0) (M : MarkedMirrorPlacement R)
    (chart : FieldReaderClassChart conj rows mass) (positive : 0 < mass) [Fintype X]
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ i j, P.block i j ^ (M.period-1) = conj (P.block i j))
    (left : ∀ m i, P.leftFields.get (M.leftLabel m) i = conj (P.leftFields.get m i))
    (right : ∀ m j, P.rightFields.get (M.rightLabel m) j = conj (P.rightFields.get m j))
    (read : ∀ y x, F.table (outputEmbedding q q x) (controlEmbedding q q y) = (q : P.field.K) * rows y x) :
    let V := fieldRangeInclusion embed rows mass
    let scale := (q : P.field.K)^2 * ((mass : P.field.K) * (chart.width : P.field.K))
    (orderedFieldHostReturn F M).table.map embed = embed scale • (H * (V * Vᴴ) * Hᴴ) := by
  intro V scale
  let Q := orderedFieldHostReturn F M
  have unreflect : (Q.table.submatrix pins pins).map embed =
      ((placedFieldHostReturn F M).table.submatrix (outputEmbedding q q) (outputEmbedding q q)).map embed := by
    ext x y
    simp only [Q,orderedFieldHostReturn,table_castWordsAndCurrents,Matrix.map_apply,Matrix.submatrix_apply]
    simpa only [fieldOutput_reflect] using congrArg embed
      ((placedFieldHostReturn F M).table_reflect (outputEmbedding q q x) (outputEmbedding q q y))
  have readQ := placedFieldHostReturn_table F M embed conj compatible edge left right rows (q : P.field.K)
    read chart positive
  rw [map_natCast,← pow_two] at readQ
  have complete := physicalChannelNumbering_complete (leftFieldHostColours q) (leftFieldHostColours_complete q)
  exact table_map_numberedSupport Q pins pins complete complete embed (V * Vᴴ) scale (unreflect.trans readQ)

end SymPlGH.TwoSorted.FieldReaderCycle
