module

public import SymPlGH.Problem.Marked.MarkedCodeProjectionFan
public import SymPlGH.Problem.Placed.PlacedUnaryPalette
public import SymPlGH.Problem.Masked.MaskedAnchorCap
public import SymPlGH.Problem.Masked.MaskedNeutralOriginalPlacement
public import SymPlGH.Problem.Marked.MarkedAnchoredNeutralRigidity
public import SymPlGH.Problem.Placed.PlacedFieldReaderGram

/-!
# Place the cap at the copied mask point

Put the literal neutral mask at the incoming code port and the
same mask at the outgoing port. The two carrier equality wires
retain the old carrier assignment. The two code sums run over the
same numbered class, leaving its exact size in the field payment.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.PlacedNeutralClassRectangle

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding controlEmbedding_complete)
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}
local notation "read" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))
local notation "Colour" => Fin q ⊕ Fin q
abbrev pin_placedAnchorCap := controlEmbedding q q
private abbrev twoPins := returnAppendPins (pin_placedAnchorCap (q := q)) (pin_placedAnchorCap (q := q))
private abbrev maskPort (i : Fin q) : Fin 1 → Colour := fun _ => .inr i

theorem mask_neutral {f : Fin q → P.field.K} (M : PlacedUnaryField R true 0 (f ∘ rightUnaryIndex)) :
    M.gadget.HasNeutralPorts := by
  intro i
  rw [Fin.eq_zero i]
  change M.gadget.unaryCurrent = 0
  exact neg_eq_zero.mp M.compensated

def maskState {f : Fin q → P.field.K} (M : PlacedUnaryField R true 0 (f ∘ rightUnaryIndex)) :
    UniformNeutralMarkedOperator R true 0 1 := .ofUniformContour M.gadget (mask_neutral M)

def maskEffect {f : Fin q → P.field.K} (M : PlacedUnaryField R true 0 (f ∘ rightUnaryIndex)) :
    UniformNeutralMarkedOperator R true 1 0 := .ofUniformContour M.gadget (mask_neutral M)

private theorem maskState_table {f : Fin q → P.field.K} (M : PlacedUnaryField R true 0 (f ∘ rightUnaryIndex))
    (i : Fin q) (empty : Fin 0 → Colour) :
    (maskState M).table (maskPort i) empty = M.scale * f i := by
  rw [maskState,UniformNeutralMarkedOperator.table_ofUniformContour]
  have word : Fin.append (empty ∘ Fin.rev) (maskPort i) = maskPort i := by
    funext k
    fin_cases k; rfl
  rw [word]
  exact M.read ⟨.inr i,rfl⟩

private theorem maskEffect_table {f : Fin q → P.field.K} (M : PlacedUnaryField R true 0 (f ∘ rightUnaryIndex))
    (i : Fin q) (empty : Fin 0 → Colour) :
    (maskEffect M).table empty (maskPort i) = M.scale * f i := by
  rw [maskEffect,UniformNeutralMarkedOperator.table_ofUniformContour]
  have word : Fin.append (maskPort i ∘ Fin.rev) empty = maskPort i := by
    funext k
    fin_cases k; rfl
  rw [word]
  exact M.read ⟨.inr i,rfl⟩

private theorem complete_two (x : Fin 2 → Colour)
    (typed : ∀ i, shoreSide (x i) = true) : x ∈ Set.range (twoPins (q := q)) := by
  have shores : Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) = fun _ : Fin 2 => true := by
    funext i
    fin_cases i <;> rfl
  exact returnAppendPins_complete pin_placedAnchorCap pin_placedAnchorCap controlEmbedding_complete controlEmbedding_complete x
    (by simpa only [shores] using typed)

private theorem twoPins_apply (i j : Fin q) : twoPins (i,j) = ![Sum.inr i,Sum.inr j] := by
  funext k
  fin_cases k <;> rfl

/-- Use the literal mask at the two code sites and preserve the
original carrier through its neutral equality wire. -/
def placedAnchorCap {C : MaskedHadamardClassNumbering H S} (G : PlacedNeutralClassRectangle C R)
    {f : Fin q → P.field.K} (M : PlacedUnaryField R true 0 (f ∘ rightUnaryIndex))
    (wire : UniformNeutralMarkedOperator R true 1 1) : UniformNeutralMarkedOperator R true 1 1 :=
  (((maskState M).parallel wire).series G.operator).series (wire.parallel (maskEffect M))

/-- The two occurrences of the mask read the same class index.
The cap value is the real normalized anchor table with the original
number-field coefficients and the nonzero class-size multiplier. -/
theorem placedAnchorCap_read {C : MaskedHadamardClassNumbering H S} (G : PlacedNeutralClassRectangle C R)
    {f : Fin q → P.field.K} (M : PlacedUnaryField R true 0 (f ∘ rightUnaryIndex))
    (maskRead : ∀ i, read (f i) = if i ∈ S then 1 else 0)
    (wire : UniformNeutralMarkedOperator R true 1 1) (w : P.field.K)
    (wireRead : ∀ a b : Fin q, wire.table (pin_placedAnchorCap a) (pin_placedAnchorCap b) = if a = b then w else 0)
    (a b : Fin q) :
    read ((G.placedAnchorCap M wire).table (pin_placedAnchorCap a) (pin_placedAnchorCap b)) =
      read (w^2 * M.scale^2 * G.scalar⁻¹ * (S.card : P.field.K)) * (C.anchorCap a b : ℂ) := by
  let start := (maskState M).parallel wire
  let finish := wire.parallel (maskEffect M)
  let A := (start.table.submatrix twoPins pin_placedAnchorCap).map read
  let E := (finish.table.submatrix pin_placedAnchorCap twoPins).map read
  let N := (G.operator.table.submatrix twoPins twoPins).map read
  let φ (i : Fin q) : ℂ := if i ∈ S then 1 else 0
  let w₀ := read w
  let m := read M.scale
  let g := read (G.scalar⁻¹)
  let z := (S.card : ℂ)⁻¹
  let V := C.neutralPassage
  have startRead (i x y : Fin q) : A (i,x) y = (m * φ i) * (if x = y then w₀ else 0) := by
    have entry := UniformNeutralMarkedOperator.table_parallel (maskState M) wire
      Fin.elim0 (pin_placedAnchorCap y) (maskPort i) (pin_placedAnchorCap x)
    have one : Fin.append (Fin.elim0 : Fin 0 → Colour) (pin_placedAnchorCap y) = pin_placedAnchorCap y := by
      funext k
      fin_cases k; rfl
    rw [one,maskState_table,wireRead] at entry
    change read (((maskState M).parallel wire).table (Fin.append (maskPort i) (pin_placedAnchorCap x)) (pin_placedAnchorCap y)) = _
    rw [entry,map_mul,map_mul,maskRead]
    by_cases same : x = y <;> simp [same,φ,m,w₀]
  have finishRead (x y j : Fin q) : E x (y,j) = (if x = y then w₀ else 0) * (m * φ j) := by
    have entry := UniformNeutralMarkedOperator.table_parallel wire (maskEffect M)
      (pin_placedAnchorCap y) (maskPort j) (pin_placedAnchorCap x) Fin.elim0
    have one : Fin.append (pin_placedAnchorCap x) (Fin.elim0 : Fin 0 → Colour) = pin_placedAnchorCap x := by
      funext k
      fin_cases k; rfl
    rw [one,maskEffect_table,wireRead] at entry
    change read ((wire.parallel (maskEffect M)).table (pin_placedAnchorCap x) (Fin.append (pin_placedAnchorCap y) (maskPort j))) = _
    rw [entry,map_mul,map_mul,maskRead]
    by_cases same : x = y <;> simp [same,φ,m,w₀]
  have neutralRead (x y i j : Fin q) : N (x,j) (i,y) =
      (g*z) * V (x,(C.column j).1) ((C.column i).1,y) := by
    have entry := G.entry x y i j
    change read (G.operator.table (twoPins (x,j)) (twoPins (i,y))) = _
    rw [twoPins_apply,twoPins_apply]
    have pay : read (G.operator.table ![.inr x,.inr j] ![.inr i,.inr y]) =
        g * read (G.scalar * G.operator.table ![.inr x,.inr j] ![.inr i,.inr y]) := by
      change _ = read (G.scalar⁻¹) * read _
      rw [← map_mul,inv_mul_cancel_left₀ G.scalarLive]
    rw [pay,entry,← mul_assoc]
  have series := (start.series G.operator).table_series_submatrix finish pin_placedAnchorCap twoPins pin_placedAnchorCap complete_two
  rw [start.table_series_submatrix G.operator pin_placedAnchorCap twoPins twoPins complete_two] at series
  have readback : read ((G.placedAnchorCap M wire).table (pin_placedAnchorCap a) (pin_placedAnchorCap b)) = (E * (N * A)) a b := by
    have mapped : (((start.series G.operator).series finish).table.submatrix pin_placedAnchorCap pin_placedAnchorCap).map read =
        E * (N * A) := by
      rw [series,Matrix.map_mul,Matrix.map_mul]
    exact congrArg (fun B : Matrix (Fin q) (Fin q) ℂ => B a b) mapped
  have first (x j y : Fin q) : (N * A) (x,j) y =
      ∑ i, ((g*z) * V (x,(C.column j).1) ((C.column i).1,y)) * ((m * φ i) * w₀) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [startRead,neutralRead,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have second : (E * (N * A)) a b =
      ∑ j, (w₀ * (m * φ j)) * ∑ i, ((g*z) * V (a,(C.column j).1) ((C.column i).1,b)) * ((m * φ i) * w₀) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
    simp only [finishRead,first,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  let value := V (a,C.referenceClass) (C.referenceClass,b)
  have supportSet : (Finset.univ : Finset (Fin q)).filter (fun i => i ∈ S) = S := by
    ext i
    simp
  have inner (j : Fin q) (active : j ∈ S) :
      (∑ i, ((g*z) * V (a,(C.column j).1) ((C.column i).1,b)) * ((m * φ i) * w₀)) =
        (S.card : ℂ) * (((g*z) * value) * (m*w₀)) := by
    have single (i : Fin q) : ((g*z) * V (a,(C.column j).1) ((C.column i).1,b)) * ((m * φ i) * w₀) =
        if i ∈ S then ((g*z) * value) * (m*w₀) else 0 := by
      by_cases inMask : i ∈ S
      · simp only [φ,inMask,ite_true,mul_one,(C.maskClass i).mpr inMask,(C.maskClass j).mpr active,value]
      · simp only [φ,inMask,ite_false,mul_zero,zero_mul]
    simp only [single, ← Finset.sum_filter, supportSet, Finset.sum_const, nsmul_eq_mul]
  have outer (j : Fin q) :
      (w₀ * (m * φ j)) * (∑ i, ((g*z) * V (a,(C.column j).1) ((C.column i).1,b)) * ((m * φ i) * w₀)) =
        if j ∈ S then (w₀*m) * ((S.card : ℂ) * (((g*z) * value) * (m*w₀))) else 0 := by
    by_cases active : j ∈ S
    · rw [inner j active]
      simp only [φ,active,ite_true,mul_one]
    · simp only [φ,active,ite_false,mul_zero,zero_mul]
  have cardLive : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr ⟨C.anchor.val,C.anchor.property⟩).ne'
  rw [readback,second]
  simp only [outer, ← Finset.sum_filter, supportSet, Finset.sum_const, nsmul_eq_mul,
    map_mul,map_pow,map_natCast, C.anchorCap_read]
  change (S.card : ℂ) * ((w₀*m) * ((S.card : ℂ) * (((g*z) * value) * (m*w₀)))) =
    w₀^2 * m^2 * g * (S.card : ℂ) * value
  dsimp only [z]
  field_simp

end SymPlGH.TwoSorted.PlacedNeutralClassRectangle
