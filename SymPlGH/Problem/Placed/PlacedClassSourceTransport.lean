module

public import SymPlGH.Core.SquareBundlePassage
public import SymPlGH.Problem.Marked.MarkedChartSewing
public import SymPlGH.Problem.Masked.MaskedNeutralSelfPassage
public import SymPlGH.Problem.Masked.MaskedHadamardSourceTransport
public import SymPlGH.Problem.Native.NativeSquareClassGram

/-!
# Transport a placed passage to the other shore

The two source factors are an original edge and its placed adjoint.
The class mean supplies the spectator identity at each end. The two
analytic source normalizations combine into the integer size of the
carrier, so the payment is in the original field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

namespace MarkedRectangularOperator

variable {l r n a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {code : Fin n → Bool} {old : Fin a → Bool} {new : Fin b → Bool}
  {c : Fin n → R.PortCurrent} {p : Fin a → R.PortCurrent} {t : Fin b → R.PortCurrent}

/-- Change the carrier using placed maps in both directions, keeping the
code word on its original side and the specified currents at every cut. -/
def transportCarrier
    (wire : MarkedRectangularOperator R code code c c)
    (back : MarkedRectangularOperator R new old t p)
    (forward : MarkedRectangularOperator R old new p t)
    (cross : MarkedRectangularOperator R (Fin.append code old) (Fin.append old code)
      (Fin.append c p) (Fin.append p c)) :
    MarkedRectangularOperator R (Fin.append code new) (Fin.append new code)
      (Fin.append c t) (Fin.append t c) :=
  (((wire.parallel back).series cross).series (forward.parallel wire))

/-- The ordered charts give the exact transported matrix and multiply the
four field scales from the two comparisons and two code wires. -/
theorem table_map_transportCarrier
    {D X Y : Type} [Fintype D] [Fintype X] [Fintype Y] [DecidableEq D]
    (wire : MarkedRectangularOperator R code code c c)
    (back : MarkedRectangularOperator R new old t p)
    (forward : MarkedRectangularOperator R old new p t)
    (cross : MarkedRectangularOperator R (Fin.append code old) (Fin.append old code)
      (Fin.append c p) (Fin.append p c))
    (read : P.field.K →+* ℂ) (J : Matrix (Fin n → Fin l ⊕ Fin r) D ℂ)
    (A : Matrix (Fin a → Fin l ⊕ Fin r) X ℂ) (B : Matrix (Fin b → Fin l ⊕ Fin r) Y ℂ)
    (jIso : Jᴴ * J = 1) [DecidableEq X] (aIso : Aᴴ * A = 1)
    (U : Matrix Y X ℂ) (T : Matrix (X × D) (D × X) ℂ) (w v u s : P.field.K)
    (wireRead : wire.table.map read = read w • (J * Jᴴ))
    (backRead : back.table.map read = read v • (A * Uᴴ * Bᴴ))
    (forwardRead : forward.table.map read = read u • (B * U * Aᴴ))
    (crossRead : cross.table.map read = read s •
      (orderedProductChart A J * T * (orderedProductChart J A)ᴴ)) :
    (wire.transportCarrier back forward cross).table.map read = read ((u*w)*(s*(w*v))) •
      (orderedProductChart B J * transportCodePassage U T * (orderedProductChart J B)ᴴ) := by
  have ident : wire.table.map read = read w • (J * (1 : Matrix D D ℂ) * Jᴴ) := by
    simpa only [Matrix.mul_one] using wireRead
  have start := table_map_parallel_supported wire back read J J B A 1 Uᴴ w v ident backRead
  have finish := table_map_parallel_supported forward wire read A B J J U 1 u w forwardRead ident
  have first := table_map_series_supported (wire.parallel back) cross read
    (orderedProductChart J B) (orderedProductChart J A) (orderedProductChart A J)
    ((1 : Matrix D D ℂ) ⊗ₖ Uᴴ) T (w*v) s
    (orderedProductChart_isometry J A jIso aIso) start crossRead
  have full := table_map_series_supported ((wire.parallel back).series cross) (forward.parallel wire)
    read (orderedProductChart J B) (orderedProductChart A J) (orderedProductChart B J)
    (T * ((1 : Matrix D D ℂ) ⊗ₖ Uᴴ)) (U ⊗ₖ (1 : Matrix D D ℂ)) (s*(w*v)) (u*w)
    (orderedProductChart_isometry A J aIso jIso) first finish
  rw [transportCarrier, full, transportCodePassage, Matrix.mul_assoc (U ⊗ₖ (1 : Matrix D D ℂ))]

end MarkedRectangularOperator

namespace PairedSignedStars.PlacedChargedClassCorrelation

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding leftColourEmbedding_complete controlEmbedding controlEmbedding_complete)

local notation "read" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "current[" z "]" => (fun _ : Fin 1 => z)
abbrev rightCharge {q : ℕ} {P : Presentation q q} (R : ResiduePalette P) : R.PortCurrent := (0,-1)
abbrev leftCharge {q : ℕ} {P : Presentation q q} (R : ResiduePalette P) : R.PortCurrent := (1,0)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "L" => physicalPinChart (leftColourEmbedding q q)

def PlacedClassSourceTransport.source (R : ResiduePalette P) :
    MarkedRectangularOperator R rightSite leftSite current[rightCharge R] current[leftCharge R] where
  gadget := (markedSourceTurn R).gadget
  entry i := by
    have valid := (markedSourceTurn R).entry i
    simpa only [ResiduePalette.CurrentNeutral, ite_true, Prod.snd_add, Prod.snd_neg,
      Prod.snd_one] using valid
  exit i := by
    have valid := (markedSourceTurn R).exit i
    change ((markedSourceTurn R).gadget.portCurrent (Fin.natAdd 1 i)).1 - 1 = 0
    exact valid
open PlacedClassSourceTransport

private theorem source_table : (source R).table.map read = read 1 • (L * H * Kᴴ) := by
  refine (source R).table_map_numberedSupport (controlEmbedding q q) (leftColourEmbedding q q)
    controlEmbedding_complete leftColourEmbedding_complete read H 1 ?_
  ext a b
  change read ((markedSourceTurn R).table (fun _ => .inl a) (fun _ => .inr b)) = read 1 * read (P.block a b)
  rw [markedSourceTurn_table, map_one, one_mul]

theorem PlacedClassSourceTransport.rightWord : (fun _ : Fin 2 => true) = Fin.append rightSite rightSite := by
  funext i
  fin_cases i <;> rfl

theorem right_incoming :
    (![ (0,0),(0,-1)] : Fin 2 → R.PortCurrent) = Fin.append current[0] current[rightCharge R] := by
  funext i
  fin_cases i <;> rfl

theorem right_outgoing :
    (![ (0,-1),(0,0)] : Fin 2 → R.PortCurrent) = Fin.append current[rightCharge R] current[0] := by
  funext i
  fin_cases i <;> rfl

/-- Read the original charged class passage in code--carrier
order at the entrance and carrier--code order at the exit. -/
def orderedPassage (G : PlacedChargedClassCorrelation R read S) :
    MarkedRectangularOperator R (Fin.append rightSite rightSite) (Fin.append rightSite rightSite)
      (Fin.append current[0] current[rightCharge R]) (Fin.append current[rightCharge R] current[0]) :=
  G.rectangular.castWordsAndCurrents rightWord rightWord right_incoming right_outgoing

/-- Both words are read on the numbered physical chart. -/
theorem orderedPassage_table (G : PlacedChargedClassCorrelation R read S)
    (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C)
    (hadamard : Matrix.IsHadamard H) :
    G.orderedPassage.table.map read = read ((G.scalar * (S.card : P.field.K)⁻¹)⁻¹) •
      (orderedProductChart K (K * C.classInclusion) * C.chargedPassage *
        (orderedProductChart (K * C.classInclusion) K)ᴴ) := by
  rw [orderedPassage,table_castWordsAndCurrents]
  exact PlacedNeutralClassRectangle.charged_table_map_supported (C := C) G F hadamard

/-- The code site stays on the right, and the original charged carrier
moves to the left through an edge and its adjoint. -/
def onOppositeShore (G : PlacedChargedClassCorrelation R read S)
    (A : PlacedClassMean R read S) (M : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R (Fin.append rightSite leftSite) (Fin.append leftSite rightSite)
      (Fin.append current[0] current[leftCharge R]) (Fin.append current[leftCharge R] current[0]) :=
  A.rectangular.transportCarrier ((source R).adjoint M) (source R) G.orderedPassage

/-- The scale relating a placed passage to its transport on the opposite shore, given by the
    charged correlation and the class mean. -/
abbrev oppositeShoreScale (G : PlacedChargedClassCorrelation R read S) (A : PlacedClassMean R read S) : P.field.K :=
  (q : P.field.K) * (A.scalar⁻¹ * ((G.scalar * (S.card : P.field.K)⁻¹)⁻¹ * A.scalar⁻¹))

/-- The opposite shore scale is nonzero for a nonempty mask. -/
theorem oppositeShoreScale_ne_zero (G : PlacedChargedClassCorrelation R read S)
    (A : PlacedClassMean R read S) (mask : S.Nonempty) :
    G.oppositeShoreScale A ≠ 0 := by
  obtain ⟨anchor, active⟩ := mask
  have positive : 0 < q := Fin.pos anchor
  have live (n : ℕ) (pos : 0 < n) : (n : P.field.K) ≠ 0 := (map_ne_zero read).mp (by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr pos.ne')
  exact mul_ne_zero (live q positive) (mul_ne_zero (inv_ne_zero A.scalarLive) (mul_ne_zero
    (inv_ne_zero (mul_ne_zero G.scalarLive (inv_ne_zero (live S.card
      (Finset.card_pos.mpr ⟨anchor,active⟩))))) (inv_ne_zero A.scalarLive)))

/-- The full opposite-shore table reads the charged passage under the
normalized source. Its scale is already an element of the paid field. -/
theorem onOppositeShore_table (G : PlacedChargedClassCorrelation R read S)
    (A : PlacedClassMean R read S)
    (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C) (hadamard : Matrix.IsHadamard H)
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, read (P.block x y ^ (M.period - 1)) = star (read (P.block x y)))
    (left : ∀ m x, read (P.leftFields.get (M.leftLabel m) x) = star (read (P.leftFields.get m x)))
    (right : ∀ m y, read (P.rightFields.get (M.rightLabel m) y) = star (read (P.rightFields.get m y))) :
    (G.onOppositeShore A M).table.map read = read (G.oppositeShoreScale A) •
      (orderedProductChart L (K * C.classInclusion) *
        transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H) C.chargedPassage *
          (orderedProductChart (K * C.classInclusion) L)ᴴ) := by
  let J := K * C.classInclusion
  let s := (G.scalar * (S.card : P.field.K)⁻¹)⁻¹
  have kIso := physicalPinChart_isometry (controlEmbedding q q)
  have jIso : Jᴴ * J = 1 := by
    rw [show J = K * C.classInclusion from rfl, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ, kIso, Matrix.one_mul, C.classInclusion_isometry]
  have meanRead : A.rectangular.table.map read = read (A.scalar⁻¹) • (J * Jᴴ) := by
    rw [PlacedClassMean.rectangular_table C A, show J = K * C.classInclusion from rfl,
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have backRead : ((source R).adjoint M).table.map read = read 1 • (K * Hᴴ * Lᴴ) := by
    rw [table_map_adjoint _ M read edge left right, source_table, map_one, one_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, one_smul]
  have passageRead : G.orderedPassage.table.map read = read s •
      (orderedProductChart K J * C.chargedPassage * (orderedProductChart J K)ᴴ) := by
    exact G.orderedPassage_table C F hadamard
  have whole := table_map_transportCarrier A.rectangular ((source R).adjoint M) (source R)
    G.orderedPassage read J K L jIso kIso H C.chargedPassage (A.scalar⁻¹) 1 1 s
    meanRead backRead source_table passageRead
  have qLive : (q : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Fin.pos C.anchor.val).ne'
  have card : (Fintype.card (Fin q) : ℂ)⁻¹ = (q : ℂ)⁻¹ := by simp only [Fintype.card_fin]
  have normalization : read (G.oppositeShoreScale A) * (q : ℂ)⁻¹ = read (A.scalar⁻¹ * (s * A.scalar⁻¹)) := by
    change read ((q : P.field.K) * (A.scalar⁻¹ * (s * A.scalar⁻¹))) * (q : ℂ)⁻¹ = _
    rw [map_mul, map_natCast, mul_right_comm, mul_inv_cancel₀ qLive, one_mul]
  rw [onOppositeShore, whole, one_mul, mul_one, MaskedDoubleHadamardForm.normalizedSource,
    transportCodePassage_smul_carrier, hadamardClassScale_adjoint, hadamardClassScale_mul_self,
    card, Matrix.mul_smul, Matrix.smul_mul, smul_smul, normalization]

end PairedSignedStars.PlacedChargedClassCorrelation
end SymPlGH.TwoSorted
