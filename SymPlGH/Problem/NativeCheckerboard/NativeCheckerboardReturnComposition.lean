module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardReturnPlacement
public import SymPlGH.Problem.Marked.MarkedParallelSupportedCut
public import SymPlGH.Problem.Marked.MarkedSuccessiveProbeRead

/-!
# Assemble the native checkerboard return

The actual source crossing, the placed map beside one
identity, and the opposite passage meet on their complete
typed cuts. On the opposite passage only its action on
the occupied packet chart enters the read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C X Y : Type} [Fintype C] [DecidableEq C] [Nonempty C]
  [Fintype X] [DecidableEq X] [Fintype Y]

local notation "Colour" => Fin l ⊕ Fin r
local notation "site[" t "]" => (fun _ : Fin 1 => t)

omit [Fintype C] [DecidableEq C] [Nonempty C] in
/-- A complete numbering of a shore covers the assignments of its one-site cut. -/
theorem singleHostNumbering_complete (colour : C ↪ Colour) {side : Bool}
    (complete : ∀ a, shoreSide a = side → a ∈ Set.range colour)
    (pins : Fin 1 → Colour) (typed : ∀ j, shoreSide (pins j) = site[side] j) :
    pins ∈ Set.range (singleHostNumbering colour) := by
  obtain ⟨a, h⟩ := complete (pins 0) (typed 0)
  refine ⟨a, funext fun j => ?_⟩
  fin_cases j
  exact h

variable {a b : ℕ}

/-- The consecutive two intervals of a rectangular seam. -/
def returnAppendPins {A B : Type}
    (p : A ↪ (Fin a → Colour)) (q : B ↪ (Fin b → Colour)) : (A × B) ↪ (Fin (a + b) → Colour) where
  toFun x := Fin.append (p x.1) (q x.2)
  inj' := by
    intro x y h
    apply Prod.ext
    · apply p.injective
      funext i
      simpa only [Fin.append_left] using congrFun h (Fin.castAdd b i)
    · apply q.injective
      funext i
      simpa only [Fin.append_right] using congrFun h (Fin.natAdd a i)

/-- Complete numberings on two consecutive intervals give a complete numbering of their ordered seam. -/
theorem returnAppendPins_complete {A B : Type}
    {s : Fin a → Bool} {t : Fin b → Bool}
    (p : A ↪ (Fin a → Colour)) (q : B ↪ (Fin b → Colour))
    (left : ∀ w, (∀ j, shoreSide (w j) = s j) → w ∈ Set.range p)
    (right : ∀ w, (∀ j, shoreSide (w j) = t j) → w ∈ Set.range q)
    (pins : Fin (a + b) → Colour)
    (typed : ∀ j, shoreSide (pins j) = Fin.append s t j) :
    pins ∈ Set.range (returnAppendPins p q) := by
  obtain ⟨x, hx⟩ := left (fun j => pins (Fin.castAdd b j))
    (fun j => by simpa only [Fin.append_left] using typed (Fin.castAdd b j))
  obtain ⟨y, hy⟩ := right (fun j => pins (Fin.natAdd a j))
    (fun j => by simpa only [Fin.append_right] using typed (Fin.natAdd a j))
  refine ⟨(x,y), funext (Fin.addCases (fun j => ?_) (fun j => ?_))⟩
  · change Fin.append (p x) (q y) (Fin.castAdd b j) = pins (Fin.castAdd b j)
    rw [Fin.append_left]
    exact congrFun hx j
  · change Fin.append (p x) (q y) (Fin.natAdd a j) = pins (Fin.natAdd a j)
    rw [Fin.append_right]
    exact congrFun hy j

variable {control side : Bool} {word : Fin n → Bool} {current : Fin n → R.PortCurrent}
variable (colour controlColour : C ↪ (Fin l ⊕ Fin r)) (packet : Y ↪ (Fin n → Fin l ⊕ Fin r))
variable (leftComplete : ∀ a, shoreSide a = side → a ∈ Set.range colour)
variable (controlComplete : ∀ a, shoreSide a = control → a ∈ Set.range controlColour)
variable (packetComplete : ∀ a, (∀ j, shoreSide (a j) = word j) → a ∈ Set.range packet)

variable (crossing : MarkedRectangularOperator R ![control,side]
  (Fin.append site[side] site[control]) ![0,0]
  (Fin.append (0 : Fin 1 → R.PortCurrent) 0))
variable (identity : MarkedRectangularOperator R site[side] site[side] 0 0)
variable (placedMap : MarkedRectangularOperator R site[control] word 0 current)
variable (opposite : MarkedRectangularOperator R (Fin.append site[side] word)
  (Fin.snoc word side) (Fin.append (0 : Fin 1 → R.PortCurrent) current) (Fin.snoc current 0))

variable (embed : P.field.K →+* ℂ) (mirror : MarkedMirrorPlacement R)
variable (edge : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
variable (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
variable (right : ∀ m y, embed (P.rightFields.get (mirror.rightLabel m) y) = star (embed (P.rightFields.get m y)))

local notation "inputPins" => (fun p : C × C => ![controlColour (Prod.fst p), colour (Prod.snd p)])
local notation "crossedPins" => returnAppendPins (singleHostNumbering colour) (singleHostNumbering controlColour)
local notation "passagePins" => returnAppendPins (singleHostNumbering colour) packet
local notation "outputPins" => (fun p : Y × C => Fin.snoc (packet (Prod.fst p)) (colour (Prod.snd p)))
local notation "Id" => (1 : Matrix C C ℂ)

end SymPlGH.TwoSorted
