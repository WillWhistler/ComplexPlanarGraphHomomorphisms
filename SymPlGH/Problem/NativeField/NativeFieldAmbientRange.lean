module

public import SymPlGH.Problem.Native.NativeSaturatedKrausRange
public import SymPlGH.Problem.Native.NativeChannelConjugation

/-!
# The field isometry in the original native ambient range

Conjugate the anchored channel on its same physical cut, then
saturate it by the common expectation. The Choi range contains
the conjugated field reader with its original class chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH SymPlGH.Envelope
open scoped Matrix Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent}
  (F : MarkedRectangularOperator R rightControl leftOutputs p (fun _ => 0))
  (M : MarkedMirrorPlacement R)
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
  (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
  (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))

/-- The left host colours. -/
abbrev leftFieldHostColours (q : ℕ) : Fin q ↪ (Fin q ⊕ Fin q) := ⟨Sum.inl,Sum.inl_injective⟩

/-- Every left colour is a field host colour. -/
theorem leftFieldHostColours_complete (q : ℕ) (a : Fin q ⊕ Fin q)
    (left : shoreSide a = false) : a ∈ Set.range (leftFieldHostColours q) := by
  rcases a with i | j
  · exact ⟨i,rfl⟩
  · simp [shoreSide] at left

local notation "hostWord" => MarkedRectangularOperator.neutralChannelWord false

variable
  (C : NativeUniformCodeModel R false (leftFieldHostColours q) embed)
  (A B : Matrix (Fin q) (Fin q) P.field.K) (f : Fin q → P.field.K) (scale : P.field.K)

local notation "V" => fieldCurrentHost conj A B f

end SymPlGH.TwoSorted.FieldReaderCycle
