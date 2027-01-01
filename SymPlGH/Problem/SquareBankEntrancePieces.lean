module

public import SymPlGH.Problem.SquareBankEntranceGraph
public import SymPlGH.Problem.NativeSeam.NativeSeamSocketTypes

/-!
# Retarget the literal kept pieces and insert the completed squares
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH.TwoSorted.NativeOrderedRailPiece

variable {Exterior Square Trace E W : Type}
local notation "Orig" => EntrancePaidSite (Exterior ⊕ (Square ⊕ Trace)) E
local notation "Site" => (Orig ⊕ (Square × Bool))

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {port : EntrancePaidSite (Exterior ⊕ (Square ⊕ Trace)) E → Type}
  (ends : ((c : EntrancePaidSite (Exterior ⊕ (Square ⊕ Trace)) E) × port c) ≃ W × Bool)
  (side : W → Bool)

local notation "Extended[" c "]" => NativeOrderedRailPiece R
  (SquareBankEntrancePort port c) (squareBankEntranceShore side ∘ squareBankEntranceSeam ends c)

variable (original : ∀ c, NativeOrderedRailPiece R (port c) (fun p => side (ends ⟨c,p⟩).1))
  (owner : ∀ s : Square, NativeOrderedRailPiece R
    (SquareBankEntrancePort port (.inl (squareBankEntranceOwner s)))
    (squareBankEntranceShore side ∘ squareBankEntranceSeam ends (.inl (squareBankEntranceOwner s))))
  (source : ∀ p : Square × Bool, NativeOrderedRailPiece R
    (SquareBankEntrancePort port (.inr p)) (squareBankEntranceShore side ∘ squareBankEntranceSeam ends (.inr p)))

def retainedSquareEntrancePiece (c : Orig) (rename : port c ≃ SquareBankEntrancePort port (.inl c))
    (same : ∀ p, rename p = squareBankRetainedPort c p) : Extended[.inl c] :=
  (original c).renameSocketType rename (fun p =>
    congrArg (squareBankEntranceShore side)
      ((congrArg (squareBankEntranceSeam ends (.inl c)) (same p)).trans
        (squareBankEntranceSeam_old ends c p)))

/-- Keep each unchanged local graph and install the exact chosen
completed square and its two actual new bank sources. -/
def squareBankEntrancePieces : ∀ c : Site, Extended[c]
  | .inl (.inl (.inl v)) => retainedSquareEntrancePiece ends side original
      (.inl (.inl v)) (Equiv.refl _) (fun _ => rfl)
  | .inl (.inl (.inr (.inl s))) => owner s
  | .inl (.inl (.inr (.inr f))) => retainedSquareEntrancePiece ends side original
      (.inl (.inr (.inr f))) (Equiv.refl _) (fun _ => rfl)
  | .inl (.inr c) => retainedSquareEntrancePiece ends side original
      (.inr c) (Equiv.refl _) (fun _ => rfl)
  | .inr p => source p

end SymPlGH.TwoSorted.NativeSourceOneRoster
