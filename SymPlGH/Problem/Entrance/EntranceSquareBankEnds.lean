module

public import SymPlGH.Problem.Initial.InitialSquareVacuumNumbers
public import SymPlGH.Problem.Mixed.MixedEntranceRailNumbers

/-!
# Keep every old seam and add the four original square bank leads

The two endpoints of a new lead are the actual source's output
and the chosen original square's marked input. The old port
directory is extended without changing any directed old endpoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

variable {V E S C W : Type} {port : C → Type} (owner : S → C)

/-- The typed numbered prefix inserts the new bank sources
before the original comparison groups. -/
def entranceSitesWithSquareBanks :
    (EntrancePaidSite V E ⊕ (S × Bool)) ≃ EntrancePaidSite (V ⊕ (S × Bool)) E where
  toFun
    | .inl (.inl v) => .inl (.inl v)
    | .inl (.inr e) => .inr e
    | .inr b => .inl (.inr b)
  invFun
    | .inl (.inl v) => .inl (.inl v)
    | .inr e => .inl (.inr e)
    | .inl (.inr b) => .inr b
  left_inv := by rintro ((v | e) | b) <;> rfl
  right_inv := by rintro ((v | b) | e) <;> rfl

/-- An original site extends its own marks only by the bank
leads assigned to it. A new source has exactly its two output marks. -/
def EntranceSquareBankPort (port : C → Type) : C ⊕ (S × Bool) → Type
  | .inl c => port c ⊕ ({s : S // owner s = c} × Bool × Fin 2)
  | .inr _ => Fin 2

local notation "Port" => EntranceSquareBankPort owner port
local notation "NewWire" => (S × Bool × Fin 2)

def originalAndSquareBankEnds :
    ((c : C ⊕ (S × Bool)) × Port c) ≃ ((c : C) × port c) ⊕ (NewWire × Bool) where
  toFun
    | ⟨.inl c,.inl p⟩ => .inl ⟨c,p⟩
    | ⟨.inl _,.inr (s,b,i)⟩ => .inr ((s.val,b,i),true)
    | ⟨.inr (s,b),i⟩ => .inr ((s,b,i),false)
  invFun
    | .inl ⟨c,p⟩ => ⟨.inl c,.inl p⟩
    | .inr ((s,b,i),true) => ⟨.inl (owner s),.inr (⟨s,rfl⟩,b,i)⟩
    | .inr ((s,b,i),false) => ⟨.inr (s,b),i⟩
  left_inv := by
    rintro ⟨(c | ⟨s,b⟩),p⟩
    · rcases p with p | ⟨⟨s,read⟩,b,i⟩
      · rfl
      · subst c
        rfl
    · rfl
  right_inv := by
    rintro (⟨c,p⟩ | ⟨⟨s,b,i⟩,endSide⟩)
    · rfl
    · cases endSide <;> rfl

/-- Keep the old direction for every old connector. Each new
connector runs from the actual bank source to its original owner. -/
def entranceSquareBankEnds (old : ((c : C) × port c) ≃ W × Bool) :
    ((c : C ⊕ (S × Bool)) × Port c) ≃ (W ⊕ NewWire) × Bool :=
  (originalAndSquareBankEnds (port := port) owner).trans
    ((old.sumCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib W NewWire Bool).symm)

variable (old : ((c : C) × port c) ≃ W × Bool)

end SymPlGH.TwoSorted.NativeSourceOneRoster
