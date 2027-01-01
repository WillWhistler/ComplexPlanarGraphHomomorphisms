module

public import SymPlGH.Problem.Entrance.EntranceSquareBankEnds
public import SymPlGH.Problem.NativeSeam.NativeSeamRosterNames

/-!
# The enlarged entrance seam graph with original square banks

An old square retains exactly its original ports and gains four
marked bank inputs. Every other retained piece keeps its original
port type. Each new source has its two actual marked outputs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH.TwoSorted.NativeOrderedRailPiece

variable {Exterior Square Trace E W : Type}

local notation "OriginalSite" => EntrancePaidSite (Exterior ⊕ (Square ⊕ Trace)) E
local notation "Site" => (OriginalSite ⊕ (Square × Bool))
local notation "BankRail" => (Square × Bool × Fin 2)

/-- The original site of a square bank. -/
def squareBankEntranceOwner (s : Square) : OriginalSite :=
  .inl (.inr (.inl s))

/-- The only enlarged local port type is at an original square. -/
def SquareBankEntrancePort (old : OriginalSite → Type) : Site → Type
  | .inl (.inl (.inl v)) => old (.inl (.inl v))
  | .inl (.inl (.inr (.inl s))) => old (squareBankEntranceOwner s) ⊕ (Bool × Fin 2)
  | .inl (.inl (.inr (.inr f))) => old (.inl (.inr (.inr f)))
  | .inl (.inr e) => old (.inr e)
  | .inr _ => Fin 2

variable {old : EntrancePaidSite (Exterior ⊕ (Square ⊕ Trace)) E → Type}

def unchangedPort (c : OriginalSite) (apart : ∀ s : Square, squareBankEntranceOwner s ≠ c) :
    old c ≃ EntranceSquareBankPort squareBankEntranceOwner old (.inl c) := by
  change old c ≃ old c ⊕ ({s : Square // squareBankEntranceOwner s = c} × Bool × Fin 2)
  exact {
    toFun := Sum.inl
    invFun := Sum.elim id (fun s => (apart s.1.val s.1.prop).elim)
    left_inv := fun _ => rfl
    right_inv := by
      rintro (p | ⟨s,b,i⟩)
      · rfl
      · exact (apart s.val s.prop).elim }


def squareInputs (s : Square) :
    (Bool × Fin 2) ≃ ({t : Square // squareBankEntranceOwner t =
      (squareBankEntranceOwner (Exterior := Exterior) (Trace := Trace) (E := E) s)} × Bool × Fin 2) where
  toFun p := (⟨s,rfl⟩,p)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨⟨t,read⟩,b,i⟩ := p
    have same : t = s := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj read))
    subst t
    rfl

def squarePorts :
    ∀ c : Site, SquareBankEntrancePort old c ≃ EntranceSquareBankPort squareBankEntranceOwner old c
  | .inl (.inl (.inl v)) => unchangedPort (.inl (.inl v))
      (fun _ h => Sum.inr_ne_inl (Sum.inl.inj h))
  | .inl (.inl (.inr (.inl s))) => (Equiv.refl _).sumCongr (squareInputs s)
  | .inl (.inl (.inr (.inr f))) => unchangedPort (.inl (.inr (.inr f)))
      (fun _ h => Sum.inl_ne_inr (Sum.inr.inj (Sum.inl.inj h)))
  | .inl (.inr e) => unchangedPort (.inr e) (fun _ h => Sum.inl_ne_inr h)
  | .inr _ => Equiv.refl _

/-- Include an old physical socket in its precise enlarged site. -/
def squareBankRetainedPort (c : OriginalSite) (p : old c) : SquareBankEntrancePort old (.inl c) :=
  (squarePorts (.inl c)).symm (.inl p)

/-- A port of the owner of a square is retained as an old port. -/
theorem squareBankRetainedPort_atSquare (s : Square) (p : old (squareBankEntranceOwner s)) :
    squareBankRetainedPort (squareBankEntranceOwner s) p =
      (.inl p : SquareBankEntrancePort old (.inl (squareBankEntranceOwner s))) := rfl

variable (ends : ((c : EntrancePaidSite (Exterior ⊕ (Square ⊕ Trace)) E) × old c) ≃ W × Bool)

/-- Preserve the original directed seam map and attach the four
new rails to their actual source output and owner input. -/
def squareBankEntranceEnds : ((c : Site) × SquareBankEntrancePort old c) ≃ (W ⊕ BankRail) × Bool :=
  (Equiv.sigmaCongrRight squarePorts).trans (entranceSquareBankEnds squareBankEntranceOwner ends)

/-- An end of an old wire belongs to the retained port of its original socket. -/
theorem squareBankEntranceEnds_old (wire : W) (side : Bool) :
    (squareBankEntranceEnds ends).symm (.inl wire,side) =
      ⟨.inl (ends.symm (wire,side)).1,squareBankRetainedPort _ (ends.symm (wire,side)).2⟩ := rfl

/-- Each new rail has exactly the shore of its paid bank source. -/
def squareBankEntranceShore (side : W → Bool) : W ⊕ BankRail → Bool :=
  Sum.elim side (fun (_,b,_) => b)

/-- The seam end of a port of the entrance graph. -/
def squareBankEntranceSeam (c : Site) (p : SquareBankEntrancePort old c) : W ⊕ BankRail :=
  (squareBankEntranceEnds ends ⟨c,p⟩).1

/-- The entrance seam keeps the seams of retained old ports. -/
theorem squareBankEntranceSeam_old (c : OriginalSite) (p : old c) :
    squareBankEntranceSeam ends (.inl c) (squareBankRetainedPort c p) = .inl (ends ⟨c,p⟩).1 := by
  have read := squareBankEntranceEnds_old ends (ends ⟨c,p⟩).1 (ends ⟨c,p⟩).2
  have atPort : (squareBankEntranceEnds ends).symm (.inl (ends ⟨c,p⟩).1,(ends ⟨c,p⟩).2) =
      ⟨.inl c,squareBankRetainedPort c p⟩ :=
    read.trans (congrArg (fun q : (v : OriginalSite) × old v =>
      (⟨.inl q.1,squareBankRetainedPort q.1 q.2⟩ : (v : Site) × SquareBankEntrancePort old v))
      (ends.symm_apply_apply ⟨c,p⟩))
  exact congrArg Prod.fst (((squareBankEntranceEnds ends).apply_symm_apply _).symm.trans
    (congrArg (squareBankEntranceEnds ends) atPort)).symm

/-- The entrance seam of the port `(b, i)` of the owner of square `s` is the bank slot `(s, b, i)`. -/
theorem squareBankEntranceSeam_owner (s : Square) (b : Bool) (i : Fin 2) :
    squareBankEntranceSeam ends (.inl (squareBankEntranceOwner s)) (.inr (b,i)) = .inr (s,b,i) := rfl

/-- The seam of a square bank socket at position `i` is the wire `(s, b, i)`. -/
theorem squareBankEntranceSeam_source (s : Square) (b : Bool) (i : Fin 2) :
    squareBankEntranceSeam ends (.inr (s,b)) i = .inr (s,b,i) := rfl

section Graph

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (side : W → Bool) (pieces : ∀ c : EntrancePaidSite (Exterior ⊕ (Square ⊕ Trace)) E ⊕ (Square × Bool),
    NativeOrderedRailPiece R (SquareBankEntrancePort old c) (squareBankEntranceShore side ∘ squareBankEntranceSeam ends c))

/-- Use literal local graphs at the old pieces, the completed
squares and their separate paid bank sources. -/
def squareBankEntranceGraph : NativeSeamGraph P (SquareBankEntrancePort old) (W ⊕ BankRail) :=
  NativeSeamGraph.ofOrderedPieces (squareBankEntranceSeam ends) (squareBankEntranceShore side) pieces

end Graph

end SymPlGH.TwoSorted.NativeSourceOneRoster
