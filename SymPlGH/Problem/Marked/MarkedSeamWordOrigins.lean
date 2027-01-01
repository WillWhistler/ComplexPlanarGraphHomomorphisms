module

public import SymPlGH.Problem.Marked.MarkedBoundarySeamGraph

/-!
# Original vertex words of an interval join

The two partial inverse maps identify exactly which original
vertices contribute at an assembled address. A shared vertex
keeps both words, concatenated in the same order as the edge roster.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

variable {a b c : ℕ} {V W : Type}

abbrev MarkedSeamWordOrigins.Site := Fin (a+c) ⊕ (Fin b ⊕ (V ⊕ W))
open MarkedSeamWordOrigins
abbrev MarkedSeamWordOrigins.LeftSite := Fin a ⊕ (Fin b ⊕ V)
abbrev MarkedSeamWordOrigins.RightSite := Fin c ⊕ (Fin b ⊕ W)

/-- Which vertex of the left diagram, when any, survives here. -/
def seamLeftOrigin : Site (a := a) (b := b) (c := c) (V := V) (W := W) →
    Option (LeftSite (a := a) (b := b) (V := V))
  | .inl i => Fin.addCases (fun j => some (.inl j)) (fun _ => none) i
  | .inr (.inl j) => some (.inr (.inl j))
  | .inr (.inr (.inl v)) => some (.inr (.inr v))
  | .inr (.inr (.inr _)) => none

/-- Which vertex of the right diagram, when any, survives here. -/
def seamRightOrigin : Site (a := a) (b := b) (c := c) (V := V) (W := W) →
    Option (RightSite (c := c) (b := b) (W := W))
  | .inl i => Fin.addCases (fun _ => none) (fun j => some (.inl j.rev)) i
  | .inr (.inl j) => some (.inr (.inl j))
  | .inr (.inr (.inl _)) => none
  | .inr (.inr (.inr w)) => some (.inr (.inr w))

/-- A seam site has left origin `x` exactly when it is the joined left site of `x`. -/
theorem seamLeftOrigin_eq_some (p : Site (a := a) (b := b) (c := c) (V := V) (W := W))
    (x : LeftSite (a := a) (b := b) (V := V)) :
    seamLeftOrigin p = some x ↔ seamLeft x = p := by
  constructor
  · intro hit
    rcases p with i | (j | (v | w))
    · induction i using Fin.addCases with
      | left i =>
        simp only [seamLeftOrigin,Fin.addCases_left,Option.some_inj] at hit
        rw [← hit]
        rfl
      | right i => simp [seamLeftOrigin] at hit
    · simp only [seamLeftOrigin,Option.some_inj] at hit
      rw [← hit]
      rfl
    · simp only [seamLeftOrigin,Option.some_inj] at hit
      rw [← hit]
      rfl
    · simp [seamLeftOrigin] at hit
  · rintro rfl
    rcases x with i | (j | v) <;> simp [seamLeftOrigin,seamLeft]

/-- A seam site has right origin `x` exactly when it is the joined right site of `x`. -/
theorem seamRightOrigin_eq_some (p : Site (a := a) (b := b) (c := c) (V := V) (W := W))
    (x : RightSite (c := c) (b := b) (W := W)) :
    seamRightOrigin p = some x ↔ seamRight x = p := by
  constructor
  · intro hit
    rcases p with i | (j | (v | w))
    · induction i using Fin.addCases with
      | left i => simp [seamRightOrigin] at hit
      | right i =>
        simp only [seamRightOrigin,Fin.addCases_right,Option.some_inj] at hit
        rw [← hit]
        simp [seamRight]
    · simp only [seamRightOrigin,Option.some_inj] at hit
      rw [← hit]
      rfl
    · simp [seamRightOrigin] at hit
    · simp only [seamRightOrigin,Option.some_inj] at hit
      rw [← hit]
      rfl
  · rintro rfl
    rcases x with i | (j | w) <;> simp [seamRightOrigin,seamRight]

namespace TwoSorted.ResidueBoundaryGadget

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
    (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)

/-- The left rows of a seam vertex come from its origins. -/
theorem markedSeamLeftRows_origins (p : G.MarkedSeamVertex H) :
    G.markedSeamLeftRows H p =
      (seamLeftOrigin p).elim [] G.seamPieceLeftRows ++ (seamRightOrigin p).elim [] H.seamPieceLeftRows := by
  rcases p with i | (j | (p | q))
  · induction i using Fin.addCases with
    | left i => simpa [seamLeftOrigin,seamRightOrigin] using congrArg Prod.fst (G.markedSeamRows_kept_left H i)
    | right i => simpa [seamLeftOrigin,seamRightOrigin] using congrArg Prod.fst (G.markedSeamRows_kept_right H i)
  · rfl
  · change G.seamPieceLeftRows (.inr (.inr p)) = G.seamPieceLeftRows (.inr (.inr p)) ++ []
    rw [List.append_nil]
  · rfl

/-- The right rows of a seam vertex come from its origins. -/
theorem markedSeamRightRows_origins (p : G.MarkedSeamVertex H) :
    G.markedSeamRightRows H p =
      (seamLeftOrigin p).elim [] G.seamPieceRightRows ++ (seamRightOrigin p).elim [] H.seamPieceRightRows := by
  rcases p with i | (j | (p | q))
  · induction i using Fin.addCases with
    | left i => simpa [seamLeftOrigin,seamRightOrigin] using congrArg Prod.snd (G.markedSeamRows_kept_left H i)
    | right i => simpa [seamLeftOrigin,seamRightOrigin] using congrArg Prod.snd (G.markedSeamRows_kept_right H i)
  · rfl
  · change G.seamPieceRightRows (.inr (.inr p)) = G.seamPieceRightRows (.inr (.inr p)) ++ []
    rw [List.append_nil]
  · rfl

end TwoSorted.ResidueBoundaryGadget
end SymPlGH
