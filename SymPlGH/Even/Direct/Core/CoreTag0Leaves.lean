module

public import SymPlGH.Even.Direct.Core.CoreTag0Move
public import SymPlGH.Even.Direct.Leaf.LeafWriters
public import SymPlGH.Even.Direct.Leaf.LeafTag1Replay

/-!
# The history of the leaves through the move of tag 0

Lemmas 14.8 and 14.23. The move of tag 0 at a state and a
row is case B, case C or case A at the drawing data of written data of the state, and each keeps the history of the
leaves (`CoreProg.tag0Core_leafHistory`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

section Core

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {G : Type} [CommGroup G] {k : ℕ}

/-- **The move of tag 0 keeps the history of the leaves** (for Lemma 14.13): at a written shape whose
corner-labelled nodes on the live legs are the corners, at a row whose map is the live map and whose dart is of degree
two. -/
theorem tag0Core_leafHistory (entrance : MacroState) (M : LiveMap) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) {fb sb : ℕ → Bool} (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s.1 hostIn legs [] physical old) (hcn : CornerNodes T M s.1.1 hostIn)
    (col : M.Coloured) (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (noPass : ∀ v ∈ physical, v.1 ≠ .inl T.hostPass) (z : M.DegreeTwoAt (stepDart step))
    (h : s.1.LeafHistory T.oldLetters) :
    (tag0Core T s step).1.LeafHistory T.oldLetters := by
  obtain ⟨root,stem,fringe,W,-⟩ := shape.writtenFaces T col sh noPass
  rw [tag0Core_eq_ite s hM W hcn z]
  by_cases one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack (stepDart step)))))).length = 1
  · rw [ite_eq_left one, tag0BCore_eq s hM W hcn z]
    exact tag0StateB_leafHistory T M hostIn root stem (stepDart step) s.1 shape.wellFormed h
  · rw [ite_eq_right one]
    by_cases one' : (legs (M.vertex (M.face (M.degreeTwoBlack (stepDart step))))).length = 1
    · rw [ite_eq_left one', tag0CCore_eq s hM W hcn z]
      exact tag0StateC_leafHistory T M hostIn legs physical old root stem fringe (stepDart step) z s.1 W h
    · rw [ite_eq_right one', tag0ACore_eq s hM W hcn z]
      exact T.tag0StateA_leafHistory M s.1 hostIn legs physical old root stem fringe W (stepDart step) z one one'
        (startsBelow_of_named shape.strands) h

end Core

end SymPlGH.Record.Direct.CoreProg
