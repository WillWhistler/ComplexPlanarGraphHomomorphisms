module

public import SymPlGH.Paper.Section14OpenUnmarkedLeafSpotHub

/-!
# Subdividing an edge of an unmarked state by two vertices of degree two (proof of Lemma 14.11)

The edge of a white dart `a` (from `a` to `b = right a`) is replaced by a path through two new vertices of degree
two: `V₁` with the darts `p₁ = inr 0`, `q₁ = inr 1` next to `a`, and `V₂` with `p₂ = inr 2`, `q₂ = inr 3` next to
`b`. The pairing is `a ↔ p₁`, `q₁ ↔ p₂`, `q₂ ↔ b`, the rotation exchanges the two darts of each new vertex. The face
of `a` reads `a, q₁, q₂` where it read `a`, the face of `b` reads `b, p₂, p₁` where it read `b`. Each new vertex is
rooted at its black corner (`q₁`, `q₂`), with the empty COPY vertex as its tree, and gets a fresh corner name; the
fringes of the edge of `b` move to the edge of `p₁`, so that the readings of the white faces are unchanged.

`OState.subdivide`: the state with the edge of `a` subdivided.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source

variable {D : Type} [Fintype D] [DecidableEq D]

namespace Subdivide

variable (S : PermutationSystem D) (a : D)

/-- The exchange of the two darts of each new vertex. -/
def newLeftFun : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

/-- The exchange of the two darts of each new vertex, as a permutation. -/
def newLeft : Equiv.Perm (Fin 4) := ⟨newLeftFun, newLeftFun, by decide, by decide⟩

/-- The rotation after the subdivision: the old rotation, and the exchange of the two darts of each new vertex. -/
def left : Equiv.Perm (D ⊕ Fin 4) :=
  Equiv.sumCongr S.left newLeft

/-- The pairing after the subdivision, as a function. -/
def rightFun : D ⊕ Fin 4 → D ⊕ Fin 4
  | .inl x => if x = a then .inr 0 else if x = S.right a then .inr 3 else .inl (S.right x)
  | .inr i => if i = 0 then .inl a else if i = 1 then .inr 2 else if i = 2 then .inr 1 else .inl (S.right a)

theorem rightFun_invol (hinv : Function.Involutive S.right) (ha : S.right a ≠ a) :
    Function.Involutive (rightFun S a) := by
  intro z
  rcases z with x | i
  · by_cases h₁ : x = a
    · subst h₁; simp [rightFun]
    · by_cases h₂ : x = S.right a
      · subst h₂; simp [rightFun, h₁]
      · have h₃ : S.right x ≠ a := fun e => h₂ (by rw [← e, hinv])
        have h₄ : S.right x ≠ S.right a := fun e => h₁ (by
          have := congrArg S.right e; rwa [hinv, hinv] at this)
        simp [rightFun, h₁, h₂, h₃, h₄, hinv x]
  · fin_cases i <;> simp [rightFun, ha]

/-- The pairing after the subdivision. -/
def right (hinv : Function.Involutive S.right) (ha : S.right a ≠ a) : Equiv.Perm (D ⊕ Fin 4) :=
  ⟨rightFun S a, rightFun S a, rightFun_invol S a hinv ha, rightFun_invol S a hinv ha⟩

/-- Insert the darts `ys` after the dart `x` in a list of darts. -/
def insAfter {α : Type} [DecidableEq α] (x : α) (ys : List α) (l : List α) : List α :=
  l.flatMap fun z => if z = x then z :: ys else [z]

/-! ## The map and its colouring -/

variable {S : PermutationSystem D} (C : S.CheckerboardColouring) (a : D)

/-- The pairing has no fixed dart: it changes the shore. -/
theorem right_ne_self (C : S.CheckerboardColouring) (x : D) : S.right x ≠ x := by
  intro e
  have := C.shoreAcrossEdge x
  rw [e] at this
  cases h : C.shore x <;> rw [h] at this <;> exact absurd this (by decide)

/-- The map after the subdivision. -/
def map : PermutationSystem (D ⊕ Fin 4) := ⟨left S, right S a C.pairInvolutive (right_ne_self C a)⟩

/-- The shores after the subdivision: `V₁` on the other shore than `a`, `V₂` on the shore of `a`. -/
def shore : D ⊕ Fin 4 → Bool
  | .inl x => C.shore x
  | .inr i => if i.val < 2 then !C.shore a else C.shore a

/-- The colours after the subdivision. -/
def colour : D ⊕ Fin 4 → Bool
  | .inl x => C.faceColour x
  | .inr i => if i.val % 2 = 0 then !C.faceColour a else C.faceColour a

theorem shore_b : C.shore (S.right a) = !C.shore a := C.shoreAcrossEdge a
theorem colour_b : C.faceColour (S.right a) = !C.faceColour a := C.colourAcrossEdge a

/-- **The colouring after the subdivision.** -/
def colouring : (map C a).CheckerboardColouring where
  shore := shore C a
  faceColour := colour C a
  pairInvolutive := rightFun_invol S a C.pairInvolutive (right_ne_self C a)
  shoreAtVertex := by
    intro z
    rcases z with x | i
    · exact C.shoreAtVertex x
    · fin_cases i <;> simp [map, left, shore, newLeft, newLeftFun]
  shoreAcrossEdge := by
    intro z
    rcases z with x | i
    · show shore C a (rightFun S a (.inl x)) = _
      by_cases h₁ : x = a
      · subst h₁; simp [rightFun, shore]
      · by_cases h₂ : x = S.right a
        · subst h₂; simp [rightFun, shore, h₁, shore_b]
        · simp [rightFun, shore, h₁, h₂, C.shoreAcrossEdge]
    · show shore C a (rightFun S a (.inr i)) = _
      fin_cases i <;> simp [rightFun, shore, shore_b]
  colourAtFace := by
    intro z
    rcases z with x | i
    · show colour C a (left S (rightFun S a (.inl x))) = _
      by_cases h₁ : x = a
      · subst h₁; simp [rightFun, left, colour, newLeft, newLeftFun]
      · by_cases h₂ : x = S.right a
        · subst h₂; simp [rightFun, left, colour, h₁, colour_b, newLeft, newLeftFun]
        · have := C.colourAtFace x
          simp only [Equiv.Perm.mul_apply] at this
          simp [rightFun, left, colour, h₁, h₂, this]
    · show colour C a (left S (rightFun S a (.inr i))) = _
      fin_cases i <;> simp [rightFun, left, colour, newLeft, newLeftFun, C.colour_at_next_vertex, colour_b]
  colourAcrossEdge := by
    intro z
    rcases z with x | i
    · show colour C a (rightFun S a (.inl x)) = _
      by_cases h₁ : x = a
      · subst h₁; simp [rightFun, colour]
      · by_cases h₂ : x = S.right a
        · subst h₂; simp [rightFun, colour, h₁, colour_b]
        · simp [rightFun, colour, h₁, h₂, C.colourAcrossEdge]
    · show colour C a (rightFun S a (.inr i)) = _
      fin_cases i <;> simp [rightFun, colour, colour_b]

end Subdivide

/-! ## The state -/

namespace OState

variable (st : OState D) (a : D)

/-- A corner name used by no corner of the state and no mark. -/
def freshName : ℕ := Finset.univ.sup st.cname + markOne + markTwo + 1

/-- The corner names after the subdivision: fresh names at the black corners `q₁`, `q₂` of the new vertices. -/
def subCname (c : ℕ := st.freshName) : D ⊕ Fin 4 → ℕ
  | .inl x => st.cname x
  | .inr i => if i = 1 then c else if i = 3 then c + 1 else 0

/-- The fringes after the subdivision: those of the edge of `b = right a` on the edge of `p₁`. -/
def subFringes : D ⊕ Fin 4 → List (Bool × CTree)
  | .inl x => if x = st.S.right a then [] else st.fringes x
  | .inr i => if i = 0 then st.fringes (st.S.right a) else []

/-- The darts of a piece after the subdivision. -/
def subPiece (a : D) : Piece D → Piece (D ⊕ Fin 4)
  | .face ds => .face (Subdivide.insAfter (.inl a) [.inr 1, .inr 3] (ds.map .inl))
  | .tree m t => .tree m t

/-- **The state with the edge of the white dart `a` subdivided by two vertices of degree two**, with the corner names
`c`, `c + 1` at the new black corners (by default the fresh name `freshName`). -/
def subdivide (c : ℕ := st.freshName) : OState (D ⊕ Fin 4) where
  S := Subdivide.map st.C a
  C := Subdivide.colouring st.C a
  verts := st.verts.map (fun v => ⟨.inl v.root, v.ds.map .inl, v.tree⟩) ++
    [⟨.inr 1, [.inr 0], .copy .nil⟩, ⟨.inr 3, [.inr 2], .copy .nil⟩]
  blacks := st.blacks.map fun L => Subdivide.insAfter (.inl (st.S.right a)) [.inr 2, .inr 0] (L.map .inl)
  whites := st.whites.map fun w => ⟨Subdivide.insAfter (.inl a) [.inr 1, .inr 3] (w.ds.map .inl), w.R⟩
  pieces := st.pieces.map (subPiece a)
  outerMap := st.outerMap
  cname := st.subCname c
  seg := fun z => match z with
    | .inl x => st.seg x
    | .inr _ => []
  fringes := st.subFringes a
  ltr := st.ltr
  legs := st.legs
  corners := st.corners ++ [c, c + 1]

end OState

end SymPlGH.Decision.Even.Open
