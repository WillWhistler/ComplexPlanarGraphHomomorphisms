module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TransitionTrack

/-!
# The split, cup, cap and edge on transition coordinates

See Lemma 17.27. An `X` letter has four strands `[row, centre, unit, col]`, the reversed letter `Xᵛ` the
strands `[row, unit, centre, col]`, its centre and unit in the reversed order.
* split `(g; g₁, g₂)`: `X → X' A`: the row, centre and unit go from `g` to `g₁`, the column from `g` to
  `g₂` (it becomes the column of `A`), and the new pair (column of `X'`, row of `A`) is the cup at
  `(g₁, g₂)`; the same for the reversed letter;
* cup `(g; g₁, g₂)`: `A → X Xᵛ`: the row goes to `g₁`, the column to `g₂`, and the three nested cups
  (the centre, unit and column pairs, outermost first) are at `(g₁, g₂)`;
* cap `(g₁, g₂)`: `X Xᵛ → []`: four nested caps at `(g₁, g₂)`;
* edge `(g; g')`: the source `U` on an odd strand, a reversing gate (Lemma 17.27): the row and column strands exchange
  places past the centre and unit strands (the crossings `R×M, R×U, R×C, C×U, C×M`), then one letter on every strand
  from `g` to `g'`.
The transitions of an `X` are those of its frame Lemma 17.27, which follow no law of the tags: the letters of these
roles are admissible at every configuration. The matrix-index parts are the frame readings fixed by the family side.
For each role: its width.

The frame convention these programs assume: (i) every typed odd letter, `X` and `Xᵛ`, has its own frame with the row
strand on the left and the column strand on the right, carrying the indices moved by the left and the right matrix
units of the letter; (ii) the strands of `A` are `[row, col]` in every word. With them the split on `Xᵛ` pairs its
strands as the split on `X`, as in matrix multiplication: no strand of `A` is crossed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix

variable {G : Type} [_root_.Group G] [DecidableEq G] {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {K : Type} [Field K] (par : Fin sd → ZMod 2)

/-- A configured letter: the graded letter from `g` to `g'` with the matrix `M` when admissible, zero
otherwise. -/
def cfgL (ok : Prop) [Decidable ok] (g' g : G) (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin sd) (Fin sd) K :=
  if ok then gradedL crd (moveL g' g M) else 0

/-- Configured letters are transport letters. -/
theorem trLetter_cfgL (ok : Prop) [Decidable ok] (g' g : G) (M : Matrix (Fin n) (Fin n) K) :
    TrLetter crd (cfgL crd ok g' g M) g' g := by
  unfold cfgL; split_ifs
  · exact trLetter_gradedL_moveL crd g' g M
  · exact trLetter_zero crd g' g

/-! ## Split -/

/-- **The split** at `(g; g₁, g₂)`, of `X` and of the reversed letter alike. -/
def splitT (g g₁ g₂ : G) (Mr Mm Mu Mc E : Matrix (Fin n) (Fin n) K) : List (TMove K sd G) :=
  [.mat 0 (cfgL crd True g₁ g Mr) g₁ g, .mat 1 (cfgL crd True g₁ g Mm) g₁ g,
    .mat 2 (cfgL crd True g₁ g Mu) g₁ g, .mat 3 (cfgL crd True g₂ g Mc) g₂ g,
    .cup 3 (cfgL crd True g₂ g₁ E) g₁ g₂]

/-- The moves of the split are good. -/
theorem splitT_good (g g₁ g₂ : G) (Mr Mm Mu Mc E : Matrix (Fin n) (Fin n) K) :
    ∀ μ ∈ splitT crd g g₁ g₂ Mr Mm Mu Mc E, μ.Good crd := by
  intro μ hμ
  simp only [splitT, List.mem_cons, List.not_mem_nil, or_false] at hμ
  rcases hμ with rfl | rfl | rfl | rfl | rfl <;> exact trLetter_cfgL crd _ _ _ _

/-- The moves of the split are in range. -/
theorem splitT_range (g g₁ g₂ : G) (Mr Mm Mu Mc E : Matrix (Fin n) (Fin n) K) :
    InRange ((splitT crd g g₁ g₂ Mr Mm Mu Mc E).map TMove.toMove) 4 ∧
      widthOut ((splitT crd g g₁ g₂ Mr Mm Mu Mc E).map TMove.toMove) 4 = 6 := by
  simp [splitT, TMove.toMove, InRange, MoveInRange, widthOut, widthAfter]

/-! ## Cup -/

/-- **The cup** at `(g; g₁, g₂)`: `A → X Xᵛ`. -/
def cupT (g g₁ g₂ : G) (Mr Mc Em Eu Ec : Matrix (Fin n) (Fin n) K) : List (TMove K sd G) :=
  [.mat 0 (cfgL crd True g₁ g Mr) g₁ g, .mat 1 (cfgL crd True g₂ g Mc) g₂ g,
    .cup 1 (cfgL crd True g₂ g₁ Em) g₁ g₂, .cup 2 (cfgL crd True g₂ g₁ Eu) g₁ g₂,
    .cup 3 (cfgL crd True g₂ g₁ Ec) g₁ g₂]

/-- The moves of the cup are good. -/
theorem cupT_good (g g₁ g₂ : G) (Mr Mc Em Eu Ec : Matrix (Fin n) (Fin n) K) :
    ∀ μ ∈ cupT crd g g₁ g₂ Mr Mc Em Eu Ec, μ.Good crd := by
  intro μ hμ
  simp only [cupT, List.mem_cons, List.not_mem_nil, or_false] at hμ
  rcases hμ with rfl | rfl | rfl | rfl | rfl <;> exact trLetter_cfgL crd _ _ _ _

/-- The moves of the cup are in range. -/
theorem cupT_range (g g₁ g₂ : G) (Mr Mc Em Eu Ec : Matrix (Fin n) (Fin n) K) :
    InRange ((cupT crd g g₁ g₂ Mr Mc Em Eu Ec).map TMove.toMove) 2 ∧
      widthOut ((cupT crd g g₁ g₂ Mr Mc Em Eu Ec).map TMove.toMove) 2 = 8 := by
  simp [cupT, TMove.toMove, InRange, MoveInRange, widthOut, widthAfter]

/-! ## Cap -/

/-- **The cap** at `(g₁, g₂)`: `X Xᵛ → []`. -/
def capT (g₁ g₂ : G) (Ec Eu Em Er : Matrix (Fin n) (Fin n) K) : List (TMove K sd G) :=
  [.cap 3 (cfgL crd True g₂ g₁ Ec) g₁ g₂, .cap 2 (cfgL crd True g₂ g₁ Eu) g₁ g₂,
    .cap 1 (cfgL crd True g₂ g₁ Em) g₁ g₂, .cap 0 (cfgL crd True g₂ g₁ Er) g₁ g₂]

/-- The moves of the cap are good. -/
theorem capT_good (g₁ g₂ : G) (Ec Eu Em Er : Matrix (Fin n) (Fin n) K) :
    ∀ μ ∈ capT crd g₁ g₂ Ec Eu Em Er, μ.Good crd := by
  intro μ hμ
  simp only [capT, List.mem_cons, List.not_mem_nil, or_false] at hμ
  rcases hμ with rfl | rfl | rfl | rfl <;> exact trLetter_cfgL crd _ _ _ _

/-- The moves of the cap are in range. -/
theorem capT_range (g₁ g₂ : G) (Ec Eu Em Er : Matrix (Fin n) (Fin n) K) :
    InRange ((capT crd g₁ g₂ Ec Eu Em Er).map TMove.toMove) 8 ∧
      widthOut ((capT crd g₁ g₂ Ec Eu Em Er).map TMove.toMove) 8 = 0 := by
  simp [capT, TMove.toMove, InRange, MoveInRange, widthOut, widthAfter]

/-! ## Edge -/

/-- **The edge** at `(g; g')`: the row and column strands of `X` exchange places past the centre and unit strands
(the crossings `R×M, R×U, R×C, C×U, C×M`, carrying the cross terms of the reversal sign of Lemma 17.27), then one
letter on every strand. -/
def edgeT (g g' : G) (Mr Mm Mu Mc : Matrix (Fin n) (Fin n) K) : List (TMove K sd G) :=
  [.cross 0, .cross 1, .cross 2, .cross 1, .cross 0,
    .mat 0 (cfgL crd True g' g Mr) g' g, .mat 1 (cfgL crd True g' g Mm) g' g,
    .mat 2 (cfgL crd True g' g Mu) g' g, .mat 3 (cfgL crd True g' g Mc) g' g]

/-- The moves of the edge are good. -/
theorem edgeT_good (g g' : G) (Mr Mm Mu Mc : Matrix (Fin n) (Fin n) K) :
    ∀ μ ∈ edgeT crd g g' Mr Mm Mu Mc, μ.Good crd := by
  intro μ hμ
  simp only [edgeT, List.mem_cons, List.not_mem_nil, or_false] at hμ
  rcases hμ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | trivial
    | exact trLetter_cfgL crd _ _ _ _

/-- The moves of the edge are in range. -/
theorem edgeT_range (g g' : G) (Mr Mm Mu Mc : Matrix (Fin n) (Fin n) K) :
    InRange ((edgeT crd g g' Mr Mm Mu Mc).map TMove.toMove) 4 ∧
      widthOut ((edgeT crd g g' Mr Mm Mu Mc).map TMove.toMove) 4 = 4 := by
  simp [edgeT, TMove.toMove, InRange, MoveInRange, widthOut, widthAfter]

/-! ## Homogeneity and the programs as local entries -/

/-- Configured letters of homogeneous matrices are homogeneous. -/
theorem homogMat_cfgL (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i) (ok : Prop) [Decidable ok]
    (g' g : G) (M : Matrix (Fin n) (Fin n) K) (sh : ZMod 2) (hM : HomogMat parI M sh) :
    HomogMat par (cfgL crd ok g' g M) sh := by
  unfold cfgL
  split_ifs
  · refine homogMat_gradedL crd par parI hpar _ sh fun h' h => ?_
    unfold moveL
    split_ifs
    · exact hM
    · intro x y hxy; exact absurd rfl hxy
  · intro x y hxy; exact absurd rfl hxy

namespace TMove

/-- The letter of a tracked move (the zero matrix for a crossing). -/
def letter : TMove K sd G → Matrix (Fin sd) (Fin sd) K
  | .mat _ A _ _ => A
  | .cup _ A _ _ => A
  | .cap _ A _ _ => A
  | .cross _ => 0

/-- The local entry of a tracked move, its letter read from the table `κ`. -/
def entry {m R : ℕ} [NeZero m] [NeZero R] : TMove K sd G → Fin R → LocalEntry m R
  | .mat i _ _ _, κ => tabEntry 1 i κ
  | .cup i _ _ _, κ => tabEntry 2 i κ
  | .cap i _ _ _, κ => tabEntry 3 i κ
  | .cross i, _ => plainEntry 0 i 0 0

end TMove

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
