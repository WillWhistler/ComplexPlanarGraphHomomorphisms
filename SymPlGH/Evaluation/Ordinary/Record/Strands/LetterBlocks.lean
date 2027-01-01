module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitFieldEntries

/-!
# The forms of the role atoms from block data

See Lemmas 17.27 and 17.19. At fixed labels and tags the block of a role is a sum over the centre
classes present at these labels, so
the letters of a role are arbitrary matrices on the strand indices: on the outer strands they pair the classes, one
letter carries the coefficient of every class, and on the inner strands of `X` a letter carries the multiplicity map of
every pair of classes. At the strand coordinates of two tuples of coordinates of the total fibres the labelled strand
matrix of a role atom is the product of the entries of its letters at the indices of the strands, exactly when every
strand sits at its transition (`copyVal` and `copy_atomMatAt_tup`, and likewise for every role), so its reading in
frames on index tuples is the fibre block of the atom when that block takes these values in the tuple coordinates
(`lform_of_units`, `copy_lform_of_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## Strand coordinates of tuples on short words -/

section Lists

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin n → ℕ)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)
  (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k)

/-- **The strand coordinates of a tuple of coordinates on a word of one letter with two strands.** -/
theorem toListS_tupCoords_one_two {w : List (Fin n)} (x : Fin n) (hw : w = [x]) (hx : s x = 2)
    (o : WordIdx (pdim Φ σ) w) :
    ∃ (h : G) (j₀ j₁ : Fin k), toListS s w (tupCoords Φ σ crd s gr tup w o) = [crd (h, j₀), crd (h, j₁)] := by
  subst hw
  rw [toListS_tupCoords_cons, toListS_tupCoords_nil, ofFn_of_eq_two hx]
  exact ⟨_, _, _, rfl⟩

/-- **The strand coordinates of a tuple of coordinates on a word of two letters with two strands each.** -/
theorem toListS_tupCoords_two_two {w : List (Fin n)} (x x' : Fin n) (hw : w = [x, x']) (hx : s x = 2)
    (hx' : s x' = 2) (o : WordIdx (pdim Φ σ) w) :
    ∃ (h h' : G) (j₀ j₁ j₂ j₃ : Fin k), toListS s w (tupCoords Φ σ crd s gr tup w o) =
      [crd (h, j₀), crd (h, j₁), crd (h', j₂), crd (h', j₃)] := by
  subst hw
  rw [toListS_tupCoords_cons, toListS_tupCoords_cons, toListS_tupCoords_nil, ofFn_of_eq_two hx, ofFn_of_eq_two hx']
  exact ⟨_, _, _, _, _, _, rfl⟩

/-- **The strand coordinates of a tuple of coordinates on a word of one letter.** -/
theorem toListS_tupCoords_single {w : List (Fin n)} (x : Fin n) (hw : w = [x]) (o : WordIdx (pdim Φ σ) w) :
    ∃ (h : G) (js : Fin (s x) → Fin k), toListS s w (tupCoords Φ σ crd s gr tup w o) =
      List.ofFn fun j => crd (h, js j) := by
  subst hw
  rw [toListS_tupCoords_cons, toListS_tupCoords_nil, List.append_nil]
  exact ⟨_, _, rfl⟩

/-- A list of a function on four indices. -/
theorem ofFn_of_eq_four {α : Type} {m : ℕ} (hm : m = 4) (f : Fin m → α) :
    List.ofFn f = [f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩, f ⟨3, by omega⟩] := by
  subst hm
  rfl

omit [DecidableEq G] [NeZero sd] in
/-- **The strand coordinates of a tuple of coordinates on the empty word.** -/
theorem toListS_tupCoords_zero {w : List (Fin n)} (hw : w = []) (o : WordIdx (pdim Φ σ) w) :
    toListS s w (tupCoords Φ σ crd s gr tup w o) = [] := by
  subst hw
  rfl

/-- **The strand coordinates of a tuple of coordinates on a word of one letter with four strands.** -/
theorem toListS_tupCoords_one_four {w : List (Fin n)} (x : Fin n) (hw : w = [x]) (hx : s x = 4)
    (o : WordIdx (pdim Φ σ) w) :
    ∃ (h : G) (j₀ j₁ j₂ j₃ : Fin k), toListS s w (tupCoords Φ σ crd s gr tup w o) =
      [crd (h, j₀), crd (h, j₁), crd (h, j₂), crd (h, j₃)] := by
  subst hw
  rw [toListS_tupCoords_cons, toListS_tupCoords_nil, ofFn_of_eq_four hx]
  exact ⟨_, _, _, _, _, rfl⟩

/-- **The strand coordinates of a tuple of coordinates on a word of a letter with two strands and a letter with four
strands.** -/
theorem toListS_tupCoords_two_four {w : List (Fin n)} (x x' : Fin n) (hw : w = [x, x']) (hx : s x = 2)
    (hx' : s x' = 4) (o : WordIdx (pdim Φ σ) w) :
    ∃ (h h' : G) (j₀ j₁ j₂ j₃ j₄ j₅ : Fin k), toListS s w (tupCoords Φ σ crd s gr tup w o) =
      [crd (h, j₀), crd (h, j₁), crd (h', j₂), crd (h', j₃), crd (h', j₄), crd (h', j₅)] := by
  subst hw
  rw [toListS_tupCoords_cons, toListS_tupCoords_cons, toListS_tupCoords_nil, ofFn_of_eq_two hx, ofFn_of_eq_four hx']
  exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- **The strand coordinates of a tuple of coordinates on a word of a letter with four strands and a letter with two
strands.** -/
theorem toListS_tupCoords_four_two {w : List (Fin n)} (x x' : Fin n) (hw : w = [x, x']) (hx : s x = 4)
    (hx' : s x' = 2) (o : WordIdx (pdim Φ σ) w) :
    ∃ (h h' : G) (j₀ j₁ j₂ j₃ j₄ j₅ : Fin k), toListS s w (tupCoords Φ σ crd s gr tup w o) =
      [crd (h, j₀), crd (h, j₁), crd (h, j₂), crd (h, j₃), crd (h', j₄), crd (h', j₅)] := by
  subst hw
  rw [toListS_tupCoords_cons, toListS_tupCoords_cons, toListS_tupCoords_nil, ofFn_of_eq_four hx, ofFn_of_eq_two hx']
  exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- **The strand coordinates of a tuple of coordinates on a word of two letters with four strands each.** -/
theorem toListS_tupCoords_four_four {w : List (Fin n)} (x x' : Fin n) (hw : w = [x, x']) (hx : s x = 4)
    (hx' : s x' = 4) (o : WordIdx (pdim Φ σ) w) :
    ∃ (h h' : G) (j₀ j₁ j₂ j₃ j₄ j₅ j₆ j₇ : Fin k), toListS s w (tupCoords Φ σ crd s gr tup w o) =
      [crd (h, j₀), crd (h, j₁), crd (h, j₂), crd (h, j₃), crd (h', j₄), crd (h', j₅), crd (h', j₆), crd (h', j₇)] := by
  subst hw
  rw [toListS_tupCoords_cons, toListS_tupCoords_cons, toListS_tupCoords_nil, ofFn_of_eq_four hx, ofFn_of_eq_four hx']
  exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

end Lists

/-! ## The values of the roles at strand coordinates -/

section Values

variable {G : Type} [DecidableEq G] [Monoid G] {n sd : ℕ} (crd : G × Fin n ↪ Fin sd) {K : Type} [MulZeroClass K]

/-- **The index of a strand coordinate**: the index of its preimage under `crd`, and the first index off the range. -/
def crdIdx [NeZero n] (y : Fin sd) : Fin n :=
  haveI := Classical.propDecidable (∃ p, crd p = y)
  if h : ∃ p, crd p = y then (Classical.choose h).2 else 0

omit [DecidableEq G] [Monoid G] in
/-- The index part of the coordinate of `p` is `p.2`. -/
theorem crdIdx_crd [NeZero n] (p : G × Fin n) : crdIdx crd (crd p) = p.2 := by
  unfold crdIdx
  have h : ∃ p', crd p' = crd p := ⟨p, rfl⟩
  rw [dite_eq_left h]
  exact congrArg Prod.snd (crd.injective (Classical.choose_spec h))

/-- The index of the strand coordinate at a position of a list of strand coordinates. -/
abbrev crdAt [NeZero n] [NeZero sd] (ys : List (Fin sd)) (j : ℕ) : Fin n :=
  crdIdx crd (ys.getD j 0)

/-- **The value of a copy at strand coordinates**: when the copy is admissible at the transitions `g`
(`g.1 = g.2.2 * g.2.1`), the strands of its first output sit at `g.2.1`, those of its second output at `g.2.2` and those
of its input at `g.1`, the product of the entries of the row letter `R` (from the input row to the row of the first
output), the column letter `C` (from the input column to the column of the second output) and the cup letter `U`
(joining the column of the first output with the row of the second) at the indices of the strands; zero otherwise. -/
def copyVal [NeZero n] [NeZero sd] (g : G × G × G) (R C U : Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd)) : K :=
  if g.1 = g.2.2 * g.2.1 ∧
      ys = [crd (g.2.1, crdAt crd ys 0), crd (g.2.1, crdAt crd ys 1), crd (g.2.2, crdAt crd ys 2),
        crd (g.2.2, crdAt crd ys 3)] ∧
      xs = [crd (g.1, crdAt crd xs 0), crd (g.1, crdAt crd xs 1)] then
    R (crdAt crd ys 0) (crdAt crd xs 0) * C (crdAt crd ys 3) (crdAt crd xs 1) * U (crdAt crd ys 2) (crdAt crd ys 1)
  else 0

/-- **The value of a field insertion at strand coordinates**: when the line strands sit at the line transition `lt`,
the strands of the input `A` at `g.1` and those of the output `A` at `g.2.1`, the product of the entries of the
endpoint letter `M₀` of the line strands, the row letter `M₁` and the column letter `M₂` at the indices of the strands;
zero otherwise. -/
def evenFieldVal [NeZero n] [NeZero sd] (g : G × G × G) (lt : G) (M₀ M₁ M₂ : Matrix (Fin n) (Fin n) K)
    (ys xs : List (Fin sd)) : K :=
  if ys = [crd (g.2.1, crdAt crd ys 0), crd (g.2.1, crdAt crd ys 1)] ∧
      xs = [crd (lt, crdAt crd xs 0), crd (lt, crdAt crd xs 1), crd (g.1, crdAt crd xs 2),
        crd (g.1, crdAt crd xs 3)] then
    M₀ (crdAt crd xs 1) (crdAt crd xs 0) * M₁ (crdAt crd ys 0) (crdAt crd xs 2) * M₂ (crdAt crd ys 1) (crdAt crd xs 3)
  else 0

/-- **The value of an odd field at strand coordinates**: when the line strands sit at `lt`, the strands of the input
`A` at `g.1` and those of the output at `g.2.1`, the product of the entries of the endpoint letter `M₀`, the row
letter `M₁`, the column letter `M₂` and the cup letter `M₃` of the two inner strands of the output at the indices of the
strands; zero otherwise. -/
def oddFieldVal [NeZero n] [NeZero sd] (g : G × G × G) (lt : G) (M₀ M₁ M₂ M₃ : Matrix (Fin n) (Fin n) K)
    (ys xs : List (Fin sd)) : K :=
  if ys = [crd (g.2.1, crdAt crd ys 0), crd (g.2.1, crdAt crd ys 1), crd (g.2.1, crdAt crd ys 2),
        crd (g.2.1, crdAt crd ys 3)] ∧
      xs = [crd (lt, crdAt crd xs 0), crd (lt, crdAt crd xs 1), crd (g.1, crdAt crd xs 2),
        crd (g.1, crdAt crd xs 3)] then
    M₀ (crdAt crd xs 1) (crdAt crd xs 0) * M₁ (crdAt crd ys 0) (crdAt crd xs 2) * M₂ (crdAt crd ys 3) (crdAt crd xs 3) *
      M₃ (crdAt crd ys 2) (crdAt crd ys 1)
  else 0

/-- **The value of an odd leaf at strand coordinates**: when the line strands sit at `lt` and the strands of the odd
letter at `g.1`, the product of the entries of the endpoint letter `M₀`, the cap letter `M₁` of the two inner strands
and the cap letter `M₂` of the row and the column at the indices of the strands; zero otherwise. -/
def oddLeafVal [NeZero n] [NeZero sd] (g : G × G × G) (lt : G) (M₀ M₁ M₂ : Matrix (Fin n) (Fin n) K)
    (ys xs : List (Fin sd)) : K :=
  if ys = [] ∧
      xs = [crd (lt, crdAt crd xs 0), crd (lt, crdAt crd xs 1), crd (g.1, crdAt crd xs 2), crd (g.1, crdAt crd xs 3),
        crd (g.1, crdAt crd xs 4), crd (g.1, crdAt crd xs 5)] then
    M₀ (crdAt crd xs 1) (crdAt crd xs 0) * M₁ (crdAt crd xs 4) (crdAt crd xs 3) * M₂ (crdAt crd xs 5) (crdAt crd xs 2)
  else 0

/-- **The value of a cup of two odd letters at strand coordinates**: when the strands of the first odd letter sit at
`g.2.1`, those of the second at `g.2.2` and those of the input `A` at `g.1`, the
product of the entries of the row letter `M₀`, the column letter `M₁` and the three nested cup letters `M₂`, `M₃`, `M₄`
at the indices of the strands; zero otherwise. -/
def cupVal [NeZero n] [NeZero sd] (g : G × G × G) (M₀ M₁ M₂ M₃ M₄ : Matrix (Fin n) (Fin n) K)
    (ys xs : List (Fin sd)) : K :=
  if ys = [crd (g.2.1, crdAt crd ys 0), crd (g.2.1, crdAt crd ys 1), crd (g.2.1, crdAt crd ys 2),
        crd (g.2.1, crdAt crd ys 3), crd (g.2.2, crdAt crd ys 4), crd (g.2.2, crdAt crd ys 5),
        crd (g.2.2, crdAt crd ys 6), crd (g.2.2, crdAt crd ys 7)] ∧
      xs = [crd (g.1, crdAt crd xs 0), crd (g.1, crdAt crd xs 1)] then
    M₀ (crdAt crd ys 0) (crdAt crd xs 0) * M₁ (crdAt crd ys 7) (crdAt crd xs 1) * M₂ (crdAt crd ys 6) (crdAt crd ys 1) *
      M₃ (crdAt crd ys 5) (crdAt crd ys 2) * M₄ (crdAt crd ys 4) (crdAt crd ys 3)
  else 0

/-- **The value of a cap of two odd letters at strand coordinates**: when the output is empty and the strands of the
first odd letter sit at `g.1` and those of the second at `g.2.1`, the product of the entries of the four nested cap
letters `M₃`, `M₂`, `M₁`, `M₀` at the indices of the strands; zero otherwise. -/
def capVal [NeZero n] [NeZero sd] (g : G × G × G) (M₀ M₁ M₂ M₃ : Matrix (Fin n) (Fin n) K)
    (ys xs : List (Fin sd)) : K :=
  if ys = [] ∧
      xs = [crd (g.1, crdAt crd xs 0), crd (g.1, crdAt crd xs 1), crd (g.1, crdAt crd xs 2), crd (g.1, crdAt crd xs 3),
        crd (g.2.1, crdAt crd xs 4), crd (g.2.1, crdAt crd xs 5), crd (g.2.1, crdAt crd xs 6),
        crd (g.2.1, crdAt crd xs 7)] then
    M₃ (crdAt crd xs 7) (crdAt crd xs 0) * M₂ (crdAt crd xs 6) (crdAt crd xs 1) * M₁ (crdAt crd xs 5) (crdAt crd xs 2) *
      M₀ (crdAt crd xs 4) (crdAt crd xs 3)
  else 0

/-- **The value of a split at strand coordinates**, of `X` or of `Xᵛ`: when the strands of the output odd letter sit
at `g.2.1`,
those of the output `A` at `g.2.2` and those of the input at `g.1`, the product of the entries of the letters `M₀`,
`M₁`, `M₂` of the row and the two inner strands, the column letter `M₃` and the cup letter `M₄` at the indices of the
strands; zero otherwise. -/
def splitVal [NeZero n] [NeZero sd] (g : G × G × G) (M₀ M₁ M₂ M₃ M₄ : Matrix (Fin n) (Fin n) K)
    (ys xs : List (Fin sd)) : K :=
  if ys = [crd (g.2.1, crdAt crd ys 0), crd (g.2.1, crdAt crd ys 1), crd (g.2.1, crdAt crd ys 2),
        crd (g.2.1, crdAt crd ys 3), crd (g.2.2, crdAt crd ys 4), crd (g.2.2, crdAt crd ys 5)] ∧
      xs = [crd (g.1, crdAt crd xs 0), crd (g.1, crdAt crd xs 1), crd (g.1, crdAt crd xs 2),
        crd (g.1, crdAt crd xs 3)] then
    M₀ (crdAt crd ys 0) (crdAt crd xs 0) * M₁ (crdAt crd ys 1) (crdAt crd xs 1) * M₂ (crdAt crd ys 2) (crdAt crd xs 2) *
      M₃ (crdAt crd ys 5) (crdAt crd xs 3) * M₄ (crdAt crd ys 4) (crdAt crd ys 3)
  else 0

/-- **The value of an edge at strand coordinates**: when the strands of the output sit at `g.2.1` and those of the
input at `g.1`, the product of the entries of its four letters
at the indices of the strands, the row and the column of the input exchanged; zero otherwise. -/
def edgeVal [NeZero n] [NeZero sd] (g : G × G × G) (M₀ M₁ M₂ M₃ : Matrix (Fin n) (Fin n) K)
    (ys xs : List (Fin sd)) : K :=
  if ys = [crd (g.2.1, crdAt crd ys 0), crd (g.2.1, crdAt crd ys 1), crd (g.2.1, crdAt crd ys 2),
        crd (g.2.1, crdAt crd ys 3)] ∧
      xs = [crd (g.1, crdAt crd xs 0), crd (g.1, crdAt crd xs 1), crd (g.1, crdAt crd xs 2),
        crd (g.1, crdAt crd xs 3)] then
    M₀ (crdAt crd ys 0) (crdAt crd xs 3) * M₁ (crdAt crd ys 1) (crdAt crd xs 1) * M₂ (crdAt crd ys 2) (crdAt crd xs 2) *
      M₃ (crdAt crd ys 3) (crdAt crd xs 0)
  else 0

end Values

/-- **The signs of the five crossings of an edge** at the strand coordinates of its input. -/
def edgeSign {sd : ℕ} [NeZero sd] {K : Type} [CommRing K] (par : Fin sd → ZMod 2) (xs : List (Fin sd)) : K :=
  bitSign (par (xs.getD 3 0) * par (xs.getD 1 0)) * bitSign (par (xs.getD 3 0) * par (xs.getD 2 0)) *
    bitSign (par (xs.getD 3 0) * par (xs.getD 0 0)) * bitSign (par (xs.getD 2 0) * par (xs.getD 0 0)) *
    bitSign (par (xs.getD 1 0) * par (xs.getD 0 0))

/-- **The value of a reader with letters `D` on its strands at the transition `g`** at strand coordinates: the product
over the strands of the entries of their letters, each strand of both words at `g`. -/
def readerVal {G : Type} [DecidableEq G] {n sd : ℕ} [NeZero n] [NeZero sd] (crd : G × Fin n ↪ Fin sd) {K : Type}
    [CommSemiring K] (g : G) (D : Fin 4 → Matrix (Fin n) (Fin n) K) (s : ℕ) (ys xs : List (Fin sd)) : K :=
  ∏ j : Fin s, if ys.getD j 0 = crd (g, crdIdx crd (ys.getD j 0)) ∧ xs.getD j 0 = crd (g, crdIdx crd (xs.getD j 0)) then
    D ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩ (crdIdx crd (ys.getD j 0)) (crdIdx crd (xs.getD j 0)) else 0

/-! ## The kernel of a copy -/

section CopyKernel

variable {G : Type} [_root_.Group G] [DecidableEq G] {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {K : Type} [Field K] (par : Fin sd → ZMod 2)

omit [_root_.Group G] [NeZero sd] in
/-- A graded letter at two real strand coordinates is the entry of its matrix at their indices exactly when they sit
at its transitions. -/
theorem gradedL_moveL_apply (g' g : G) (M : Matrix (Fin n) (Fin n) K) (h' h : G) (i' i : Fin n) :
    gradedL crd (moveL g' g M) (crd (h', i')) (crd (h, i)) = if h' = g' ∧ h = g then M i' i else 0 := by
  rw [gradedL_crd]
  unfold moveL
  split_ifs <;> rfl

/-- **The kernel of a copy**: on real strand coordinates, the product of the entries of the row, column and cup letters
exactly when the copy is admissible and every strand sits at its transition. -/
theorem kern_copyMoves_apply (g g₁ g₂ : G) (Mr Mc E : Matrix (Fin n) (Fin n) K) (h₀ h₁ h₂ h₃ k₀ k₁ : G)
    (j₀ j₁ j₂ j₃ i₀ i₁ : Fin n) :
    kern par (copyMoves crd g g₁ g₂ Mr Mc E) [crd (h₀, j₀), crd (h₁, j₁), crd (h₂, j₂), crd (h₃, j₃)]
        [crd (k₀, i₀), crd (k₁, i₁)] =
      if g = g₂ * g₁ ∧ (h₀ = g₁ ∧ k₀ = g) ∧ (h₃ = g₂ ∧ k₁ = g) ∧ (h₂ = g₂ ∧ h₁ = g₁) then
        Mr j₀ i₀ * Mc j₃ i₁ * E j₂ j₁
      else 0 := by
  unfold copyMoves CopyOK
  by_cases hg : g = g₂ * g₁
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg), kern_copy_apply, gradedL_moveL_apply, gradedL_moveL_apply,
      gradedL_moveL_apply, ite_mul_three]
    exact if_congr ⟨fun h => ⟨hg, h⟩, fun h => h.2⟩ rfl rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hg), kern_copy_apply,
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hg h.1)]
    simp

end CopyKernel

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}
  {σ' : Fin T.letters → ι} {κ : Lp.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- **The fibre block of an atom at the point of its tags**, in Kronecker coordinates at the end labels of a path. -/
abbrev tagBlock (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (a : RefAtom (withReaders T.signature)) {kt : ℕ} (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input a.1)) :
    Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output a.1))
      (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input a.1)) ℂ :=
  kronAt Φ (someL σ') ((withReaders T.signature).output a.1) (p 0) (p (Fin.last _)) *
    Ψ a (tagPointAt ι e t (idx a)) (p 0) (p (Fin.last _)) *
    (kronAt Φ (someL σ') ((withReaders T.signature).input a.1) (p 0) (p (Fin.last _)))ᴴ

omit [Fintype G] in
/-- **The form of an atom from the values of its letters** (Lemma 17.19): when at the strand coordinates of two
tuples of coordinates of the total fibres the strand matrix of the atom at a label is a value `U` of the strand
coordinates (`hU`), the form holds in frames on index tuples when the fibre block of the atom at the tags vanishes off
the law (`hlaw`) and, where the law holds, takes in the tuple coordinates the value `U` at the label of the left face
(`hblk`). -/
theorem lform_of_units (a : RefAtom (withReaders T.signature)) {kt : ℕ}
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (U : (Fin kt → Fin d) → J₀ → List (Fin sd) → List (Fin sd) → Lp.K)
    (hU : ∀ (t : Fin kt → Fin d) (l : J₀) (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output a.1))
      (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input a.1)),
      atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l a
          (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o) (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
        U t l (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hlaw : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)), EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i → tagBlock (e := e) legs idx Ψ a t p o i = 0)
    (hblk : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ a t p o i =
          κ (U t (p 0) (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
            (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))) :
    LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) a (kt := kt) Fr legs idx Ψ :=
  lform_of_entries ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par a Fr tup hB legs idx Ψ hlaw
    fun t p q hl o i ho hi => by
      rw [hU]
      exact (hblk t p q hl o i ho hi).symm

/-- **The entries of a copy atom**: at real strand coordinates of its words, the labelled strand matrix at a label is
the product of the entries of its row, column and cup letters exactly when the copy is admissible at the transitions
of its configuration and every strand sits at its transition. -/
theorem copy_atomMatAt (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .copy))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy))))
    (h₀ h₁ h₂ h₃ k₀ k₁ : G) (j₀ j₁ j₂ j₃ i₀ i₁ : Fin n)
    (hy : toListS (sOf ρ) _ y = [crd (h₀, j₀), crd (h₁, j₁), crd (h₂, j₂), crd (h₃, j₃)])
    (hx : toListS (sOf ρ) _ x = [crd (k₀, i₀), crd (k₁, i₁)]) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
      (Fin.castAdd T.letters (ρ.coupon .copy), refs)
        y x =
      if (cfgTr tagTr t refs).1 = (cfgTr tagTr t refs).2.2 * (cfgTr tagTr t refs).2.1 ∧
          (h₀ = (cfgTr tagTr t refs).2.1 ∧ k₀ = (cfgTr tagTr t refs).1) ∧
          (h₃ = (cfgTr tagTr t refs).2.2 ∧ k₁ = (cfgTr tagTr t refs).1) ∧
          (h₂ = (cfgTr tagTr t refs).2.2 ∧ h₁ = (cfgTr tagTr t refs).2.1) then
        frCfg frL t refs .copyR l j₀ i₀ * frCfg frL t refs .copyC l j₃ i₁ * frCfg frL t refs .copyU l j₂ j₁
      else 0 := by
  rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj .copy t refs l y x, hy, hx]
  have hp : roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt plainML l)
      .copy t
    refs =
      copyMoves crd (cfgTr tagTr t refs).1 (cfgTr tagTr t refs).2.1 (cfgTr tagTr t refs).2.2
        (frCfg frL t refs .copyR l) (frCfg frL t refs .copyC l) (frCfg frL t refs .copyU l) := by
    unfold roleProgAt
    rw [progMoves_copy]
  rw [hp, kern_copyMoves_apply]

/-- **The strand matrix of a copy atom is `copyVal`** of its letters at the strand coordinates of two tuples of
coordinates of the total fibres. -/
theorem copy_atomMatAt_tup [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (t : Fin kt → Fin d)
    (refs : TagRefs) (l : J₀) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .copy))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy)))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
      (Fin.castAdd T.letters (ρ.coupon .copy), refs)
        (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o) (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
      copyVal crd (cfgTr tagTr t refs) (frCfg frL t refs .copyR l) (frCfg frL t refs .copyC l)
        (frCfg frL t refs .copyU l)
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) := by
  classical
  obtain ⟨h, h', j₀, j₁, j₂, j₃, hy⟩ := toListS_tupCoords_two_two Φ (someL σ') crd (sOf ρ) Fr.gr tup _ _
    (copy_output ρ _ rfl) (sOf_even ρ) (sOf_even ρ) o
  obtain ⟨k, i₀, i₁, hx⟩ := toListS_tupCoords_one_two Φ (someL σ') crd (sOf ρ) Fr.gr tup _ (copy_input ρ _ rfl)
    (sOf_even ρ) i
  rw [copy_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj t refs l _ _ h h h' h' k k j₀ j₁
    j₂ j₃ i₀ i₁ hy hx, copyVal, hy, hx]
  simp only [crdAt, List.getD_cons_succ, List.getD_cons_zero, crdIdx_crd]
  refine if_congr ?_ rfl rfl
  simp only [List.cons.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true]
  tauto

/-- **The strand matrix of a field insertion is `evenFieldVal`** of its letters at the strand coordinates of two tuples
of coordinates of the total fibres. -/
theorem evenField_atomMatAt_tup [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (r : Fin N) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (o : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r))))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs)
        (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o) (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
      evenFieldVal crd (cfgTr tagTr t refs) 1 (frCfg frL t refs (.even r 0) l)
        (frCfg frL t refs (.even r 1) l) (frCfg frL t refs (.even r 2) l)
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) := by
  classical
  obtain ⟨h, j₀, j₁, hy⟩ := toListS_tupCoords_one_two Φ (someL σ') crd (sOf ρ) Fr.gr tup _ (evenField_output ρ r)
    (sOf_even ρ) o
  obtain ⟨k, k', i₀, i₁, i₂, i₃, hx⟩ := toListS_tupCoords_two_two Φ (someL σ') crd (sOf ρ) Fr.gr tup _ _
    (evenField_input ρ r) (sOf_line ρ r false) (sOf_even ρ) i
  rw [evenField_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj r t refs l _ _ h h k k k' k'
    j₀ j₁ i₀ i₁ i₂ i₃ hy hx, evenFieldVal, hy, hx]
  simp only [crdAt, List.getD_cons_succ, List.getD_cons_zero, crdIdx_crd]
  refine if_congr ?_ rfl rfl
  simp only [List.cons.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true]
  tauto

/-- **The strand matrix of an odd field is `oddFieldVal`** of its letters at the strand coordinates of two tuples of
coordinates of the total fibres. -/
theorem oddField_atomMatAt_tup [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (r : Fin N) (o : Bool) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (o' : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r o)))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddField r o))))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.oddField r o)), refs)
        (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o') (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
      oddFieldVal crd (cfgTrX tagTr lineR trXL (.oddF r o) t refs l) 1 (frCfg frL t refs (.oddF r o 0) l)
        (frCfg frL t refs (.oddF r o 1) l) (frCfg frL t refs (.oddF r o 2) l) (frCfg frL t refs (.oddF r o 3) l)
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o'))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) := by
  classical
  obtain ⟨h, j₀, j₁, j₂, j₃, hy⟩ := toListS_tupCoords_one_four Φ (someL σ') crd (sOf ρ) Fr.gr tup _
    (oddField_output ρ r o) (sOf_odd ρ o) o'
  obtain ⟨k, k', i₀, i₁, i₂, i₃, hx⟩ := toListS_tupCoords_two_two Φ (someL σ') crd (sOf ρ) Fr.gr tup _ _
    (oddField_input ρ r o) (sOf_line ρ r (!o)) (sOf_even ρ) i
  rw [oddField_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj r o t refs l _ rfl _ _ h h h h
    k k k' k' j₀ j₁ j₂ j₃ i₀ i₁ i₂ i₃ hy hx, oddFieldVal, hy, hx]
  simp only [crdAt, List.getD_cons_succ, List.getD_cons_zero, crdIdx_crd]
  refine if_congr ?_ rfl rfl
  simp only [List.cons.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true]
  tauto

/-- **The strand matrix of an odd leaf is `oddLeafVal`** of its letters at the strand coordinates of two tuples of
coordinates of the total fibres. -/
theorem oddLeaf_atomMatAt_tup [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (r : Fin N) (o : Bool) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (o' : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r o)))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r o))))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r o)), refs)
        (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o') (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
      oddLeafVal crd (cfgTrX tagTr lineR trXL (.leaf r o) t refs l) 1 (frCfg frL t refs (.leaf r o 0) l)
        (frCfg frL t refs (.leaf r o 1) l) (frCfg frL t refs (.leaf r o 2) l)
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o'))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) := by
  classical
  have hy := toListS_tupCoords_zero Φ (someL σ') crd (sOf ρ) Fr.gr tup (oddLeaf_output ρ r o) o'
  obtain ⟨k, k', i₀, i₁, i₂, i₃, i₄, i₅, hx⟩ := toListS_tupCoords_two_four Φ (someL σ') crd (sOf ρ) Fr.gr tup _ _
    (oddLeaf_input ρ r o) (sOf_line ρ r o) (sOf_odd ρ o) i
  rw [oddLeaf_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj r o t refs l _ rfl _ _ k k k'
    k' k' k' i₀ i₁ i₂ i₃ i₄ i₅ hy hx, oddLeafVal, hy, hx]
  simp only [crdAt, List.getD_cons_succ, List.getD_cons_zero, crdIdx_crd]
  refine if_congr ?_ rfl rfl
  simp only [List.cons.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true, true_and]
  tauto

/-- **The strand matrix of a cup of two odd letters is `cupVal`** of its letters at the strand coordinates of two tuples
of coordinates of the total fibres. -/
theorem cup_atomMatAt_tup [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (o : Bool) {kt : ℕ} (t : Fin kt → Fin d)
    (refs : TagRefs) (l : J₀) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (o' : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup o)))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cup o))))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.cup o)), refs)
        (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o') (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
      cupVal crd (cfgTrX tagTr lineR trXL (.cup o) t refs l) (frCfg frL t refs (.cup o 0) l)
        (frCfg frL t refs (.cup o 1) l)
        (frCfg frL t refs (.cup o 2) l) (frCfg frL t refs (.cup o 3) l) (frCfg frL t refs (.cup o 4) l)
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o'))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) := by
  classical
  obtain ⟨h, h', j₀, j₁, j₂, j₃, j₄, j₅, j₆, j₇, hy⟩ := toListS_tupCoords_four_four Φ (someL σ') crd (sOf ρ) Fr.gr tup
    _ _ (cup_output ρ o) (sOf_odd ρ o) (sOf_odd ρ (!o)) o'
  obtain ⟨k, i₀, i₁, hx⟩ := toListS_tupCoords_one_two Φ (someL σ') crd (sOf ρ) Fr.gr tup _ (cup_input ρ o)
    (sOf_even ρ) i
  rw [cup_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj o t refs l _ rfl _ _ h h h h h' h'
    h' h' k k j₀ j₁ j₂ j₃ j₄ j₅ j₆ j₇ i₀ i₁ hy hx, cupVal, hy, hx]
  simp only [crdAt, List.getD_cons_succ, List.getD_cons_zero, crdIdx_crd]
  refine if_congr ?_ rfl rfl
  simp only [List.cons.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true]
  tauto

/-- **The strand matrix of a cap of two odd letters is `capVal`** of its letters at the strand coordinates of two tuples
of coordinates of the total fibres. -/
theorem cap_atomMatAt_tup [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (o : Bool) {kt : ℕ} (t : Fin kt → Fin d)
    (refs : TagRefs) (l : J₀) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (o' : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cap o)))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cap o))))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.cap o)), refs)
        (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o') (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
      capVal crd (cfgTrX tagTr lineR trXL (.cap o) t refs l) (frCfg frL t refs (.cap o 0) l)
        (frCfg frL t refs (.cap o 1) l)
        (frCfg frL t refs (.cap o 2) l) (frCfg frL t refs (.cap o 3) l)
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o'))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) := by
  classical
  have hy := toListS_tupCoords_zero Φ (someL σ') crd (sOf ρ) Fr.gr tup (cap_output ρ o) o'
  obtain ⟨k, k', i₀, i₁, i₂, i₃, i₄, i₅, i₆, i₇, hx⟩ := toListS_tupCoords_four_four Φ (someL σ') crd (sOf ρ) Fr.gr tup
    _ _ (cap_input ρ o) (sOf_odd ρ o) (sOf_odd ρ (!o)) i
  rw [cap_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj o t refs l _ rfl _ _ k k k k k' k'
    k' k' i₀ i₁ i₂ i₃ i₄ i₅ i₆ i₇ hy hx, capVal, hy, hx]
  simp only [crdAt, List.getD_cons_succ, List.getD_cons_zero, crdIdx_crd]
  refine if_congr ?_ rfl rfl
  simp only [List.cons.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true, true_and]
  tauto

/-- **The strand matrix of a split is `splitVal`** of its letters at the strand coordinates of two tuples of
coordinates of the total fibres. -/
theorem split_atomMatAt_tup [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (o : Bool) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (o' : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split o)))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.split o))))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.split o)), refs)
        (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o') (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
      splitVal crd (cfgTrX tagTr lineR trXL (.split o) t refs l) (frCfg frL t refs (.split o 0) l)
        (frCfg frL t refs (.split o 1) l)
        (frCfg frL t refs (.split o 2) l) (frCfg frL t refs (.split o 3) l) (frCfg frL t refs (.split o 4) l)
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o'))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) := by
  classical
  obtain ⟨h, h', j₀, j₁, j₂, j₃, j₄, j₅, hy⟩ := toListS_tupCoords_four_two Φ (someL σ') crd (sOf ρ) Fr.gr tup _ _
    (split_output ρ o) (sOf_odd ρ o) (sOf_even ρ) o'
  obtain ⟨k, i₀, i₁, i₂, i₃, hx⟩ := toListS_tupCoords_one_four Φ (someL σ') crd (sOf ρ) Fr.gr tup _
    (split_input ρ o) (sOf_odd ρ o) i
  rw [split_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj o t refs l _ rfl _ _ h h h h h'
    h' k k k k j₀ j₁ j₂ j₃ j₄ j₅ i₀ i₁ i₂ i₃ hy hx, splitVal, hy, hx]
  simp only [crdAt, List.getD_cons_succ, List.getD_cons_zero, crdIdx_crd]
  refine if_congr ?_ rfl rfl
  simp only [List.cons.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true]
  tauto

/-- **The strand matrix of an edge** is the sign of its crossings times `edgeVal` of its letters, at the strand
coordinates of two tuples of coordinates of the total fibres. -/
theorem edge_atomMatAt_tup [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (o : Bool) {kt : ℕ} (t : Fin kt → Fin d)
    (refs : TagRefs) (l : J₀) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (o' : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge o)))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge o))))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.edge o)), refs)
        (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o') (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
      edgeSign par (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) *
        edgeVal crd (cfgTrX tagTr lineR trXL (.edge o) t refs l) (frCfg frL t refs (.edge o 0) l)
          (frCfg frL t refs (.edge o 1) l)
          (frCfg frL t refs (.edge o 2) l) (frCfg frL t refs (.edge o 3) l)
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o'))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) := by
  classical
  obtain ⟨h, j₀, j₁, j₂, j₃, hy⟩ := toListS_tupCoords_one_four Φ (someL σ') crd (sOf ρ) Fr.gr tup _
    (edge_output ρ o) (sOf_odd ρ o) o'
  obtain ⟨k, i₀, i₁, i₂, i₃, hx⟩ := toListS_tupCoords_one_four Φ (someL σ') crd (sOf ρ) Fr.gr tup _
    (edge_input ρ o) (sOf_odd ρ o) i
  rw [edge_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj o t refs l _ rfl _ _ h h h h k k k
    k j₀ j₁ j₂ j₃ i₀ i₁ i₂ i₃ hy hx, edgeSign, edgeVal, hy, hx]
  simp only [crdAt, List.getD_cons_succ, List.getD_cons_zero, crdIdx_crd]
  refine congrArg _ (if_congr ?_ rfl rfl)
  simp only [List.cons.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true]
  tauto

omit [Fintype G] [Fintype J₀] [DecidableEq J₀] in
/-- **The entries of a reader atom with letters at one transition**: if every strand letter of the reader at the
configuration of the atom is a matrix `D j` at the transition `g` and zero at the other transitions, the labelled
strand matrix at a label is the product over the strands of the graded letters. -/
theorem reader_atomMatAt_gen (x : Fin T.letters) {kt : ℕ} (t : Fin kt → Fin d) (t₀ : ℕ) (l : J₀)
    (D : Fin 4 → Matrix (Fin n) (Fin n) Lp.K) (g : G)
    (hR : ∀ (j : Fin 4) (h : G), frRL (.reader x j) (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 h l =
      if h = g then D j else 0)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
    (x' : WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
    (hy : (toListS (sOf ρ) _ y).length = sOf ρ x) (hx : (toListS (sOf ρ) _ x').length = sOf ρ x) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.natAdd T.signature.coupons x, readerRefs t₀) y x' =
      ∏ j : Fin (sOf ρ x), gradedL crd (moveL g g (D ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩))
        (at' (toListS (sOf ρ) _ y) j) (at' (toListS (sOf ρ) _ x') j) := by
  have hk := readerAtom_kernel ρ roleOf crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l) (frShAt frSh l)
    (plainAt plainML l) σc par x
    (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)) y x'
  refine hk.trans ?_
  rw [kern_parMats par (sOf ρ x) _ _ _ hy hx]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hL : readerSlotLetters crd (frRAt frRL l) x (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)) j =
      gradedL crd (moveL g g (D ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩)) := by
    unfold readerSlotLetters
    rw [readerL_eq_moveL crd _ g fun h hh => by simp only [frRAt, hR, hh, ↓reduceIte]]
    simp only [frRAt, hR, ↓reduceIte]
  rw [hL]

omit [Fintype G] in
/-- **The strand matrix of a reader atom with letters at one transition is `readerVal`** at the strand coordinates
of two tuples of coordinates of the total fibres. -/
theorem reader_atomMatAt_tup [NeZero n] (x : Fin T.letters) {kt : ℕ} (t : Fin kt → Fin d) (t₀ : ℕ) (l : J₀)
    (D : Fin 4 → Matrix (Fin n) (Fin n) Lp.K) (g : G)
    (hR : ∀ (j : Fin 4) (h : G), frRL (.reader x j) (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 h l =
      if h = g then D j else 0)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.natAdd T.signature.coupons x, readerRefs t₀)
        (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o) (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
      readerVal crd g D (sOf ρ x)
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) := by
  classical
  obtain ⟨h, js, hy⟩ := toListS_tupCoords_single Φ (someL σ') crd (sOf ρ) Fr.gr tup x
    (withReaders_output_reader T.signature x) o
  obtain ⟨h', is, hx⟩ := toListS_tupCoords_single Φ (someL σ') crd (sOf ρ) Fr.gr tup x
    (withReaders_input_reader T.signature x) i
  rw [reader_atomMatAt_gen ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par x t t₀ l D g hR _ _
    (by rw [hy, List.length_ofFn]) (by rw [hx, List.length_ofFn]), readerVal, hy, hx]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [at', at', List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt),
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt), List.getElem_ofFn, List.getElem_ofFn,
    gradedL_crd, crdIdx_crd, crdIdx_crd]
  simp only [moveL, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true]
  split_ifs <;> rfl

/-- **The strand matrix of a root atom** at the strand coordinates of a tuple of coordinates of the total fibre of its
output is the entry of its cup letter at the two strands of the output. -/
theorem root_atomMatAt_tup (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs)
    (l : J₀) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root)))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
      (Fin.castAdd T.letters (ρ.coupon .root), refs)
        (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o) (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
      plainML .rootU l ((toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o)).getD 1 0)
        ((toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o)).getD 0 0) := by
  obtain ⟨h, j₀, j₁, hy⟩ := toListS_tupCoords_one_two Φ (someL σ') crd (sOf ρ) Fr.gr tup _ (root_output ρ)
    (sOf_even ρ) o
  have hx := toListS_tupCoords_zero Φ (someL σ') crd (sOf ρ) Fr.gr tup (root_input ρ) i
  rw [root_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj t refs l _ _ _ _ hy hx, hy]
  rfl

/-- **The strand matrix of a counit atom** at the strand coordinates of a tuple of coordinates of the total fibre of
its input is the entry of its cap letter at the two strands of the input. -/
theorem counit_atomMatAt_tup (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs)
    (l : J₀) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit)))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
      (Fin.castAdd T.letters (ρ.coupon .counit), refs)
        (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o) (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
      counitLetter crd tagTr (frAt frL l) (refConfig (List.ofFn t, List.ofFn t) refs)
        ((toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)).getD 1 0)
        ((toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)).getD 0 0) := by
  have hy := toListS_tupCoords_zero Φ (someL σ') crd (sOf ρ) Fr.gr tup (counit_output ρ) o
  obtain ⟨h, j₀, j₁, hx⟩ := toListS_tupCoords_one_two Φ (someL σ') crd (sOf ρ) Fr.gr tup _ (counit_input ρ)
    (sOf_even ρ) i
  rw [counit_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj t refs l _ _ _ _ hy hx, hx]
  rfl

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
