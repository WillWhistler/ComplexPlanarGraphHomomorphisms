module

public import SymPlGH.Paper.Section17SlotPrograms

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 17: the matrices of the moves on a row of slots

The entries of the matrix of each move of the paragraph "Slots, moves and the slot form" of Section 17, read on the
coordinates of the row split at the slots on which the move acts (`rowAppend`): a fixed matrix on one slot
(`Move.eval_mat`), a fixed vector (`Move.eval_vec`), a fixed number (`Move.eval_num`), a cup (`Move.eval_cup`), a cap
(`Move.eval_cap`) and an exchange with its sign (`Move.eval_exch`). Composites of moves are concatenated
(`Moves.append`, with its matrix `Moves.eval_append`) and carried along equalities of rows (`Moves.castRows`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section17Slots

open Matrix
open scoped Kronecker

variable {K : Type} [CommRing K]

/-! ## Coordinates of rows along equalities of rows -/

theorem cast_cons_pair (a : Slot) {X Y : List Slot} (h : X = Y) (h' : RowIdx (a :: X) = RowIdx (a :: Y))
    (x : Fin a.dim) (y : RowIdx X) :
    Equiv.cast h' (x, y) = (x, Equiv.cast (congrArg RowIdx h) y) := by
  subst h
  rfl

theorem cast_self {X : List Slot} (h : RowIdx X = RowIdx X) (y : RowIdx X) : Equiv.cast h y = y := rfl

theorem rowAppend_nil (r : List Slot) (j : RowIdx r) : rowAppend [] r j = ((), j) := rfl

theorem rowAppend_cons (a : Slot) (l r : List Slot) (x : Fin a.dim) (j : RowIdx (l ++ r)) :
    rowAppend (a :: l) r (x, j) = ((x, (rowAppend l r j).1), (rowAppend l r j).2) := rfl

theorem rowSplit_apply (l μ r : List Slot) (k : RowIdx (l ++ μ ++ r)) :
    rowSplit l μ r k = ((rowAppend l μ (rowAppend (l ++ μ) r k).1).1,
      ((rowAppend l μ (rowAppend (l ++ μ) r k).1).2, (rowAppend (l ++ μ) r k).2)) := rfl

theorem rowAppend_one (s : Slot) (r : List Slot) (x : Fin s.dim) (j : RowIdx r) :
    rowAppend [s] r (x, j) = ((x, ()), j) := rfl

theorem rowAppend_two (s s' : Slot) (r : List Slot) (x : Fin s.dim) (y : Fin s'.dim) (j : RowIdx r) :
    rowAppend [s, s'] r (x, (y, j)) = ((x, (y, ())), j) := rfl

/-- **The coordinates of `l ++ μ ++ r`, split**, read on `l ++ (μ ++ r)`. -/
theorem rowSplit_cast : ∀ (l μ r : List Slot) (h : RowIdx (l ++ (μ ++ r)) = RowIdx (l ++ μ ++ r))
    (j : RowIdx (l ++ (μ ++ r))),
    rowSplit l μ r (Equiv.cast h j) = ((rowAppend l (μ ++ r) j).1, rowAppend μ r (rowAppend l (μ ++ r) j).2)
  | [], μ, r, h, j => by
    rw [cast_self]
    rfl
  | a :: l, μ, r, h, (x, j) => by
    rw [cast_cons_pair a (List.append_assoc l μ r).symm h x j]
    have ih := rowSplit_cast l μ r (congrArg RowIdx (List.append_assoc l μ r).symm) j
    have e : ∀ c : RowIdx (l ++ μ ++ r), rowSplit (a :: l) μ r (x, c) =
        ((x, (rowSplit l μ r c).1), (rowSplit l μ r c).2) := fun _ => rfl
    rw [e, ih]
    rfl

theorem rowSplit_cast₀ (l r : List Slot) (h : RowIdx (l ++ r) = RowIdx (l ++ [] ++ r)) (j : RowIdx (l ++ r)) :
    rowSplit l [] r (Equiv.cast h j) = ((rowAppend l r j).1, ((), (rowAppend l r j).2)) :=
  rowSplit_cast l [] r h j

theorem rowSplit_cast₁ (l r : List Slot) (s : Slot) (h : RowIdx (l ++ s :: r) = RowIdx (l ++ [s] ++ r))
    (j : RowIdx (l ++ s :: r)) :
    rowSplit l [s] r (Equiv.cast h j) =
      ((rowAppend l (s :: r) j).1, (((rowAppend l (s :: r) j).2.1, ()), (rowAppend l (s :: r) j).2.2)) :=
  rowSplit_cast l [s] r h j

theorem rowSplit_cast₂ (l r : List Slot) (s s' : Slot) (h : RowIdx (l ++ s :: s' :: r) = RowIdx (l ++ [s, s'] ++ r))
    (j : RowIdx (l ++ s :: s' :: r)) :
    rowSplit l [s, s'] r (Equiv.cast h j) =
      ((rowAppend l (s :: s' :: r) j).1, (((rowAppend l (s :: s' :: r) j).2.1,
        ((rowAppend l (s :: s' :: r) j).2.2.1, ())), (rowAppend l (s :: s' :: r) j).2.2.2)) :=
  rowSplit_cast l [s, s'] r h j

/-! ## The entries of the moves -/

theorem onMiddle_apply (l r : List Slot) {μ μ' : List Slot} (M : Matrix (RowIdx μ') (RowIdx μ) K)
    (j : RowIdx l × (RowIdx μ' × RowIdx r)) (i : RowIdx l × (RowIdx μ × RowIdx r)) :
    onMiddle l r M j i = (if j.1 = i.1 then 1 else 0) * (M j.2.1 i.2.1 * (if j.2.2 = i.2.2 then 1 else 0)) := by
  simp only [onMiddle, kroneckerMap_apply, Matrix.one_apply]

/-- **A fixed matrix on one slot**: the matrix on that slot, the identity on the others. -/
theorem Move.eval_mat (l r : List Slot) {s s' : Slot} (A : Matrix (Fin s'.dim) (Fin s.dim) K)
    (j : RowIdx (l ++ s' :: r)) (i : RowIdx (l ++ s :: r)) :
    (Move.mat l r A).eval j i =
      if (rowAppend l _ j).1 = (rowAppend l _ i).1 ∧ (rowAppend l _ j).2.2 = (rowAppend l _ i).2.2 then
        A (rowAppend l _ j).2.1 (rowAppend l _ i).2.1 else 0 := by
  simp only [Move.eval, atMiddle, submatrix_apply, onMiddle_apply]
  rw [rowSplit_cast₁ l r s', rowSplit_cast₁ l r s]
  generalize rowAppend l (s' :: r) j = J
  generalize rowAppend l (s :: r) i = I
  obtain ⟨jl, x, jr⟩ := J
  obtain ⟨il, y, ir⟩ := I
  simp only [moveSlotMat, submatrix_apply, oneSlot, Equiv.prodUnique_apply]
  split_ifs with h1 h2 h3 <;> simp_all <;> rfl

/-- **A fixed vector creating a slot.** -/
theorem Move.eval_vec (l r : List Slot) {s : Slot} (v : Fin s.dim → K)
    (j : RowIdx (l ++ s :: r)) (i : RowIdx (l ++ r)) :
    (Move.vec l r v).eval j i =
      if (rowAppend l _ j).1 = (rowAppend l r i).1 ∧ (rowAppend l _ j).2.2 = (rowAppend l r i).2 then
        v (rowAppend l _ j).2.1 else 0 := by
  simp only [Move.eval, atMiddle, submatrix_apply, onMiddle_apply]
  rw [rowSplit_cast₁ l r s, rowSplit_cast₀ l r]
  generalize rowAppend l (s :: r) j = J
  generalize rowAppend l r i = I
  obtain ⟨jl, x, jr⟩ := J
  obtain ⟨il, ir⟩ := I
  simp only [moveSlotVec, oneSlot, Equiv.prodUnique_apply]
  split_ifs with h1 h2 h3 <;> simp_all <;> rfl

/-- **A fixed number.** -/
theorem Move.eval_num (ρ : List Slot) (c : K) (j i : RowIdx ρ) :
    (Move.num ρ c).eval j i = if j = i then c else 0 := by
  simp only [Move.eval, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- **A cup**: the two new slots carry equal coordinates. -/
theorem Move.eval_cup (l r : List Slot) (s : Slot) (j : RowIdx (l ++ s :: s :: r)) (i : RowIdx (l ++ r)) :
    (Move.cup (K := K) l r s).eval j i =
      if (rowAppend l _ j).1 = (rowAppend l r i).1 ∧ (rowAppend l _ j).2.2.2 = (rowAppend l r i).2 ∧
        (rowAppend l _ j).2.1 = (rowAppend l _ j).2.2.1 then 1 else 0 := by
  simp only [Move.eval, atMiddle, submatrix_apply, onMiddle_apply]
  rw [rowSplit_cast₂ l r s s, rowSplit_cast₀ l r]
  generalize rowAppend l (s :: s :: r) j = J
  generalize rowAppend l r i = I
  obtain ⟨jl, x, y, jr⟩ := J
  obtain ⟨il, ir⟩ := I
  simp only [cupVec]
  split_ifs <;> simp_all

/-- **A cap**: it sums the two closed slots at equal coordinates. -/
theorem Move.eval_cap (l r : List Slot) (s : Slot) (j : RowIdx (l ++ r)) (i : RowIdx (l ++ s :: s :: r)) :
    (Move.cap (K := K) l r s).eval j i =
      if (rowAppend l r j).1 = (rowAppend l _ i).1 ∧ (rowAppend l r j).2 = (rowAppend l _ i).2.2.2 ∧
        (rowAppend l _ i).2.1 = (rowAppend l _ i).2.2.1 then 1 else 0 := by
  simp only [Move.eval, submatrix_apply, transpose_apply, atMiddle, onMiddle_apply]
  rw [rowSplit_cast₂ l r s s, rowSplit_cast₀ l r]
  generalize rowAppend l r j = J
  generalize rowAppend l (s :: s :: r) i = I
  obtain ⟨jl, jr⟩ := J
  obtain ⟨il, x, y, ir⟩ := I
  simp only [cupVec, transpose_apply]
  split_ifs <;> simp_all

/-- **The exchange of two neighbouring slots**, with the sign of their parities. -/
theorem Move.eval_exch (l r : List Slot) (s s' : Slot) (j : RowIdx (l ++ s' :: s :: r))
    (i : RowIdx (l ++ s :: s' :: r)) :
    (Move.exch (K := K) l r s s').eval j i =
      if (rowAppend l _ j).1 = (rowAppend l _ i).1 ∧ (rowAppend l _ j).2.2.2 = (rowAppend l _ i).2.2.2 ∧
        (rowAppend l _ j).2.1 = (rowAppend l _ i).2.2.1 ∧ (rowAppend l _ j).2.2.1 = (rowAppend l _ i).2.1 then
        exchSign s.par s'.par else 0 := by
  simp only [Move.eval, atMiddle, submatrix_apply, onMiddle_apply]
  rw [rowSplit_cast₂ l r s' s, rowSplit_cast₂ l r s s']
  generalize rowAppend l (s' :: s :: r) j = J
  generalize rowAppend l (s :: s' :: r) i = I
  obtain ⟨jl, x, y, jr⟩ := J
  obtain ⟨il, x', y', ir⟩ := I
  simp only [exchMat]
  split_ifs <;> simp_all

/-! ## Composites -/

/-- **The concatenation of two composites of moves.** -/
def Moves.append : {ρ ρ' ρ'' : List Slot} → Moves K ρ ρ' → Moves K ρ' ρ'' → Moves K ρ ρ''
  | _, _, _, .nil _, q => q
  | _, _, _, .cons m ms, q => .cons m (Moves.append ms q)

theorem Moves.eval_append : ∀ {ρ ρ' ρ'' : List Slot} (p : Moves K ρ ρ') (q : Moves K ρ' ρ''),
    (p.append q).eval = q.eval * p.eval
  | _, _, _, .nil _, q => by simp [Moves.append, Moves.eval]
  | _, _, _, .cons m ms, q => by
    simp only [Moves.append, Moves.eval, Moves.eval_append ms q, Matrix.mul_assoc]

theorem Moves.length_append : ∀ {ρ ρ' ρ'' : List Slot} (p : Moves K ρ ρ') (q : Moves K ρ' ρ''),
    (p.append q).length = p.length + q.length
  | _, _, _, .nil _, q => by simp [Moves.append, Moves.length]
  | _, _, _, .cons m ms, q => by
    simp only [Moves.append, Moves.length, Moves.length_append ms q]
    omega

theorem Moves.data_append : ∀ {ρ ρ' ρ'' : List Slot} (p : Moves K ρ ρ') (q : Moves K ρ' ρ''),
    (p.append q).data = p.data ++ q.data
  | _, _, _, .nil _, q => by simp [Moves.append, Moves.data]
  | _, _, _, .cons m ms, q => by
    simp only [Moves.append, Moves.data, Moves.data_append ms q, List.append_assoc]

/-- One move as a composite. -/
def Moves.single {ρ ρ' : List Slot} (m : Move K ρ ρ') : Moves K ρ ρ' := .cons m (.nil ρ')

theorem Moves.eval_single {ρ ρ' : List Slot} (m : Move K ρ ρ') : (Moves.single m).eval = m.eval := by
  simp [Moves.single, Moves.eval]

theorem Moves.length_single {ρ ρ' : List Slot} (m : Move K ρ ρ') : (Moves.single m).length = 1 := rfl

theorem Moves.data_single {ρ ρ' : List Slot} (m : Move K ρ ρ') : (Moves.single m).data = m.data.toList := by
  simp [Moves.single, Moves.data]

/-- **A composite of moves carried along equalities of its rows.** -/
def Moves.castRows {ρ ρ' σ σ' : List Slot} (h : ρ = σ) (h' : ρ' = σ') (p : Moves K ρ ρ') : Moves K σ σ' :=
  h ▸ h' ▸ p

theorem Moves.eval_castRows {ρ ρ' σ σ' : List Slot} (h : ρ = σ) (h' : ρ' = σ') (p : Moves K ρ ρ')
    (j : RowIdx σ') (i : RowIdx σ) :
    (p.castRows h h').eval j i =
      p.eval (Equiv.cast (congrArg RowIdx h'.symm) j) (Equiv.cast (congrArg RowIdx h.symm) i) := by
  subst h h'
  rfl

theorem Moves.length_castRows {ρ ρ' σ σ' : List Slot} (h : ρ = σ) (h' : ρ' = σ') (p : Moves K ρ ρ') :
    (p.castRows h h').length = p.length := by
  subst h h'
  rfl

theorem Moves.data_castRows {ρ ρ' σ σ' : List Slot} (h : ρ = σ) (h' : ρ' = σ') (p : Moves K ρ ρ') :
    (p.castRows h h').data = p.data := by
  subst h h'
  rfl

end SymPlGH.Paper.Section17Slots
