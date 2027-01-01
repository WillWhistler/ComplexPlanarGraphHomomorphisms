module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedChain

/-!
# The odd roles from letters read off by keys

See Lemma 17.27. The value of a split, a cup, a cap or an edge at strand coordinates is the product of
its letters at positions of the strand lists, the edge times the sign of its crossings (`splitVal_eq_posVal`,
`cupVal_eq_posVal`, `capVal_eq_posVal`, `edgeVal_eq_posVal`), and the
condition and the positions determine the lists (`splitPos_det`, …). A nonzero entry of a program is a nonzero value of
its letters (`splitT_posVal_ne`, …). At fixed tags the nonzero entries of a block of an odd role differ only at the
multiplicity strands of its odd letters, which the carrier letter reads.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## Conditions and positions -/

section Positions

variable {G : Type} [Monoid G] {n sd : ℕ} [NeZero n] [NeZero sd] (crd : G × Fin n ↪ Fin sd)

/-- **The condition of a split at strand coordinates**: the four strands of the output odd letter sit at `g.2.1`, the
two strands of the output `A` at `g.2.2` and the four strands of the input at `g.1`. -/
def SplitCond (g : G × G × G) (ys xs : List (Fin sd)) : Prop :=
  ys = [crd (g.2.1, crdAt crd ys 0), crd (g.2.1, crdAt crd ys 1), crd (g.2.1, crdAt crd ys 2),
      crd (g.2.1, crdAt crd ys 3), crd (g.2.2, crdAt crd ys 4), crd (g.2.2, crdAt crd ys 5)] ∧
    xs = [crd (g.1, crdAt crd xs 0), crd (g.1, crdAt crd xs 1), crd (g.1, crdAt crd xs 2), crd (g.1, crdAt crd xs 3)]

/-- **The positions of the letters of a split** of `X` or of `Xᵛ`: the three letters of the row and the two inner
strands, the column letter from the input to the output `A` and the cup letter joining the column of the output odd
letter with the row of the output `A`. -/
def splitPos : Fin 5 → List (Fin sd) → List (Fin sd) → Fin n × Fin n :=
  ![fun ys xs => (crdAt crd ys 0, crdAt crd xs 0), fun ys xs => (crdAt crd ys 1, crdAt crd xs 1),
    fun ys xs => (crdAt crd ys 2, crdAt crd xs 2), fun ys xs => (crdAt crd ys 5, crdAt crd xs 3),
    fun ys _ => (crdAt crd ys 4, crdAt crd ys 3)]

/-- **The condition of a cup of two odd letters at strand coordinates**: the strands of the first odd letter sit at
`g.2.1`, those of the second at `g.2.2` and those of the input `A` at `g.1`. -/
def CupCond (g : G × G × G) (ys xs : List (Fin sd)) : Prop :=
  ys = [crd (g.2.1, crdAt crd ys 0), crd (g.2.1, crdAt crd ys 1), crd (g.2.1, crdAt crd ys 2),
      crd (g.2.1, crdAt crd ys 3), crd (g.2.2, crdAt crd ys 4), crd (g.2.2, crdAt crd ys 5),
      crd (g.2.2, crdAt crd ys 6), crd (g.2.2, crdAt crd ys 7)] ∧
    xs = [crd (g.1, crdAt crd xs 0), crd (g.1, crdAt crd xs 1)]

/-- **The positions of the letters of a cup of two odd letters**: the row letter and the column letter from the input
`A` to the outer strands, and the three nested cup letters. -/
def cupPos : Fin 5 → List (Fin sd) → List (Fin sd) → Fin n × Fin n :=
  ![fun ys xs => (crdAt crd ys 0, crdAt crd xs 0), fun ys xs => (crdAt crd ys 7, crdAt crd xs 1),
    fun ys _ => (crdAt crd ys 6, crdAt crd ys 1), fun ys _ => (crdAt crd ys 5, crdAt crd ys 2),
    fun ys _ => (crdAt crd ys 4, crdAt crd ys 3)]

/-- **The condition of a cap of two odd letters at strand coordinates**: the output is empty, the strands of the first
odd letter sit at `g.1` and those of the second at `g.2.1`. -/
def CapCond (g : G × G × G) (ys xs : List (Fin sd)) : Prop :=
  ys = [] ∧
    xs = [crd (g.1, crdAt crd xs 0), crd (g.1, crdAt crd xs 1), crd (g.1, crdAt crd xs 2), crd (g.1, crdAt crd xs 3),
      crd (g.2.1, crdAt crd xs 4), crd (g.2.1, crdAt crd xs 5), crd (g.2.1, crdAt crd xs 6),
      crd (g.2.1, crdAt crd xs 7)]

/-- **The positions of the letters of a cap of two odd letters**: the four nested cap letters, from the inside out. -/
def capPos : Fin 4 → List (Fin sd) → List (Fin sd) → Fin n × Fin n :=
  ![fun _ xs => (crdAt crd xs 4, crdAt crd xs 3), fun _ xs => (crdAt crd xs 5, crdAt crd xs 2),
    fun _ xs => (crdAt crd xs 6, crdAt crd xs 1), fun _ xs => (crdAt crd xs 7, crdAt crd xs 0)]

/-- **The condition of an edge at strand coordinates**: the strands of the output sit at `g.2.1` and those of the
input at `g.1`. -/
def EdgeCond (g : G × G × G) (ys xs : List (Fin sd)) : Prop :=
  ys = [crd (g.2.1, crdAt crd ys 0), crd (g.2.1, crdAt crd ys 1), crd (g.2.1, crdAt crd ys 2),
      crd (g.2.1, crdAt crd ys 3)] ∧
    xs = [crd (g.1, crdAt crd xs 0), crd (g.1, crdAt crd xs 1), crd (g.1, crdAt crd xs 2), crd (g.1, crdAt crd xs 3)]

/-- **The positions of the letters of an edge**: the four letters of the strands, the row and the column of the input
exchanged. -/
def edgePos : Fin 4 → List (Fin sd) → List (Fin sd) → Fin n × Fin n :=
  ![fun ys xs => (crdAt crd ys 0, crdAt crd xs 3), fun ys xs => (crdAt crd ys 1, crdAt crd xs 1),
    fun ys xs => (crdAt crd ys 2, crdAt crd xs 2), fun ys xs => (crdAt crd ys 3, crdAt crd xs 0)]

variable [DecidableEq G] {K : Type} [Field K]

omit [Monoid G] [DecidableEq G] in
/-- The value of a split is the value of its letters at their positions. -/
theorem splitVal_eq_posVal (g : G × G × G) (M : Fin 5 → Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd)) :
    splitVal crd g (M 0) (M 1) (M 2) (M 3) (M 4) ys xs = posVal (SplitCond crd g) (splitPos crd) M ys xs := by
  unfold splitVal posVal SplitCond
  split_ifs <;> simp [Fin.prod_univ_five, splitPos]

omit [Monoid G] [DecidableEq G] in
/-- The value of a cup of two odd letters is the value of its letters at their positions. -/
theorem cupVal_eq_posVal (g : G × G × G) (M : Fin 5 → Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd)) :
    cupVal crd g (M 0) (M 1) (M 2) (M 3) (M 4) ys xs = posVal (CupCond crd g) (cupPos crd) M ys xs := by
  unfold cupVal posVal CupCond
  split_ifs <;> simp [Fin.prod_univ_five, cupPos]

omit [Monoid G] [DecidableEq G] in
/-- The value of a cap of two odd letters is the value of its letters at their positions. -/
theorem capVal_eq_posVal (g : G × G × G) (M : Fin 4 → Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd)) :
    capVal crd g (M 0) (M 1) (M 2) (M 3) ys xs = posVal (CapCond crd g) (capPos crd) M ys xs := by
  unfold capVal posVal CapCond
  split_ifs
  · rw [Fin.prod_univ_four]
    simp only [capPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · rfl

omit [Monoid G] [DecidableEq G] in
/-- The value of an edge is the value of its letters at their positions. -/
theorem edgeVal_eq_posVal (g : G × G × G) (M : Fin 4 → Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd)) :
    edgeVal crd g (M 0) (M 1) (M 2) (M 3) ys xs = posVal (EdgeCond crd g) (edgePos crd) M ys xs := by
  unfold edgeVal posVal EdgeCond
  split_ifs <;> simp [Fin.prod_univ_four, edgePos]

omit [Monoid G] [DecidableEq G] in
/-- The condition and the positions of a split determine the strand lists. -/
theorem splitPos_det (g : G × G × G) (ys xs ys' xs' : List (Fin sd)) (h : SplitCond crd g ys xs)
    (h' : SplitCond crd g ys' xs') (hp : ∀ j, splitPos crd j ys xs = splitPos crd j ys' xs') :
    ys = ys' ∧ xs = xs' := by
  obtain ⟨hy, hx⟩ := h
  obtain ⟨hy', hx'⟩ := h'
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  simp only [splitPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq] at h0 h1 h2 h3 h4
  constructor
  · rw [hy, hy', h0.1, h1.1, h2.1, h4.2, h4.1, h3.1]
  · rw [hx, hx', h0.2, h1.2, h2.2, h3.2]

omit [Monoid G] [DecidableEq G] in
/-- The condition and the positions of a cup of two odd letters determine the strand lists. -/
theorem cupPos_det (g : G × G × G) (ys xs ys' xs' : List (Fin sd)) (h : CupCond crd g ys xs)
    (h' : CupCond crd g ys' xs') (hp : ∀ j, cupPos crd j ys xs = cupPos crd j ys' xs') :
    ys = ys' ∧ xs = xs' := by
  obtain ⟨hy, hx⟩ := h
  obtain ⟨hy', hx'⟩ := h'
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  simp only [cupPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq] at h0 h1 h2 h3 h4
  constructor
  · rw [hy, hy', h0.1, h2.2, h3.2, h4.2, h4.1, h3.1, h2.1, h1.1]
  · rw [hx, hx', h0.2, h1.2]

omit [Monoid G] [DecidableEq G] in
/-- The condition and the positions of a cap of two odd letters determine the strand lists. -/
theorem capPos_det (g : G × G × G) (ys xs ys' xs' : List (Fin sd)) (h : CapCond crd g ys xs)
    (h' : CapCond crd g ys' xs') (hp : ∀ j, capPos crd j ys xs = capPos crd j ys' xs') :
    ys = ys' ∧ xs = xs' := by
  obtain ⟨hy, hx⟩ := h
  obtain ⟨hy', hx'⟩ := h'
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  simp only [capPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq] at h0 h1 h2 h3
  refine ⟨hy.trans hy'.symm, ?_⟩
  rw [hx, hx', h3.2, h2.2, h1.2, h0.2, h0.1, h1.1, h2.1, h3.1]

omit [Monoid G] [DecidableEq G] in
/-- The condition and the positions of an edge determine the strand lists. -/
theorem edgePos_det (g : G × G × G) (ys xs ys' xs' : List (Fin sd)) (h : EdgeCond crd g ys xs)
    (h' : EdgeCond crd g ys' xs') (hp : ∀ j, edgePos crd j ys xs = edgePos crd j ys' xs') :
    ys = ys' ∧ xs = xs' := by
  obtain ⟨hy, hx⟩ := h
  obtain ⟨hy', hx'⟩ := h'
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  simp only [edgePos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq] at h0 h1 h2 h3
  constructor
  · rw [hy, hy', h0.1, h1.1, h2.1, h3.1]
  · rw [hx, hx', h3.2, h1.2, h2.2, h0.2]

end Positions

/-! ## Nonzero entries of the programs -/

section Kernels

variable {G : Type} [_root_.Group G] [DecidableEq G] {n sd : ℕ} [NeZero n] [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {K : Type} [Field K] (par : Fin sd → ZMod 2)

omit [_root_.Group G] in
/-- **A nonzero entry of the program of a split** of `X` or of `Xᵛ` is a nonzero value of its letters at their
positions, when one of its words has its length. -/
theorem splitT_posVal_ne (g g₁ g₂ : G) (M : Fin 5 → Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd))
    (hk : kern par ((splitT crd g g₁ g₂ (M 0) (M 1) (M 2) (M 3) (M 4)).map TMove.toMove) ys xs ≠ 0)
    (hlen : ys.length = 6 ∨ xs.length = 4) :
    posVal (SplitCond crd (g, g₁, g₂)) (splitPos crd) M ys xs ≠ 0 := by
  have hP : (splitT crd g g₁ g₂ (M 0) (M 1) (M 2) (M 3) (M 4)).map TMove.toMove =
      [.mat 0 (cfgL crd True g₁ g (M 0)), .mat 1 (cfgL crd True g₁ g (M 1)),
        .mat 2 (cfgL crd True g₁ g (M 2)), .mat 3 (cfgL crd True g₂ g (M 3)),
        .cup 3 (cfgL crd True g₂ g₁ (M 4))] := by
    simp [splitT, TMove.toMove]
  rw [hP] at hk
  have hS := suppIn_cup par (suppIn_mat par (suppIn_mat par (suppIn_mat par (suppIn_mat par
    (suppIn_delta (K := K) xs) 0 (cfgL crd True g₁ g (M 0))) 1 (cfgL crd True g₁ g (M 1))) 2
    (cfgL crd True g₁ g (M 2))) 3 (cfgL crd True g₂ g (M 3))) 3 (cfgL crd True g₂ g₁ (M 4))
  obtain ⟨h5, hE, h4, x₃, hC, -, x₂, hU, -, x₁, hM, -, x₀, hR, hx⟩ := hS ys hk
  rcases ys with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, _ | ⟨y₄, _ | ⟨y₅, rest⟩⟩⟩⟩⟩⟩ <;> simp [eraseTwo] at h5 h4
  simp [eraseTwo, at'] at hE hC hU hM hR hx
  subst hx
  have hrest : rest = [] := by
    rcases hlen with h | h <;> simpa using h
  subst hrest
  obtain ⟨-, j₀, i₀, rfl, rfl, hRm⟩ := exists_of_cfgL_ne crd hR
  obtain ⟨-, j₁, i₁, rfl, rfl, hMm⟩ := exists_of_cfgL_ne crd hM
  obtain ⟨-, j₂, i₂, rfl, rfl, hUm⟩ := exists_of_cfgL_ne crd hU
  obtain ⟨-, j₅, i₃, rfl, rfl, hCm⟩ := exists_of_cfgL_ne crd hC
  obtain ⟨-, j₄, j₃, rfl, rfl, hEm⟩ := exists_of_cfgL_ne crd hE
  refine posVal_ne_zero_iff.2 ⟨by simp [SplitCond, crdAt, crdIdx_crd], fun j => ?_⟩
  fin_cases j
  · simpa [splitPos, crdAt, crdIdx_crd] using hRm
  · simpa [splitPos, crdAt, crdIdx_crd] using hMm
  · simpa [splitPos, crdAt, crdIdx_crd] using hUm
  · simpa [splitPos, crdAt, crdIdx_crd] using hCm
  · simpa [splitPos, crdAt, crdIdx_crd] using hEm

omit [_root_.Group G] in
/-- **A nonzero entry of the program of a cup of two odd letters** is a nonzero value of its letters at their
positions, when one of its words has its length. -/
theorem cupT_posVal_ne (g g₁ g₂ : G) (M : Fin 5 → Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd))
    (hk : kern par ((cupT crd g g₁ g₂ (M 0) (M 1) (M 2) (M 3) (M 4)).map TMove.toMove) ys xs ≠ 0)
    (hlen : ys.length = 8 ∨ xs.length = 2) :
    posVal (CupCond crd (g, g₁, g₂)) (cupPos crd) M ys xs ≠ 0 := by
  simp only [cupT, List.map_cons, List.map_nil, TMove.toMove] at hk
  have hS := suppIn_cup par (suppIn_cup par (suppIn_cup par (suppIn_mat par (suppIn_mat par
    (suppIn_delta (K := K) xs) 0 (cfgL crd True g₁ g (M 0))) 1 (cfgL crd True g₂ g (M 1))) 1
    (cfgL crd True g₂ g₁ (M 2))) 2 (cfgL crd True g₂ g₁ (M 3))) 3
    (cfgL crd True g₂ g₁ (M 4))
  obtain ⟨h7, hEc, h6, hEu, h5, hEm, h1, x₁, hC, -, x₀, hR, hx⟩ := hS ys hk
  rcases ys with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, _ | ⟨y₄, _ | ⟨y₅, _ | ⟨y₆, _ | ⟨y₇, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [eraseTwo] at h7 h6 h5 h1
  simp [eraseTwo, at'] at hEc hEu hEm hC hR hx
  subst hx
  have hrest : rest = [] := by
    rcases hlen with h | h <;> simpa using h
  subst hrest
  obtain ⟨-, j₀, i₀, rfl, rfl, hRm⟩ := exists_of_cfgL_ne crd hR
  obtain ⟨-, j₇, i₁, rfl, rfl, hCm⟩ := exists_of_cfgL_ne crd hC
  obtain ⟨-, j₆, j₁, rfl, rfl, hMm⟩ := exists_of_cfgL_ne crd hEm
  obtain ⟨-, j₅, j₂, rfl, rfl, hUm⟩ := exists_of_cfgL_ne crd hEu
  obtain ⟨-, j₄, j₃, rfl, rfl, hEcm⟩ := exists_of_cfgL_ne crd hEc
  refine posVal_ne_zero_iff.2 ⟨by simp [CupCond, crdAt, crdIdx_crd], fun j => ?_⟩
  fin_cases j
  · simpa [cupPos, crdAt, crdIdx_crd] using hRm
  · simpa [cupPos, crdAt, crdIdx_crd] using hCm
  · simpa [cupPos, crdAt, crdIdx_crd] using hMm
  · simpa [cupPos, crdAt, crdIdx_crd] using hUm
  · simpa [cupPos, crdAt, crdIdx_crd] using hEcm

omit [_root_.Group G] in
/-- **A nonzero entry of the program of a cap of two odd letters** is a nonzero value of its letters at their
positions, when one of its words has its length. -/
theorem capT_posVal_ne (g₁ g₂ h : G) (M : Fin 4 → Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd))
    (hk : kern par ((capT crd g₁ g₂ (M 0) (M 1) (M 2) (M 3)).map TMove.toMove) ys xs ≠ 0)
    (hlen : ys.length = 0 ∨ xs.length = 8) :
    posVal (CapCond crd (g₁, g₂, h)) (capPos crd) M ys xs ≠ 0 := by
  simp only [capT, List.map_cons, List.map_nil, TMove.toMove] at hk
  have hS := suppIn_cap par (suppIn_cap par (suppIn_cap par (suppIn_cap par (suppIn_delta (K := K) xs) 3
    (cfgL crd True g₂ g₁ (M 0))) 2 (cfgL crd True g₂ g₁ (M 1))) 1
    (cfgL crd True g₂ g₁ (M 2))) 0 (cfgL crd True g₂ g₁ (M 3))
  obtain ⟨-, x₀, x₇, hEr, -, x₁, x₆, hEm, -, x₂, x₅, hEu, -, x₃, x₄, hEc, hx⟩ := hS ys hk
  simp [insertTwo] at hx
  subst hx
  have hys : ys = [] := by
    rcases hlen with h | h <;> simpa using h
  subst hys
  obtain ⟨-, i₄, i₃, rfl, rfl, hEcm⟩ := exists_of_cfgL_ne crd hEc
  obtain ⟨-, i₅, i₂, rfl, rfl, hEum⟩ := exists_of_cfgL_ne crd hEu
  obtain ⟨-, i₆, i₁, rfl, rfl, hEmm⟩ := exists_of_cfgL_ne crd hEm
  obtain ⟨-, i₇, i₀, rfl, rfl, hErm⟩ := exists_of_cfgL_ne crd hEr
  refine posVal_ne_zero_iff.2 ⟨by simp [CapCond, crdAt, crdIdx_crd], fun j => ?_⟩
  fin_cases j
  · simpa [capPos, crdAt, crdIdx_crd] using hEcm
  · simpa [capPos, crdAt, crdIdx_crd] using hEum
  · simpa [capPos, crdAt, crdIdx_crd] using hEmm
  · simpa [capPos, crdAt, crdIdx_crd] using hErm

omit [_root_.Group G] in
/-- **A nonzero entry of the program of an edge** is a nonzero value of its letters at their positions, when one of
its words has its length. -/
theorem edgeT_posVal_ne (g g' h : G) (M : Fin 4 → Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd))
    (hk : kern par ((edgeT crd g g' (M 0) (M 1) (M 2) (M 3)).map TMove.toMove) ys xs ≠ 0)
    (hlen : ys.length = 4 ∨ xs.length = 4) :
    posVal (EdgeCond crd (g, g', h)) (edgePos crd) M ys xs ≠ 0 := by
  simp only [edgeT, List.map_cons, List.map_nil, TMove.toMove] at hk
  have hS := suppIn_mat par (suppIn_mat par (suppIn_mat par (suppIn_mat par (suppIn_cross par (suppIn_cross par
    (suppIn_cross par (suppIn_cross par (suppIn_cross par (suppIn_delta (K := K) xs) 0) 1) 2) 1) 0) 0
    (cfgL crd True g' g (M 0))) 1 (cfgL crd True g' g (M 1))) 2 (cfgL crd True g' g (M 2))) 3
    (cfgL crd True g' g (M 3))
  obtain ⟨h3, z₃, hC, -, z₂, hU, -, z₁, hM, -, z₀, hR, -, -, -, -, -, hx⟩ := hS ys hk
  rcases ys with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, rest⟩⟩⟩⟩ <;> simp at h3
  simp [swapAt, at'] at hC hU hM hR hx
  subst hx
  have hrest : rest = [] := by
    rcases hlen with h | h <;> simpa using h
  subst hrest
  obtain ⟨-, j₀, i₃, rfl, rfl, hRm⟩ := exists_of_cfgL_ne crd hR
  obtain ⟨-, j₁, i₁, rfl, rfl, hMm⟩ := exists_of_cfgL_ne crd hM
  obtain ⟨-, j₂, i₂, rfl, rfl, hUm⟩ := exists_of_cfgL_ne crd hU
  obtain ⟨-, j₃, i₀, rfl, rfl, hCm⟩ := exists_of_cfgL_ne crd hC
  refine posVal_ne_zero_iff.2 ⟨by simp [EdgeCond, crdAt, crdIdx_crd], fun j => ?_⟩
  fin_cases j
  · simpa [edgePos, crdAt, crdIdx_crd] using hRm
  · simpa [edgePos, crdAt, crdIdx_crd] using hMm
  · simpa [edgePos, crdAt, crdIdx_crd] using hUm
  · simpa [edgePos, crdAt, crdIdx_crd] using hCm

end Kernels

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
