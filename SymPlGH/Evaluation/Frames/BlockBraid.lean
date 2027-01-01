module

public import SymPlGH.Evaluation.Frames.BlockOpening

/-!
# The crossing of two adjacent code lines of an opened block

See Lemma 13.19 (crossings extend to words by cabling, with the permutation laws; moving `γ_i(d)` from
the left to the right of `Y` by `c_Y` equals passing `d` through `Y` and merging it into that same slot there)
and Lemma 13.25 (exchange of slots: braided commutativity absorbs `T` after
merging. Both orders are needed when interchanging the legs of a block), and Lemma 13.28 (symmetric exchanges).

A crossing `C` of two code lines (input the coordinates `(a, b)` of the lines, output the coordinates
`(b', a')` after the crossing) is *braided with the line merges* (`LineMerges.Braided`) when merging the
crossed lines into two slots gives the merges of the original lines into the exchanged slots:
`Σ C((b', a'), (a, b)) z(a', j) z(b', j') = z(b, j') z(a, j)` (the merged images are braided-commutative
for the code crossings). The merges need not commute: the frame algebra of codes with crossings other than
the literal exchanges is not commutative.

`LineMerges.lineProd_cross`: crossing the adjacent lines `i, i + 1` of a block of lines merged into the
slots `js` is merging the original lines into the slots `js ∘ swap`: the leg value travels with its line.
The slot readers of a code family are braided when their line merges are (`SlotReaders.Braided`), with the
same statements.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix
open scoped BigOperators

namespace SlotReaders

variable {P Q : Type}

/-- The lines after crossing the lines `i.castSucc` and `i.succ`: the crossed points put in place. -/
def crossLines {p : ℕ} (x : Fin (p + 2) → P) (i : Fin (p + 1)) (b' a' : P) : Fin (p + 2) → P :=
  Function.update (Function.update x i.castSucc b') i.succ a'

/-- The tail of a tuple after crossing two lines past the head is the crossed tail. -/
theorem tail_crossLines_succ {p : ℕ} (x : Fin (p + 3) → P) (i : Fin (p + 1)) (b' a' : P) :
    Fin.tail (crossLines x i.succ b' a') = crossLines (Fin.tail x) i b' a' := by
  unfold crossLines
  rw [show (i.succ).castSucc = (i.castSucc).succ from rfl, show ((i.succ).succ : Fin (p + 3)) = (i.succ).succ from rfl,
    Fin.tail_update_succ, Fin.tail_update_succ]

/-- Crossing two lines past the head does not change the head. -/
theorem crossLines_zero_of_succ {p : ℕ} (x : Fin (p + 3) → P) (i : Fin (p + 1)) (b' a' : P) :
    crossLines x i.succ b' a' 0 = x 0 := by
  unfold crossLines
  have h1 : (0 : Fin (p + 3)) ≠ i.succ.succ := (Fin.succ_ne_zero _).symm
  have h2 : (0 : Fin (p + 3)) ≠ i.succ.castSucc := by
    rw [show i.succ.castSucc = i.castSucc.succ from rfl]
    exact (Fin.succ_ne_zero _).symm
  rw [Function.update_of_ne h1, Function.update_of_ne h2]

/-- The tail of a tuple reindexed by a swap past the head is the swapped tail. -/
theorem tail_comp_swap_succ {p : ℕ} (js : Fin (p + 3) → Q) (i : Fin (p + 1)) :
    Fin.tail (js ∘ Equiv.swap (i.succ).castSucc (i.succ).succ) =
      Fin.tail js ∘ Equiv.swap i.castSucc i.succ := by
  funext l
  simp only [Fin.tail, Function.comp]
  congr 1
  rw [show (i.succ).castSucc = (i.castSucc).succ from rfl, Equiv.swap_apply_def, Equiv.swap_apply_def]
  simp only [Fin.succ_inj]
  split_ifs <;> rfl

end SlotReaders

namespace LineMerges

open SlotReaders (crossLines tail_crossLines_succ crossLines_zero_of_succ tail_comp_swap_succ)

variable {k : ℕ} {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  (M : LineMerges k P Q)

/-- **The line merges are braided for the crossing `C`** of two code lines Lemma 13.19: merging the
crossed lines into two slots is merging the original lines into the exchanged slots. -/
def Braided (C : Matrix (P × P) (P × P) ℂ) : Prop :=
  ∀ a b j j', ∑ b', ∑ a', C (b', a') (a, b) • (M.z a' j * M.z b' j') = M.z b j' * M.z a j

/-- The line product over two leading positions factors through the tail of the tail. -/
theorem lineProd_two {p : ℕ} (x : Fin (p + 2) → P) (js : Fin (p + 2) → Q) :
    M.lineProd x js =
      M.lineProd (Fin.tail (Fin.tail x)) (Fin.tail (Fin.tail js)) * (M.z (x 1) (js 1) * M.z (x 0) (js 0)) := by
  rw [M.lineProd_succ, M.lineProd_succ, Matrix.mul_assoc]
  rfl

/-- Crossing the first two lines. -/
theorem lineProd_cross_zero (C : Matrix (P × P) (P × P) ℂ) (hC : M.Braided C) {p : ℕ} (x : Fin (p + 2) → P)
    (js : Fin (p + 2) → Q) :
    ∑ b', ∑ a', C (b', a') (x (0 : Fin (p + 1)).castSucc, x (0 : Fin (p + 1)).succ) •
        M.lineProd (crossLines x 0 b' a') js =
      M.lineProd x (js ∘ Equiv.swap (0 : Fin (p + 1)).castSucc (0 : Fin (p + 1)).succ) := by
  have h01 : ((0 : Fin (p + 1)).succ : Fin (p + 2)) = 1 := rfl
  have h00 : ((0 : Fin (p + 1)).castSucc : Fin (p + 2)) = 0 := rfl
  have tt : ∀ b' a', Fin.tail (Fin.tail (crossLines x 0 b' a')) = Fin.tail (Fin.tail x) := by
    intro b' a'
    funext l
    simp only [Fin.tail, crossLines, h01, h00]
    rw [Function.update_of_ne (by intro e; exact absurd (congrArg Fin.val e) (by simp)),
      Function.update_of_ne (by intro e; exact absurd (congrArg Fin.val e) (by simp))]
  have c0 : ∀ b' a', crossLines x 0 b' a' 0 = b' := by
    intro b' a'
    simp only [crossLines, h01, h00]
    rw [Function.update_of_ne (by intro e; exact absurd (congrArg Fin.val e) (by simp)), Function.update_self]
  have c1 : ∀ b' a', crossLines x 0 b' a' 1 = a' := by
    intro b' a'
    simp only [crossLines, h01, Function.update_self]
  have sw : Fin.tail (Fin.tail (js ∘ Equiv.swap (0 : Fin (p + 1)).castSucc (0 : Fin (p + 1)).succ)) =
      Fin.tail (Fin.tail js) := by
    funext l
    simp only [Fin.tail, Function.comp, h01, h00]
    rw [Equiv.swap_apply_of_ne_of_ne (by intro e; exact absurd (congrArg Fin.val e) (by simp))
      (by intro e; exact absurd (congrArg Fin.val e) (by simp))]
  simp only [M.lineProd_two (crossLines x _ _ _), tt, c0, c1, M.lineProd_two x, sw]
  rw [show (∑ b', ∑ a', C (b', a') (x (0 : Fin (p + 1)).castSucc, x (0 : Fin (p + 1)).succ) •
      (M.lineProd (Fin.tail (Fin.tail x)) (Fin.tail (Fin.tail js)) * (M.z a' (js 1) * M.z b' (js 0)))) =
      M.lineProd (Fin.tail (Fin.tail x)) (Fin.tail (Fin.tail js)) *
        ∑ b', ∑ a', C (b', a') (x 0, x 1) • (M.z a' (js 1) * M.z b' (js 0)) from by
    simp only [Finset.mul_sum, Matrix.mul_smul]; rfl]
  rw [hC (x 0) (x 1) (js 1) (js 0)]
  simp only [Function.comp, h01, h00, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- **Crossing two adjacent lines carries their leg values with them** (Lemma 13.19): for a braided
crossing, `Σ C((b', a'), (x_i, x_{i+1})) lineProd (x with b', a' at i, i + 1) js = lineProd x (js ∘ swap)`. -/
theorem lineProd_cross (C : Matrix (P × P) (P × P) ℂ) (hC : M.Braided C) :
    ∀ {p : ℕ} (i : Fin (p + 1)) (x : Fin (p + 2) → P) (js : Fin (p + 2) → Q),
      ∑ b', ∑ a', C (b', a') (x i.castSucc, x i.succ) • M.lineProd (crossLines x i b' a') js =
        M.lineProd x (js ∘ Equiv.swap i.castSucc i.succ)
  | 0, i, x, js => by
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    exact M.lineProd_cross_zero C hC x js
  | p + 1, i, x, js => by
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact M.lineProd_cross_zero C hC x js
    · have ih := lineProd_cross C hC i' (Fin.tail x) (Fin.tail js)
      have hx : ∀ b' a', M.lineProd (crossLines x i'.succ b' a') js =
          M.lineProd (crossLines (Fin.tail x) i' b' a') (Fin.tail js) * M.z (x 0) (js 0) := by
        intro b' a'
        rw [M.lineProd_succ, tail_crossLines_succ, crossLines_zero_of_succ]
      simp only [hx, ← smul_mul_assoc, ← Finset.sum_mul]
      rw [M.lineProd_succ x, tail_comp_swap_succ]
      have e1 : x (i'.succ).castSucc = Fin.tail x i'.castSucc := rfl
      have e2 : x (i'.succ).succ = Fin.tail x i'.succ := rfl
      have e3 : (js ∘ Equiv.swap (i'.succ).castSucc (i'.succ).succ) 0 = js 0 := by
        simp only [Function.comp]
        rw [Equiv.swap_apply_of_ne_of_ne (by
          rw [show (i'.succ).castSucc = (i'.castSucc).succ from rfl]; exact (Fin.succ_ne_zero _).symm)
          (Fin.succ_ne_zero _).symm]
      rw [e1, e2, ih, e3]

end LineMerges

namespace SlotReaders

variable {k : ℕ} {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  (S : SlotReaders k P Q)

/-- **The slot readers are braided for the crossing `C`** of two code lines Lemma 13.19: merging the
crossed points into two slots is merging the original points into the exchanged slots (their line merges are
braided). -/
abbrev Braided (C : Matrix (P × P) (P × P) ℂ) : Prop :=
  S.toLineMerges.Braided C

/-- The line product over two leading positions factors through the tail of the tail. -/
theorem lineProd_two {p : ℕ} (x : Fin (p + 2) → P) (js : Fin (p + 2) → Q) :
    S.lineProd x js =
      S.lineProd (Fin.tail (Fin.tail x)) (Fin.tail (Fin.tail js)) * (S.z (x 1) (js 1) * S.z (x 0) (js 0)) :=
  S.toLineMerges.lineProd_two x js

/-- Crossing the first two lines. -/
theorem lineProd_cross_zero (C : Matrix (P × P) (P × P) ℂ) (hC : S.Braided C) {p : ℕ} (x : Fin (p + 2) → P)
    (js : Fin (p + 2) → Q) :
    ∑ b', ∑ a', C (b', a') (x (0 : Fin (p + 1)).castSucc, x (0 : Fin (p + 1)).succ) •
        S.lineProd (crossLines x 0 b' a') js =
      S.lineProd x (js ∘ Equiv.swap (0 : Fin (p + 1)).castSucc (0 : Fin (p + 1)).succ) :=
  S.toLineMerges.lineProd_cross_zero C hC x js

/-- **Crossing two adjacent lines carries their leg values with them** (Lemma 13.19): for a braided
crossing, `Σ C((b', a'), (x_i, x_{i+1})) lineProd (x with b', a' at i, i + 1) js = lineProd x (js ∘ swap)`. -/
theorem lineProd_cross (C : Matrix (P × P) (P × P) ℂ) (hC : S.Braided C) {p : ℕ} (i : Fin (p + 1))
    (x : Fin (p + 2) → P) (js : Fin (p + 2) → Q) :
    ∑ b', ∑ a', C (b', a') (x i.castSucc, x i.succ) • S.lineProd (crossLines x i b' a') js =
      S.lineProd x (js ∘ Equiv.swap i.castSucc i.succ) :=
  S.toLineMerges.lineProd_cross C hC i x js

end SlotReaders

end SymPlGH.Evaluation.Frames
