module

public import SymPlGH.Decision.Even.Open.Corners
public import SymPlGH.Decision.Even.Open.Cycles

/-!
# The host trace of a black face of the seed

Lemma 14.21 (the entrance at a fixed colouring: the host traces multiply the inner products of consecutive
rank-one vectors around the black walks, which gives `q^{-|E(G)|/2}` times `H_{xy}` on `L → R` and
`\overline{H_{xy}}` on `R → L`, counted once per
edge). Every corner is a rank-one matrix (`corner_eq_vecMulVec`), so a
product of corners along a list is the rank-one matrix of its two ends times the inner products of the consecutive
corners (`prod_vecMulVec_cons`), and the trace of a product of corners around a cycle is the product of the inner
products of each corner with the next (`trace_cycle`). The inner product of a corner `P_x` with a following corner
`Q_y` is `q^{-1} H_{xy}`, of a corner `Q_y` with a following `P_x` it is `\overline{H_{xy}}` (`cornerPair`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition Matrix
open scoped BigOperators

variable {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)

/-- The column vector of the rank-one corner of the shore `s` at the colour `x`. -/
def cornerU (s : Bool) (x : Fin n) : Fin n → ℂ := if s then (n : ℂ)⁻¹ • H.col x else Pi.single x 1

/-- The row vector of the rank-one corner of the shore `s` at the colour `x`. -/
def cornerV (s : Bool) (x : Fin n) : Fin n → ℂ := if s then star (H.col x) else Pi.single x 1

/-- **A corner is a rank-one matrix.** -/
theorem corner_eq_vecMulVec (s : Bool) (x : Fin n) : corner H s x = vecMulVec (cornerU H s x) (cornerV H s x) := by
  ext a b
  cases s
  · simp only [corner, Bool.false_eq_true, ↓reduceIte, Pc, checkerboardRowProjection_apply, cornerU, cornerV,
      vecMulVec_apply, Pi.single_apply]
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb]
  · simp only [corner, ↓reduceIte, Qc, checkerboardColumnProjection_apply, cornerU, cornerV, vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.star_apply, Fintype.card_fin]
    ring

/-- **The inner product of a corner with the next one**: `q^{-1} H_{xy}` from `P_x` to `Q_y`, `\overline{H_{xy}}`
from `Q_y` to `P_x`. -/
def cornerPair (s : Bool) (x : Fin n) (s' : Bool) (y : Fin n) : ℂ := cornerV H s x ⬝ᵥ cornerU H s' y

/-- The corner pair from the left shore to the right shore is `n⁻¹ H_xy`. -/
theorem cornerPair_LR (x y : Fin n) : cornerPair H false x true y = (n : ℂ)⁻¹ * H x y := by
  simp only [cornerPair, cornerV, cornerU, Bool.false_eq_true, ↓reduceIte]
  rw [single_one_dotProduct]
  simp [Matrix.col_apply]

/-- The corner pair from the right shore to the left shore is `H̄_xy`. -/
theorem cornerPair_RL (y x : Fin n) : cornerPair H true y false x = star (H x y) := by
  simp only [cornerPair, cornerV, cornerU, Bool.false_eq_true, ↓reduceIte]
  rw [dotProduct_single_one]
  simp [Matrix.col_apply]

/-- **A product of rank-one matrices along a list** is the rank-one matrix of its two ends times the inner products of
the consecutive factors. -/
theorem prod_vecMulVec_cons {ι : Type} (u v : ι → Fin n → ℂ) :
    ∀ (a : ι) (l : List ι), ((a :: l).map fun i => vecMulVec (u i) (v i)).prod =
      (((a :: l).zip l).map fun x => v x.1 ⬝ᵥ u x.2).prod •
        vecMulVec (u a) (v ((a :: l).getLast (List.cons_ne_nil a l)))
  | a, [] => by simp
  | a, b :: l => by
      rw [List.map_cons, List.prod_cons, prod_vecMulVec_cons u v b l, Matrix.mul_smul, vecMulVec_mul_vecMulVec,
        vecMulVec_smul, smul_smul]
      simp only [List.zip_cons_cons, List.map_cons, List.prod_cons, List.getLast_cons_cons]
      rw [mul_comm]

/-- The successors along a cycle list are the list rotated by one. -/
theorem IsCycleList.map_succ {D : Type} {p : Equiv.Perm D} {a : D} {l : List D} (h : IsCycleList p (a :: l)) :
    ((a :: l).map fun e => (e, p e)) = (a :: l).zip (l ++ [a]) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_zip]
    congr 1
    have hi : i < (a :: l).length := by simpa using h₁
    rw [h.2.2 i hi]
    by_cases hl : i < l.length
    · rw [List.getElem_append_left hl]
      have : (i + 1) % (a :: l).length = i + 1 := Nat.mod_eq_of_lt (by simp; omega)
      simp only [this, List.getElem_cons_succ]
    · have hi' : i = l.length := by simp at hi; omega
      subst hi'
      simp

/-- **The trace of a product of rank-one matrices around a cycle** is the product of the inner products of each factor
with the next one. -/
theorem trace_cycle {D : Type} {p : Equiv.Perm D} {ds : List D} (h : IsCycleList p ds) (u v : D → Fin n → ℂ) :
    trace ((ds.map fun e => vecMulVec (u e) (v e)).prod) = (ds.map fun e => v e ⬝ᵥ u (p e)).prod := by
  obtain ⟨a, l, rfl⟩ : ∃ a l, ds = a :: l := List.exists_cons_of_ne_nil h.1
  rw [prod_vecMulVec_cons, trace_smul, trace_vecMulVec, smul_eq_mul]
  have e₁ : (a :: l).map (fun e => v e ⬝ᵥ u (p e)) =
      ((a :: l).map fun e => (e, p e)).map fun x => v x.1 ⬝ᵥ u x.2 := by
    simp only [List.map_map, Function.comp_def]
  rw [e₁, h.map_succ]
  have e₂ : ∀ (c a : D) (l : List D),
      (a :: l).zip (l ++ [c]) = (a :: l).zip l ++ [((a :: l).getLast (List.cons_ne_nil a l), c)] := by
    intro c a l
    induction l generalizing a with
    | nil => simp
    | cons b l ih =>
        simp only [List.cons_append, List.zip_cons_cons, List.getLast_cons_cons]
        rw [ih b]
  rw [e₂ a a l, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, dotProduct_comm]

end SymPlGH.Decision.Even.Open
