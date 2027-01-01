module

public import SymPlGH.Paper.Section14RecordPlusEntryPartialSums

/-!
# Added marks summed out (Lemma 14.37)

Marks may be added to a partial sum of the lifted terms and summed out again: the sum over all values of added marks
at coordinates of the labels is the partial sum without them (`sum_liftSum_append`), since every labelling reads one
value at each coordinate. Where every value of the added marks but one gives the zero partial sum, the partial sum
without them is the partial sum at that value (`liftSum_eq_of_unique`). The marks are pairs of a coordinate and a
value, and only the set of these pairs counts (`agrees_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped BigOperators Kronecker

section Agree

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d)
  (hr : ∀ a, readers a ≤ d)

/-- Marks split along an append of the coordinates. -/
theorem agrees_append_iff {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) {ps qs : List ℕ}
    {y w : List (Fin d)} (hy : y.length = ps.length) :
    Agrees code hr e ℓ (ps ++ qs) (y ++ w) ↔ Agrees code hr e ℓ ps y ∧ Agrees code hr e ℓ qs w := by
  unfold Agrees
  constructor
  · intro h
    have h1 := List.forall₂_take ps.length h
    have h2 := List.forall₂_drop ps.length h
    rw [List.take_left' rfl, List.take_left' hy] at h1
    rw [List.drop_left' rfl, List.drop_left' hy] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact List.rel_append h1 h2

/-- **Only the set of the marks counts**: two lists of marks whose pairs of coordinates and values are permutations
of each other agree with the same labellings. -/
theorem agrees_perm {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) {ps ps' : List ℕ}
    {y y' : List (Fin d)} (hy : y.length = ps.length) (hy' : y'.length = ps'.length)
    (hp : (ps.zip y).Perm (ps'.zip y')) :
    Agrees code hr e ℓ ps y ↔ Agrees code hr e ℓ ps' y' := by
  have key : ∀ (ps : List ℕ) (y : List (Fin d)), y.length = ps.length →
      (Agrees code hr e ℓ ps y ↔ ∀ x ∈ ps.zip y, (Expr.encode code hr e ℓ)[x.1]? = some x.2) := by
    intro ps y hl
    unfold Agrees
    induction ps generalizing y with
    | nil =>
        cases y with
        | nil => simp
        | cons _ _ => simp at hl
    | cons p ps ih =>
        cases y with
        | nil => simp at hl
        | cons t y =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
            simp only [List.forall₂_cons, List.zip_cons_cons, List.forall_mem_cons, ih y hl]
  rw [key ps y hy, key ps' y' hy']
  exact ⟨fun h x hx => h x (hp.mem_iff.mpr hx), fun h x hx => h x (hp.mem_iff.mp hx)⟩

/-- At coordinates of the labels exactly one tuple of values is read by a labelling. -/
theorem agrees_ofFn_unique {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) (qs : List ℕ)
    (hq : ∀ q ∈ qs, q < Expr.arity e) :
    ∃! w : Fin qs.length → Fin d, Agrees code hr e ℓ qs (List.ofFn w) := by
  have hq' : ∀ j : Fin qs.length, qs[j.val] < (Expr.encode code hr e ℓ).length := by
    intro j
    rw [Expr.length_encode]
    exact hq _ (List.getElem_mem _)
  have iff : ∀ w : Fin qs.length → Fin d, Agrees code hr e ℓ qs (List.ofFn w) ↔
      ∀ j : Fin qs.length, (Expr.encode code hr e ℓ)[qs[j.val]]'(hq' j) = w j := by
    intro w
    unfold Agrees
    rw [List.forall₂_iff_get]
    constructor
    · rintro ⟨-, h⟩ j
      have := h j.val j.isLt (by simp)
      simp only [List.get_eq_getElem, List.getElem_ofFn] at this
      rw [List.getElem?_eq_getElem (hq' j)] at this
      exact Option.some.inj this
    · intro h
      refine ⟨by simp, fun i h₁ h₂ => ?_⟩
      have := h ⟨i, h₁⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      rw [List.getElem?_eq_getElem (hq' ⟨i, h₁⟩)]
      exact congrArg some this
  refine ⟨fun j => (Expr.encode code hr e ℓ)[qs[j.val]]'(hq' j), (iff _).mpr fun j => rfl, fun w hw => ?_⟩
  funext j
  exact ((iff w).mp hw j).symm

end Agree

section Sums

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- Partial sums with the same marks up to permutation are equal. -/
theorem liftSum_perm (ρ : H) {u v : List (Fin n)} (e : Expr S u v) {ps ps' : List ℕ} {y y' : List (Fin d)}
    (hy : y.length = ps.length) (hy' : y'.length = ps'.length) (hp : (ps.zip y).Perm (ps'.zip y')) :
    liftSum A dim σ P mat Pi readers Θ code hr ρ e ps y = liftSum A dim σ P mat Pi readers Θ code hr ρ e ps' y' := by
  classical
  unfold liftSum
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [if_congr (agrees_perm code hr e ℓ hy hy' hp) rfl rfl]

/-- **Added marks summed out**: the sum over all values of marks added at coordinates of the labels is the partial
sum without them. -/
theorem sum_liftSum_append (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ps qs : List ℕ) (y : List (Fin d))
    (hy : y.length = ps.length) (hq : ∀ q ∈ qs, q < Expr.arity e) :
    ∑ w : Fin qs.length → Fin d, liftSum A dim σ P mat Pi readers Θ code hr ρ e (ps ++ qs) (y ++ List.ofFn w) =
      liftSum A dim σ P mat Pi readers Θ code hr ρ e ps y := by
  classical
  unfold liftSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [agrees_append_iff code hr e ℓ hy, ite_and]
  by_cases h : Agrees code hr e ℓ ps y
  · simp only [h, ite_true]
    obtain ⟨w₀, hw₀, huniq⟩ := agrees_ofFn_unique code hr e ℓ qs hq
    rw [Finset.sum_eq_single w₀ (fun w _ hw => if_neg fun h' => hw (huniq w h')) (by simp), if_pos hw₀]
  · simp [h]

/-- **A unique contributing value of the added marks**: where every value of the added marks but `w₀` gives the zero
partial sum, the partial sum without them is the partial sum at `w₀`. -/
theorem liftSum_eq_of_unique (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ps qs : List ℕ) (y : List (Fin d))
    (hy : y.length = ps.length) (hq : ∀ q ∈ qs, q < Expr.arity e) (w₀ : Fin qs.length → Fin d)
    (hzero : ∀ w, w ≠ w₀ →
      liftSum A dim σ P mat Pi readers Θ code hr ρ e (ps ++ qs) (y ++ List.ofFn w) = 0) :
    liftSum A dim σ P mat Pi readers Θ code hr ρ e ps y =
      liftSum A dim σ P mat Pi readers Θ code hr ρ e (ps ++ qs) (y ++ List.ofFn w₀) := by
  rw [← sum_liftSum_append A dim σ P mat Pi readers Θ code hr ρ e ps qs y hy hq]
  exact Finset.sum_eq_single w₀ (fun w _ hw => hzero w hw) (by simp)

end Sums

end SymPlGH.Paper.Section14Record
