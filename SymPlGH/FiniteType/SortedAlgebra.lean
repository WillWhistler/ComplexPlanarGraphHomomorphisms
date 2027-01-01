module

public import SymPlGH.FiniteType.SheetAlgebra

/-!
# The sorted phase factorization

Section 6, in sorted mode.

For a sorted sheet `B` with lift `D x y = c β x β' y H (a x) (b y)` the
double table on the colour set `L ⊕ R` has entries
`c ξ_u ξ_v Ĥ (cl u) (cl v)`, with `ξ = β ⊔ β'`, `cl = a ⊔ b` and the
block core `Ĥ = [[0, H], [Hᵀ, 0]]`. Hence a typed boundary value is
`c^{|E|}` times the terminal phases to the mark degrees times a class
tensor of the class labels of the marks (`sorted_phase_factorization`),
both shores at once, and the physical colour of a mark changes inside
its class at the cost of the phase ratio (`sorted_twin`).

Also: the row path through a column vertex (`sorted_rowPath_value`),
the column reading of Lemma 7.9 (`sorted_colRead_value`) and
the conjugate entries (`sorted_doubleTable_conj`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Assembly
open scoped BigOperators Classical

variable {l r : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) {B : Fin l → Fin r → K}
  (P : PeriodicLift fun x y => ι (B x y))

/-- The phase of a colour of either shore. -/
def sPhase (P : PeriodicLift fun x y => ι (B x y)) : Fin l ⊕ Fin r → ℂ :=
  Sum.elim P.rowPhase P.colPhase

/-- The class of a colour of either shore. -/
def sClass (P : PeriodicLift fun x y => ι (B x y)) : Fin l ⊕ Fin r → Fin P.order ⊕ Fin P.order :=
  Sum.map P.rowClass P.colClass

/-- The block core `[[0, H], [Hᵀ, 0]]` on the classes of both shores. -/
def sCore (P : PeriodicLift fun x y => ι (B x y)) :
    Matrix (Fin P.order ⊕ Fin P.order) (Fin P.order ⊕ Fin P.order) ℂ :=
  Matrix.fromBlocks 0 P.core P.core.transpose 0

/-- The shore of a colour is read off its class. -/
theorem shoreOf_eq_of_sClass {u u' : Fin l ⊕ Fin r} (h : sClass ι P u = sClass ι P u') :
    shoreOf u = shoreOf u' := by
  rcases u with x | y <;> rcases u' with x' | y' <;> simp_all [sClass, shoreOf]

/-- The entries of the double table of a sorted sheet. -/
theorem sorted_entry (u v : Fin l ⊕ Fin r) :
    ι (doubleTable (Matrix.of B) u v) = P.scale * sPhase ι P u * sPhase ι P v *
      sCore ι P (sClass ι P u) (sClass ι P v) := by
  rcases u with x | y <;> rcases v with x' | y'
  · simp [doubleTable, sCore, sClass]
  · simp only [doubleTable, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, sPhase, sClass, sCore, Sum.elim_inl,
      Sum.elim_inr, Sum.map_inl, Sum.map_inr]
    exact P.entry x y'
  · simp only [doubleTable, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, sPhase, sClass, sCore, Sum.elim_inl,
      Sum.elim_inr, Sum.map_inl, Sum.map_inr, Matrix.transpose_apply]
    rw [P.entry x' y]
    ring
  · simp [doubleTable, sCore, sClass]

/-- Each sorted phase is a root of unity of the period. -/
theorem sPhase_pow_period (u : Fin l ⊕ Fin r) : sPhase ι P u ^ P.period = 1 := by
  rcases u with x | y
  · exact P.rowPhase_pow_period x
  · exact P.colPhase_pow_period y

/-- The sorted phases are nonzero. -/
theorem sPhase_ne_zero (u : Fin l ⊕ Fin r) : sPhase ι P u ≠ 0 :=
  ne_zero_of_torsion P.period_pos (sPhase_pow_period ι P u)

/-- The class tensor of a typed boundary graph. -/
def sortedClassValue {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2)
    (a : Fin n → Fin P.order ⊕ Fin P.order) : ℂ :=
  ∑ col : V → Fin l ⊕ Fin r, (∏ v, if shoreOf (col v) = sort (.inr v) then (1 : ℂ) else 0) *
    ((∏ v, sPhase ι P (col v) ^ G.degree (.inr v)) *
      ∏ e, sCore ι P (Sum.elim a (sClass ι P ∘ col) (G.src e))
        (Sum.elim a (sClass ι P ∘ col) (G.dst e)))

/-- **Sorted phase factorization** (Lemma 6.1): at fitting pins the
typed value is the class tensor pulled back, times the terminal phases
to the mark degrees and the scalar to the number of edges. -/
theorem sorted_phase_factorization {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2) (x : Fin n → Fin l ⊕ Fin r)
    (fits : ∀ i, shoreOf (x i) = sort (.inl i)) :
    ι (typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B)) shoreOf sort x) =
      P.scale ^ Fintype.card E * (∏ i, sPhase ι P (x i) ^ G.degree (.inl i)) *
        sortedClassValue ι P G sort (sClass ι P ∘ x) := by
  rw [typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits]
  unfold sortedClassValue
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [map_mul, map_prod, map_prod]
  rw [Finset.prod_congr rfl fun e _ => sorted_entry ι P _ _]
  have hdeg := MultiGraph.prod_pow_degree G (fun u => sPhase ι P (Sum.elim x col u))
  rw [Fintype.prod_sum_type] at hdeg
  simp only [Sum.elim_inl, Sum.elim_inr] at hdeg
  have hcl : ∀ u, sClass ι P (Sum.elim x col u) =
      Sum.elim (sClass ι P ∘ x) (sClass ι P ∘ col) u := by
    rintro (i | v) <;> rfl
  simp only [hcl]
  simp only [apply_ite (⇑ι), map_one, map_zero]
  have split : ∀ e, P.scale * sPhase ι P (Sum.elim x col (G.src e)) *
      sPhase ι P (Sum.elim x col (G.dst e)) *
      sCore ι P (Sum.elim (sClass ι P ∘ x) (sClass ι P ∘ col) (G.src e))
        (Sum.elim (sClass ι P ∘ x) (sClass ι P ∘ col) (G.dst e)) =
      P.scale * (sPhase ι P (Sum.elim x col (G.src e)) * sPhase ι P (Sum.elim x col (G.dst e))) *
      sCore ι P (Sum.elim (sClass ι P ∘ x) (sClass ι P ∘ col) (G.src e))
        (Sum.elim (sClass ι P ∘ x) (sClass ι P ∘ col) (G.dst e)) := fun e => by ring
  simp only [split, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← hdeg]
  ring

/-- **Twin covariance, both shores**: the colour of a mark may change
inside its class at the cost of the phase ratio to the mark degree. -/
theorem sorted_twin {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2) (x x' : Fin n → Fin l ⊕ Fin r)
    (hx : ∀ i, sClass ι P (x i) = sClass ι P (x' i)) :
    ι (typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B)) shoreOf sort x) *
        ∏ i, sPhase ι P (x' i) ^ G.degree (.inl i) =
      ι (typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B)) shoreOf sort x') *
        ∏ i, sPhase ι P (x i) ^ G.degree (.inl i) := by
  by_cases fits : ∀ i, shoreOf (x i) = sort (.inl i)
  · have fits' : ∀ i, shoreOf (x' i) = sort (.inl i) := fun i =>
      (shoreOf_eq_of_sClass ι P (hx i)).symm.trans (fits i)
    rw [sorted_phase_factorization ι P G sort x fits,
      sorted_phase_factorization ι P G sort x' fits']
    have : sClass ι P ∘ x = sClass ι P ∘ x' := funext hx
    rw [this]
    ring
  · obtain ⟨i, hi⟩ := not_forall.mp fits
    have hi' : shoreOf (x' i) ≠ sort (.inl i) := by
      rwa [← shoreOf_eq_of_sClass ι P (hx i)]
    rw [typedBoundaryGraphValue_zero_of_wrongPin _ _ _ _ _ i hi,
      typedBoundaryGraphValue_zero_of_wrongPin _ _ _ _ _ i hi']
    simp

/-- The `h`-th power of every entry is the `h`-th power of the scalar. -/
theorem sorted_entry_pow (x : Fin l) (y : Fin r) :
    ι (B x y) ^ P.period = P.scale ^ P.period := by
  rw [P.entry, mul_pow, mul_pow, mul_pow, P.rowPhase_pow_period, P.colPhase_pow_period,
    P.core_pow_period]
  ring

include P in
/-- The entries of a sorted matrix are nonzero. -/
theorem sorted_entry_ne_zero (x : Fin l) (y : Fin r) : ι (B x y) ≠ 0 := by
  intro h
  have := sorted_entry_pow ι P x y
  rw [h, zero_pow P.period_pos.ne'] at this
  exact pow_ne_zero _ P.scale_ne_zero this.symm

/-- The number of colours of a shore is the class size times the order. -/
theorem sorted_card_col : (r : ℂ) = P.colSize * P.order := by
  have := P.sum_colClass (fun _ => (1 : ℂ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  exact this

/-- The number of rows is the row size times the order. -/
theorem sorted_card_row : (l : ℂ) = P.rowSize * P.order := by
  have := P.sum_rowClass (fun _ => (1 : ℂ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  exact this

/-- **The row path through a column vertex**: one edge at `y`, `h-1`
parallel edges at `X`; it identifies row classes with the phases of
its ends (Section 6, Hadamard orthogonality). -/
theorem sorted_rowPath_value (y X : Fin l) :
    ι (∑ z, B y z * B X z ^ (P.period - 1)) =
      P.scale ^ P.period * (r : ℂ) * P.rowPhase y *
        P.rowPhase X ^ (P.period - 1) * if P.rowClass y = P.rowClass X then 1 else 0 := by
  have hp := P.period_pos
  have hstar : ∀ z : ℂ, z ^ P.period = 1 → z ^ (P.period - 1) = star z := fun z hz =>
    (star_eq_pow_pred_of_torsion hp hz).symm
  have hterm : ∀ z, ι (B y z * B X z ^ (P.period - 1)) =
      P.scale ^ P.period * P.rowPhase y * P.rowPhase X ^ (P.period - 1) *
        (P.core (P.rowClass y) (P.colClass z) * star (P.core (P.rowClass X) (P.colClass z))) := by
    intro z
    rw [map_mul, map_pow, P.entry, P.entry, mul_pow, mul_pow, mul_pow,
      hstar _ (P.core_pow_period _ _)]
    have hs : P.scale ^ P.period = P.scale * P.scale ^ (P.period - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hm : P.colPhase z * P.colPhase z ^ (P.period - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hp, P.colPhase_pow_period]
    rw [hs]
    linear_combination (P.scale * P.rowPhase y * P.core (P.rowClass y) (P.colClass z) *
      (P.scale ^ (P.period - 1) * P.rowPhase X ^ (P.period - 1) *
        star (P.core (P.rowClass X) (P.colClass z)))) * hm
  rw [map_sum, Finset.sum_congr rfl fun z _ => hterm z, ← Finset.mul_sum]
  rw [P.sum_colClass (fun b => P.core (P.rowClass y) b * star (P.core (P.rowClass X) b)),
    P.core_orthogonal, nsmul_eq_mul, sorted_card_col ι P]
  split_ifs
  · simp only [mul_one]; ring
  · simp

/-- **The column reading** (Lemma 7.6, injective by column
orthogonality): pairing a column of the edge against the conjugate of
another column, read as `h-1` parallel edges. -/
theorem sorted_colRead_value (Y Y0 : Fin r) :
    ι (∑ x, B x Y0 ^ (P.period - 1) * B x Y) =
      P.scale ^ P.period * (l : ℂ) * P.colPhase Y0 ^ (P.period - 1) * P.colPhase Y *
        if P.colClass Y0 = P.colClass Y then 1 else 0 := by
  have hp := P.period_pos
  have hstar : ∀ z : ℂ, z ^ P.period = 1 → z ^ (P.period - 1) = star z := fun z hz =>
    (star_eq_pow_pred_of_torsion hp hz).symm
  have hterm : ∀ x, ι (B x Y0 ^ (P.period - 1) * B x Y) =
      P.scale ^ P.period * P.colPhase Y0 ^ (P.period - 1) * P.colPhase Y *
        (star (P.core (P.rowClass x) (P.colClass Y0)) * P.core (P.rowClass x) (P.colClass Y)) := by
    intro x
    rw [map_mul, map_pow, P.entry, P.entry, mul_pow, mul_pow, mul_pow,
      hstar _ (P.core_pow_period _ _)]
    have hs : P.scale ^ P.period = P.scale ^ (P.period - 1) * P.scale := by
      rw [← pow_succ]; congr 1; omega
    have hm : P.rowPhase x ^ (P.period - 1) * P.rowPhase x = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hp, P.rowPhase_pow_period]
    rw [hs]
    linear_combination (P.scale ^ (P.period - 1) * P.colPhase Y0 ^ (P.period - 1) *
      star (P.core (P.rowClass x) (P.colClass Y0)) *
      (P.scale * P.colPhase Y * P.core (P.rowClass x) (P.colClass Y))) * hm
  rw [map_sum, Finset.sum_congr rfl fun x _ => hterm x, ← Finset.mul_sum]
  rw [P.sum_rowClass (fun a => star (P.core a (P.colClass Y0)) * P.core a (P.colClass Y)),
    P.core_orthogonal_col, nsmul_eq_mul, sorted_card_row ι P]
  split_ifs
  · simp only [mul_one]; ring
  · simp

/-- Every entry of the double table, read in `ℂ`, has `h-1` copies equal to a fixed multiple of its
conjugate (Lemma 6.2: the conjugate edge is `h-1` parallel edges); zero entries included. -/
theorem sorted_doubleTable_conj (u v : Fin l ⊕ Fin r) :
    ι (doubleTable (Matrix.of B) u v ^ (P.period - 1)) =
      (P.scale ^ (P.period - 1) / star P.scale) * star (ι (doubleTable (Matrix.of B) u v)) := by
  have hp := P.two_le_period
  rw [map_pow, sorted_entry ι P]
  set z := sPhase ι P u * sPhase ι P v * sCore ι P (sClass ι P u) (sClass ι P v) with hz
  have key : z ^ (P.period - 1) = star z := by
    have hcore : sCore ι P (sClass ι P u) (sClass ι P v) = 0 ∨
        sCore ι P (sClass ι P u) (sClass ι P v) ^ P.period = 1 := by
      rcases u with x | y <;> rcases v with x' | y'
      · left; simp [sCore, sClass]
      · right; simp only [sCore, sClass, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₁₂]
        exact P.core_pow_period _ _
      · right; simp only [sCore, sClass, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₂₁,
          Matrix.transpose_apply]
        exact P.core_pow_period _ _
      · left; simp [sCore, sClass]
    rcases hcore with h0 | h1
    · rw [hz, h0, mul_zero, zero_pow (by omega), star_zero]
    · refine (star_eq_pow_pred_of_torsion P.period_pos ?_).symm
      rw [hz, mul_pow, mul_pow, sPhase_pow_period, sPhase_pow_period, h1, one_mul, one_mul]
  have e : P.scale * sPhase ι P u * sPhase ι P v * sCore ι P (sClass ι P u) (sClass ι P v) =
      P.scale * z := by rw [hz]; ring
  rw [e]
  clear_value z
  have hs : star P.scale ≠ 0 := star_ne_zero.mpr P.scale_ne_zero
  rw [mul_pow, key, star_mul, mul_comm (star z), ← mul_assoc, div_mul_cancel₀ _ hs]

end SymPlGH.FiniteType
