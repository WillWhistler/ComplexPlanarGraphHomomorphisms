module

public import SymPlGH.Paper.Section45SecondList

/-!
# Lemma 45.1(c): the check of the list in exact terms

For a member `R` of the list of Lemma 45.1(c), with first row sum `S`, `|S|² = m`:

* `memberLift`: `B(x, α) = θ_x² R(a_x, α)` is always a twinned Hadamard matrix of the bipartite
  kind (core `R`, row classes `a_x`, row phases `θ_x²`, scalar `1`);
* `passesSecondList_iff`: the check holds if and only if
  `S · H(a'', a) H(a'', a') conj H(a, a') = ∑_α conj R(a'', α) R(a, α) R(a', α)` for all
  `a, a', a''`; the restored scalar `√m / S` has absolute value `1`, so `√m` drops out.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.SecondList

open SymPlGH.Paper.StarTriangle SymPlGH.Paper.FiniteTypeBothWays SymPlGH.Decision.Arithmetic
open SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity SymPlGH.FiniteType
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider
open scoped Matrix BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} (L : OrdLift P)

theorem norm_entry_of_mem {m n : ℕ} [NeZero m] [NeZero n] {R : Matrix (Fin m) (Fin m) ℂ}
    (hR : R ∈ secondList m n) (a α : Fin m) : ‖R a α‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one ((mem_secondList.mp hR).1 a α) (NeZero.ne n)

/-- **The member is a twinned Hadamard matrix of the bipartite kind.** -/
def memberLift {n : ℕ} [NeZero n] {R : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hR : R ∈ secondList L.order n) : PeriodicLift (memberB L R) where
  order := L.order
  order_pos := L.order_pos
  rowClass := L.rowClass
  colClass := id
  rowSize := L.rowSize
  colSize := 1
  rowSize_pos := L.rowSize_pos
  colSize_pos := one_pos
  row_card := L.row_card
  col_card := fun b => by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨b, rfl⟩, fun ⟨y, hy⟩ => Subtype.ext hy⟩
  scale := 1
  scale_ne_zero := one_ne_zero
  rowPhase := fun x => L.rowPhase x ^ 2
  colPhase := fun _ => 1
  core := R
  rowPhase_torsion := rowPhase_torsion' L
  colPhase_torsion := fun _ => ⟨1, one_pos, one_pow 1⟩
  core_torsion := fun a b => ⟨n, Nat.pos_of_ne_zero (NeZero.ne n), (mem_secondList.mp hR).1 a b⟩
  hadamard := (mem_secondList.mp hR).2.1
  entry := fun x α => by simp [memberB]

/-- **The check in exact terms.** For a member `R` of the list, with first row sum `S`, the check
holds if and only if `S · H(a'', a) H(a'', a') conj H(a, a') = ∑_α conj R(a'', α) R(a, α) R(a', α)`
for all classes `a, a', a''`. -/
theorem passesSecondList_iff {n : ℕ} [NeZero n] {R : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hR : R ∈ secondList L.order n) :
    PassesSecondList L R ↔ ∀ a a' a'',
      (∑ α, R 0 α) * (L.core a'' a * L.core a'' a' * star (L.core a a')) =
        ∑ α, star (R a'' α) * R a α * R a' α := by
  obtain ⟨-, had, -, hS⟩ := mem_secondList.mp hR
  set S := ∑ α, R 0 α with hSdef
  have hS0 : S ≠ 0 := firstRowSum_ne_zero L hS
  have hs := rootOrder_ne_zero L.order_pos
  set c := rootOrder L.order / S with hcdef
  have normS : ‖S‖ = Real.sqrt L.order := by
    rw [← Real.sqrt_sq (norm_nonneg S), hS]
  have normc : ‖c‖ = 1 := by
    rw [hcdef, norm_div, normS, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_self]
    exact Real.sqrt_ne_zero'.mpr (by exact_mod_cast L.order_pos)
  have cc : star c * c = 1 := by rw [mul_comm]; exact mul_star_of_norm normc
  have restore : restoredDual L R = c • R := rfl
  have key : ∀ a a' a'', (rootOrder L.order)⁻¹ *
      ∑ α, star ((c • R) a'' α) * (c • R) a α * (c • R) a' α =
      S⁻¹ * ∑ α, star (R a'' α) * R a α * R a' α := by
    intro a a' a''
    have : ∀ α, star ((c • R) a'' α) * (c • R) a α * (c • R) a' α =
        c * (star (R a'' α) * R a α * R a' α) := by
      intro α
      simp only [Matrix.smul_apply, smul_eq_mul, star_mul']
      linear_combination (star (R a'' α) * R a α * R a' α * c) * cc
    rw [Finset.sum_congr rfl fun α _ => this α, ← Finset.mul_sum, ← mul_assoc, hcdef]
    field_simp
  unfold PassesSecondList
  rw [restore]
  constructor
  · rintro ⟨⟨-, -, tri⟩, -⟩ a a' a''
    rw [tri a a' a'', key]
    field_simp
  · intro h
    refine ⟨⟨fun a α => ?_, ?_, fun a a' a'' => ?_⟩, ⟨memberLift L hR⟩⟩
    · rw [Matrix.smul_apply, smul_eq_mul, norm_mul, normc, norm_entry_of_mem hR, one_mul]
    · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, had, smul_smul, smul_smul,
        mul_comm c (star c), cc, one_mul]
    · rw [key, ← h a a' a'']
      field_simp

end SymPlGH.Paper.SecondList
