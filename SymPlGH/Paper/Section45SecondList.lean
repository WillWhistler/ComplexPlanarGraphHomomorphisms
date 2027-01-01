module

public import SymPlGH.Paper.Section16BothWaysClauses
public import SymPlGH.Paper.DualTorsion
public import SymPlGH.Decision.Arithmetic.Torsion
public import SymPlGH.FiniteType.SortedScale

/-!
# Lemma 45.1(c): the list of the matrices `R`

Lemma 45.1(c) of the paper, the list as printed. Let `D` be a twinned Hadamard matrix of the
nonbipartite kind (`OrdLift P`, factor `H` of order `m` with unit diagonal), in the case (2) of
the procedure (its moments at odd degrees vanish). Let `b` be the degree of the field of `D` and
`n'_tor = lcm(1, …, 2bm²)` (`torsionExp (b m²)`). The list has one member for each Hadamard
matrix `R` of order `m` whose entries are `n'_tor`th roots of unity, whose entry in the first row
and column is `1` and whose first row has a sum `S` with `|S|² = m` (`secondList`), namely
`B(x, α) = θ_x² R(a_x, α)` (`memberB`). The check (`PassesSecondList`) is the star–triangle relation of
Lemma 16.4 for the restored dual `(√m / S) R` and that `B` is a twinned Hadamard matrix of the
bipartite kind.

* `card_secondList_le`: the list has at most `n'_tor^{m²}` members.
* `memberB_pow`: with the scalar `1`, the entries of a member are `n'_tor`th roots of unity.
* `secondList_sound`: a member that passes the check is a twinned Hadamard matrix of the
  bipartite kind whose finite type implies that of `D` (Theorem 16.8(b)).
* `secondList_complete`: if `D` has finite type, some member passes the check and has finite
  type (Theorem 16.8(a), Lemma 16.5 and the bound on the order: the quotient of two entries of a
  dual is a quotient of eigenvalues of two matrices of order `m` over the field of `D`, so it
  lies in a field of degree at most `b m²`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.SecondList

open SymPlGH.Paper.StarTriangle SymPlGH.Paper.FiniteTypeBothWays SymPlGH.Decision.Arithmetic
open SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity SymPlGH.FiniteType
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider
open IntermediateField Polynomial
open scoped Matrix BigOperators ComplexConjugate

/-! ### The entries of a dual are eigenvalues of the slices -/

section Eigen

variable {m : ℕ} {H Λ : Matrix (Fin m) (Fin m) ℂ}

/-- The column `conj Λ(·, β)` is an eigenvector of the slice `S_a` for the eigenvalue
`Λ(a, β)`. -/
theorem slice_mulVec (hm : 0 < m) (h : StarTriangleRel H Λ) (a β : Fin m) :
    slice H a *ᵥ (fun a'' => star (Λ a'' β)) = Λ a β • fun a'' => star (Λ a'' β) := by
  have hDD := h.conjTranspose_mul hm
  have orth : ∀ α, ∑ a', Λ a' α * star (Λ a' β) = if β = α then (m : ℂ) else 0 := by
    intro α
    have := congrFun (congrFun hDD β) α
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a' _ => mul_comm _ _
  have hs := rootOrder_ne_zero hm
  have hsq := rootOrder_sq m
  funext a''
  simp only [Matrix.mulVec, dotProduct, slice, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  have step : ∀ a', (rootOrder m)⁻¹ * (H a'' a * H a'' a' * star (H a a')) * star (Λ a' β) =
      (rootOrder m)⁻¹ * (rootOrder m)⁻¹ *
        ∑ α, star (Λ a'' α) * Λ a α * (Λ a' α * star (Λ a' β)) := by
    intro a'
    rw [h.2.2 a a' a'', Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by ring
  rw [Finset.sum_congr rfl fun a' _ => step a', ← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.mul_sum, orth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [← hsq]
  field_simp

/-- `Λ(a, β)` is a root of the characteristic polynomial of the slice `S_a`. -/
theorem charpoly_eval_slice (hm : 0 < m) (h : StarTriangleRel H Λ) (a β : Fin m) :
    (slice H a).charpoly.eval (Λ a β) = 0 := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun a'' => star (Λ a'' β), fun h0 => ?_, ?_⟩
  · have := congrFun h0 β
    have hn := h.1 β β
    simp only [Pi.zero_apply, star_eq_zero] at this
    rw [this, norm_zero] at hn
    exact zero_ne_one hn
  · rw [Matrix.sub_mulVec, slice_mulVec hm h a β]
    ext a''
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

end Eigen

/-! ### The order of the quotient of two entries of a dual -/

section Order

variable {q : ℕ} {P : Presentation q} (L : OrdLift P)

/-- The field of `D` in `ℂ`. -/
def codeField (P : Presentation q) : IntermediateField ℚ ℂ :=
  (P.field.complexEmbedding.toRatAlgHom).fieldRange

theorem finrank_codeField (P : Presentation q) :
    Module.finrank ℚ (codeField P) = P.field.dimension := by
  change Module.finrank ℚ (codeField P).toSubalgebra = _
  rw [codeField, AlgHom.fieldRange_toSubalgebra,
    ← (AlgEquiv.ofInjectiveField (P.field.complexEmbedding.toRatAlgHom)).toLinearEquiv.finrank_eq,
    P.field.coordinates.finrank_eq, Module.finrank_fin_fun]

theorem finiteDimensional_codeField (P : Presentation q) : FiniteDimensional ℚ (codeField P) := by
  have : FiniteDimensional ℚ P.field.K := LinearEquiv.finiteDimensional P.field.coordinates.symm
  have h : FiniteDimensional ℚ (codeField P).toSubalgebra := by
    rw [codeField, AlgHom.fieldRange_toSubalgebra]
    exact LinearEquiv.finiteDimensional
      (AlgEquiv.ofInjectiveField (P.field.complexEmbedding.toRatAlgHom)).toLinearEquiv
  exact h

theorem table_mem_codeField (x y : Fin q) :
    P.field.complexEmbedding (P.interaction.table x y) ∈ codeField P :=
  ⟨P.interaction.table x y, rfl⟩

theorem exists_row_of_class (a : Fin L.order) : ∃ x, L.rowClass x = a := by
  have h := L.row_card a
  have : 0 < Fintype.card {x // L.rowClass x = a} := by rw [h]; exact L.rowSize_pos
  obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
  exact ⟨x, hx⟩

/-- The entries of `√L.order` times a slice lie in the field of `D`. -/
theorem slice_mem_codeField (hdiag : ∀ a, L.core a a = 1) (a a'' a' : Fin L.order) :
    rootOrder L.order * slice L.core a a'' a' ∈ codeField P := by
  obtain ⟨x, hx⟩ := exists_row_of_class L a
  obtain ⟨x', hx'⟩ := exists_row_of_class L a'
  obtain ⟨x'', hx''⟩ := exists_row_of_class L a''
  have hs := rootOrder_ne_zero L.order_pos
  set d := fun u v => P.field.complexEmbedding (P.interaction.table u v)
  have ent : ∀ u v, d u v = L.scale * L.rowPhase u * L.rowPhase v *
      L.core (L.rowClass u) (L.rowClass v) := by
    intro u v
    have := L.entry u v
    rw [← L.phase_eq, ← L.class_eq] at this
    exact this
  have phaseNe : ∀ u, L.rowPhase u ≠ 0 := by
    intro u h0
    obtain ⟨n, hn, hp⟩ := L.rowPhase_torsion u
    rw [h0, zero_pow hn.ne'] at hp
    exact zero_ne_one hp
  have coreNe : ∀ c c', L.core c c' ≠ 0 := by
    intro c c' h0
    have := (triangleDataOfLift L hdiag).entry_unit c c'
    change L.core c c' * star (L.core c c') = 1 at this
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have starInv : star (L.core a a') = (L.core a a')⁻¹ := by
    have := (triangleDataOfLift L hdiag).entry_unit a a'
    change L.core a a' * star (L.core a a') = 1 at this
    exact (eq_inv_of_mul_eq_one_right this)
  have key : rootOrder L.order * slice L.core a a'' a' =
      d x'' x * d x'' x' / (d x x' * d x'' x'') := by
    simp only [slice, Matrix.of_apply, ← mul_assoc, mul_inv_cancel₀ hs, one_mul, ent, hx, hx',
      hx'', hdiag, starInv]
    have := L.scale_ne_zero
    field_simp [phaseNe x, phaseNe x', phaseNe x'', coreNe a a', this]
  rw [key]
  exact (codeField P).div_mem ((codeField P).mul_mem (table_mem_codeField _ _)
    (table_mem_codeField _ _)) ((codeField P).mul_mem (table_mem_codeField _ _)
    (table_mem_codeField _ _))

/-- **The order bound.** For a matrix `Λ` in the star–triangle relation with the factor, every
quotient of two entries of `Λ` that is a root of unity has order dividing
`n'_tor = lcm(1, …, 2bm²)`, `b` the degree of the field of `D`. -/
theorem dual_ratio_pow_torsionExp (hdiag : ∀ a, L.core a a = 1)
    {Λ : Matrix (Fin L.order) (Fin L.order) ℂ} (hΛ : StarTriangleRel L.core Λ)
    (a α a' α' : Fin L.order) (htor : ∃ k, 0 < k ∧ (Λ a α / Λ a' α') ^ k = 1) :
    (Λ a α / Λ a' α') ^ torsionExp (P.field.dimension * L.order ^ 2) = 1 := by
  set K₀ := codeField P
  have hfin : FiniteDimensional ℚ K₀ := finiteDimensional_codeField P
  have hs := rootOrder_ne_zero L.order_pos
  -- `√L.order Λ(c, r)` is a root of the characteristic polynomial of `√L.order S_c`, a matrix over `K₀`
  have root : ∀ c r, IsIntegral K₀ (rootOrder L.order * Λ c r) ∧
      Module.finrank K₀ K₀⟮rootOrder L.order * Λ c r⟯ ≤ L.order := by
    intro c r
    let W : Matrix (Fin L.order) (Fin L.order) K₀ := fun i j =>
      ⟨rootOrder L.order * slice L.core c i j, slice_mem_codeField L hdiag c i j⟩
    have hW : W.map (algebraMap K₀ ℂ) = rootOrder L.order • slice L.core c := by ext i j; rfl
    have hev : (rootOrder L.order • slice L.core c).charpoly.eval (rootOrder L.order * Λ c r) = 0 := by
      rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
      have h0 := charpoly_eval_slice L.order_pos hΛ c r
      rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at h0
      obtain ⟨v, hv, hv0⟩ := h0
      refine ⟨v, hv, ?_⟩
      have e : Matrix.scalar (Fin L.order) (rootOrder L.order * Λ c r) - rootOrder L.order • slice L.core c =
          rootOrder L.order • (Matrix.scalar (Fin L.order) (Λ c r) - slice L.core c) := by
        ext i j
        simp [Matrix.scalar_apply, Matrix.sub_apply, Matrix.diagonal_apply, mul_sub]
      rw [e, Matrix.smul_mulVec, hv0, smul_zero]
    have hp : aeval (rootOrder L.order * Λ c r) W.charpoly = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, ← Matrix.charpoly_map, hW, hev]
    have hmon := Matrix.charpoly_monic W
    have hint : IsIntegral K₀ (rootOrder L.order * Λ c r) := ⟨W.charpoly, hmon, by rwa [← aeval_def]⟩
    refine ⟨hint, ?_⟩
    rw [adjoin.finrank hint]
    calc (minpoly K₀ (rootOrder L.order * Λ c r)).natDegree ≤ W.charpoly.natDegree :=
          natDegree_le_of_dvd (minpoly.dvd K₀ _ hp) hmon.ne_zero
      _ = L.order := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨i1, d1⟩ := root a α
  obtain ⟨i2, d2⟩ := root a' α'
  have := adjoin.finiteDimensional i1
  have := adjoin.finiteDimensional i2
  set μ := rootOrder L.order * Λ a α
  set μ' := rootOrder L.order * Λ a' α'
  set K₂ : IntermediateField K₀ ℂ := K₀⟮μ⟯ ⊔ K₀⟮μ'⟯
  have hK₂ : Module.finrank K₀ K₂ ≤ L.order * L.order := (finrank_sup_le _ _).trans (Nat.mul_le_mul d1 d2)
  have ratio : Λ a α / Λ a' α' = μ / μ' := by
    simp only [μ, μ']; rw [mul_div_mul_left _ _ hs]
  have hmem : μ / μ' ∈ K₂ :=
    K₂.div_mem ((le_sup_left : K₀⟮μ⟯ ≤ K₂) (mem_adjoin_simple_self K₀ μ))
      ((le_sup_right : K₀⟮μ'⟯ ≤ K₂) (mem_adjoin_simple_self K₀ μ'))
  have : FiniteDimensional ℚ K₂ := FiniteDimensional.trans ℚ K₀ K₂
  have : Module.Free K₀ K₂ := Module.Free.of_divisionRing K₀ K₂
  have : Module.Free ℚ K₀ := Module.Free.of_divisionRing ℚ K₀
  have hdim : Module.finrank ℚ K₂ ≤ P.field.dimension * L.order ^ 2 := by
    rw [← Module.finrank_mul_finrank ℚ K₀ K₂, finrank_codeField]
    exact Nat.mul_le_mul le_rfl (hK₂.trans (by rw [sq]))
  let ζ : K₂ := ⟨μ / μ', hmem⟩
  have hζ : IsOfFinOrder ζ := by
    obtain ⟨k, hk, h⟩ := htor
    rw [ratio] at h
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, Subtype.ext (by simpa [ζ] using h)⟩
  have := congrArg Subtype.val (pow_torsionExp_eq_one hdim hζ)
  rw [ratio]
  simpa [ζ] using this

end Order

/-! ### The list, its members and the check -/

section ListDef

open scoped Classical

noncomputable instance fintypeRootsOfUnity (n : ℕ) [NeZero n] : Fintype (rootsOfUnity n ℂ) :=
  Fintype.ofFinite _

/-- **The list of Lemma 45.1(c)**: the Hadamard matrices `R` of order `m` whose entries are
`n`th roots of unity, with `R(0, 0) = 1` and first row sum `S` with `|S|² = m`. -/
def secondList (m n : ℕ) [NeZero m] [NeZero n] : Finset (Matrix (Fin m) (Fin m) ℂ) :=
  ((Finset.univ : Finset (Fin m → Fin m → rootsOfUnity n ℂ)).image
    fun R => Matrix.of fun i j => ((R i j : ℂˣ) : ℂ)).filter fun R =>
      R * Rᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) ∧ R 0 0 = 1 ∧ ‖∑ α, R 0 α‖ ^ 2 = m

theorem mem_secondList {m n : ℕ} [NeZero m] [NeZero n] {R : Matrix (Fin m) (Fin m) ℂ} :
    R ∈ secondList m n ↔ (∀ i j, R i j ^ n = 1) ∧
      R * Rᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) ∧ R 0 0 = 1 ∧ ‖∑ α, R 0 α‖ ^ 2 = m := by
  unfold secondList
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨R', -, rfl⟩, rest⟩
    refine ⟨fun i j => ?_, rest⟩
    have := (mem_rootsOfUnity n (R' i j : ℂˣ)).mp (R' i j).property
    rw [Matrix.of_apply, ← Units.val_pow_eq_pow_val, this, Units.val_one]
  · rintro ⟨roots, rest⟩
    refine ⟨⟨fun i j => ⟨Units.mk0 (R i j) (fun h0 => ?_), ?_⟩, Finset.mem_univ _, ?_⟩, rest⟩
    · have := roots i j
      rw [h0, zero_pow (NeZero.ne n)] at this
      exact zero_ne_one this
    · rw [mem_rootsOfUnity]
      exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, roots i j, Units.val_one])
    · ext i j; rfl

/-- **The list has at most `n^{m²}` members.** -/
theorem card_secondList_le (m n : ℕ) [NeZero m] [NeZero n] :
    (secondList m n).card ≤ n ^ (m ^ 2) := by
  unfold secondList
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity, ← pow_mul, sq]

end ListDef

section Members

variable {q : ℕ} {P : Presentation q} (L : OrdLift P)

instance : NeZero L.order := ⟨L.order_pos.ne'⟩

instance (D : ℕ) : NeZero (torsionExp D) := ⟨(torsionExp_pos D).ne'⟩

/-- The member `B(x, α) = θ_x² R(a_x, α)` of the list for `R`. -/
def memberB (R : Matrix (Fin L.order) (Fin L.order) ℂ) : Fin q → Fin L.order → ℂ :=
  fun x α => L.rowPhase x ^ 2 * R (L.rowClass x) α

/-- The restored dual `(√m / S) R`, `S` the sum of the first row of `R`. -/
def restoredDual (R : Matrix (Fin L.order) (Fin L.order) ℂ) :
    Matrix (Fin L.order) (Fin L.order) ℂ :=
  (rootOrder L.order / ∑ α, R 0 α) • R

/-- **The check**: the star–triangle relation for the restored dual, and `B` a twinned Hadamard
matrix of the bipartite kind. -/
def PassesSecondList (R : Matrix (Fin L.order) (Fin L.order) ℂ) : Prop :=
  StarTriangleRel L.core (restoredDual L R) ∧ Nonempty (PeriodicLift (memberB L R))

/-- A lift of `c D` from a lift of `D`, `c ≠ 0`. -/
def liftOfScaled {l r : ℕ} {E E' : Fin l → Fin r → ℂ} (Q : PeriodicLift E) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x y, E' x y = c * E x y) : PeriodicLift E' :=
  { Q with
    scale := c * Q.scale
    scale_ne_zero := mul_ne_zero hc Q.scale_ne_zero
    entry := fun x y => by rw [h, Q.entry]; ring }

/-- Finite type passes to a nonzero multiple, through any exact presentations. -/
theorem frt_of_scaled {l r : ℕ} {F F' : ExactFieldPresentation} {B : Fin l → Fin r → F.K}
    {B' : Fin l → Fin r → F'.K} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x y, F'.complexEmbedding (B' x y) = c * F.complexEmbedding (B x y))
    (frt : (EdgeProblem.sorted F B).FRT) : (EdgeProblem.sorted F' B').FRT := by
  change SortedFRT (Matrix.of B')
  rw [← sortedFRT_map_iff _ F'.complexEmbedding]
  have e : (Matrix.of B').map F'.complexEmbedding = c • (Matrix.of B).map F.complexEmbedding := by
    ext x y; simp [h]
  rw [e]
  exact sortedFRT_smul _ hc ((sortedFRT_map_iff _ F.complexEmbedding).mpr frt)

theorem rowPhase_torsion' (x : Fin q) : ∃ k, 0 < k ∧ (L.rowPhase x ^ 2) ^ k = 1 := by
  obtain ⟨k, hk, h⟩ := L.rowPhase_torsion x
  exact ⟨k, hk, by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]⟩

/-- **The entries of a member are `n'_tor`th roots of unity** (with the scalar `1`). -/
theorem memberB_pow (hscale : L.scale = 1) (hdiag : ∀ a, L.core a a = 1)
    {R : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hR : R ∈ secondList L.order (torsionExp (P.field.dimension * L.order ^ 2))) (x : Fin q)
    (α : Fin L.order) :
    memberB L R x α ^ torsionExp (P.field.dimension * L.order ^ 2) = 1 := by
  have roots := (mem_secondList.mp hR).1
  have hθ : L.rowPhase x ^ 2 = P.field.complexEmbedding (P.interaction.table x x) := by
    have := L.entry x x
    rw [← L.phase_eq, ← L.class_eq, hdiag, hscale] at this
    rw [this]; ring
  have : FiniteDimensional ℚ (codeField P) := finiteDimensional_codeField P
  let ζ : codeField P := ⟨L.rowPhase x ^ 2, hθ ▸ table_mem_codeField x x⟩
  have hζ : IsOfFinOrder ζ := by
    obtain ⟨k, hk, h⟩ := rowPhase_torsion' L x
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, Subtype.ext (by simpa [ζ] using h)⟩
  have hdim : Module.finrank ℚ (codeField P) ≤ P.field.dimension * L.order ^ 2 := by
    rw [finrank_codeField]
    exact Nat.le_mul_of_pos_right _ (pow_pos L.order_pos 2)
  have h1 := congrArg Subtype.val (pow_torsionExp_eq_one hdim hζ)
  simp only [ζ, SubmonoidClass.mk_pow, OneMemClass.coe_one] at h1
  simp only [memberB, mul_pow, h1, roots, one_mul]

end Members

/-! ### Soundness and completeness -/

section Main

variable {q : ℕ} {P : Presentation q} (L : OrdLift P)

theorem firstRowSum_ne_zero {R : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hS : ‖∑ α, R 0 α‖ ^ 2 = L.order) : ∑ α, R 0 α ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at hS
  have : (0 : ℝ) < L.order := by exact_mod_cast L.order_pos
  nlinarith

/-- **Soundness of the list.** In the case (2) (the moments at odd degrees vanish), a member of
the list that passes the check is a twinned Hadamard matrix of the bipartite kind, and finite
type of it, through any exact presentation, implies finite type of `D`. -/
theorem secondList_sound (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order)
    (hodd : OddMomentsVanish L) {n : ℕ} [NeZero n] {R : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hR : R ∈ secondList L.order n) (pass : PassesSecondList L R) :
    Nonempty (PeriodicLift (memberB L R)) ∧
      ∀ (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K),
        (∀ x α, F.complexEmbedding (B x α) = memberB L R x α) →
        (EdgeProblem.sorted F B).FRT → (EdgeProblem.ordinary P).FRT := by
  obtain ⟨rel, ⟨lift⟩⟩ := pass
  refine ⟨⟨lift⟩, fun F B hB frt => ?_⟩
  obtain ⟨roots, -, -, hS⟩ := mem_secondList.mp hR
  set c : ℂ := rootOrder L.order / ∑ α, R 0 α with hcdef
  have hc : c ≠ 0 := div_ne_zero (rootOrder_ne_zero L.order_pos) (firstRowSum_ne_zero L hS)
  set E : Fin q → Fin L.order → ℂ := fun x α => c * memberB L R x α with hEdef
  have rootAlg : ∀ i j, IsAlgebraic ℚ (R i j) := fun i j =>
    SymPlGH.Evaluation.Parity.isAlgebraic_of_torsion ⟨n, Nat.pos_of_ne_zero (NeZero.ne n), roots i j⟩
  have sqrtAlg : IsAlgebraic ℚ (rootOrder L.order) := by
    refine IsAlgebraic.of_pow two_pos ?_
    rw [rootOrder_sq]; exact isAlgebraic_natCast _
  have cAlg : IsAlgebraic ℚ c := by
    rw [hcdef]
    have : IsAlgebraic ℚ (∑ α, R 0 α) := by
      rw [← mem_algebraicClosure_iff]
      exact (algebraicClosure ℚ ℂ).sum_mem fun α _ => mem_algebraicClosure_iff.mpr (rootAlg 0 α)
    rw [← mem_algebraicClosure_iff] at this ⊢
    exact (algebraicClosure ℚ ℂ).div_mem (mem_algebraicClosure_iff.mpr sqrtAlg) this
  have hEalg : ∀ x α, IsAlgebraic ℚ (E x α) := by
    intro x α
    rw [← mem_algebraicClosure_iff]
    refine (algebraicClosure ℚ ℂ).mul_mem (mem_algebraicClosure_iff.mpr cAlg)
      ((algebraicClosure ℚ ℂ).mul_mem (mem_algebraicClosure_iff.mpr
        (SymPlGH.Evaluation.Parity.isAlgebraic_of_torsion (rowPhase_torsion' L x)))
        (mem_algebraicClosure_iff.mpr (rootAlg _ _)))
  obtain ⟨F', B', hB'⟩ := SymPlGH.Evaluation.Parity.exists_rectPresentation E hEalg
  have read : ∀ x α, F'.complexEmbedding (B' x α) =
      L.rowPhase x ^ 2 * restoredDual L R (L.rowClass x) α := by
    intro x α
    rw [hB']
    simp only [hEdef, memberB, restoredDual, Matrix.smul_apply, smul_eq_mul]
    rw [← hcdef]; ring
  have sheet : (EdgeProblem.sorted F' B').IsSheet :=
    ⟨liftOfScaled lift hc fun x y => by rw [hB']⟩
  have frt' : (EdgeProblem.sorted F' B').FRT :=
    frt_of_scaled hc (fun x y => by rw [hB', hB]) frt
  exact bothWays_b L hdiag h2 hodd rel ⟨F', B', read, sheet, frt'⟩

/-- **Completeness of the list.** If `D` has finite type, some member of the list (with
`n'_tor = lcm(1, …, 2bm²)`) passes the check and has finite type. -/
theorem secondList_complete (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order)
    (frt : (EdgeProblem.ordinary P).FRT) :
    ∃ R ∈ secondList L.order (torsionExp (P.field.dimension * L.order ^ 2)), PassesSecondList L R ∧
      ∃ (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K),
        (∀ x α, F.complexEmbedding (B x α) = memberB L R x α) ∧
        (EdgeProblem.sorted F B).IsSheet ∧ (EdgeProblem.sorted F B).FRT := by
  have T := triangleDataOfLift L hdiag
  obtain ⟨hcomm, hall⟩ := bothWays_a L hdiag h2 frt
  obtain ⟨Λ, hrel⟩ := (starTriangle L.core h2 (triangleDataOfLift L hdiag).symmetric
    (triangleDataOfLift L hdiag).diagonal_one
    (fun a b => norm_of_mul_star ((triangleDataOfLift L hdiag).entry_unit a b))
    (triangleDataOfLift L hdiag).row_hadamard).1.mp hcomm
  have hdual := isDual_of_rel L hdiag hrel
  set l0 := Λ 0 0 with hl0
  have l0norm : ‖l0‖ = 1 := hrel.1 0 0
  have l0ne : l0 ≠ 0 := fun h0 => by rw [h0, norm_zero] at l0norm; exact zero_ne_one l0norm
  have l0inv : l0⁻¹ * star l0⁻¹ = 1 := by
    rw [star_inv₀, ← mul_inv, mul_star_of_norm l0norm, inv_one]
  set R : Matrix (Fin L.order) (Fin L.order) ℂ := l0⁻¹ • Λ with hRdef
  have rowSum : ∑ α, R 0 α = l0⁻¹ * rootOrder L.order := by
    simp only [hRdef, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hdual.2.1 0]
  have restore : restoredDual L R = Λ := by
    unfold restoredDual
    rw [rowSum, hRdef, smul_smul]
    have : rootOrder L.order / (l0⁻¹ * rootOrder L.order) * l0⁻¹ = 1 := by
      field_simp [rootOrder_ne_zero L.order_pos]
    rw [this, one_smul]
  have mem_r : R ∈ secondList L.order (torsionExp (P.field.dimension * L.order ^ 2)) := by
    refine mem_secondList.mpr ⟨fun i j => ?_, ?_, ?_, ?_⟩
    · have e : R i j = Λ i j / Λ 0 0 := by
        simp only [hRdef, Matrix.smul_apply, smul_eq_mul]; rw [div_eq_inv_mul]
      rw [e]
      exact dual_ratio_pow_torsionExp L hdiag hrel i j 0 0
        (dual_ratio_torsion L hdiag h2 frt hdual i j 0 0)
    · rw [hRdef, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hrel.2.1, smul_smul,
        smul_smul, l0inv, one_mul]
    · simp only [hRdef, Matrix.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ l0ne
    · rw [rowSum, norm_mul, norm_inv, l0norm, inv_one, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  obtain ⟨F, B, hB, ⟨lift⟩, frtB⟩ := (hall Λ hrel).1
  have hl : l0⁻¹ ≠ 0 := inv_ne_zero l0ne
  have memberRead : ∀ x α, memberB L R x α = l0⁻¹ * F.complexEmbedding (B x α) := by
    intro x α
    simp only [memberB, hRdef, Matrix.smul_apply, smul_eq_mul, hB]; ring
  have hEalg : ∀ x α, IsAlgebraic ℚ (memberB L R x α) := by
    intro x α
    have roots := (mem_secondList.mp mem_r).1
    rw [← mem_algebraicClosure_iff]
    exact (algebraicClosure ℚ ℂ).mul_mem (mem_algebraicClosure_iff.mpr
        (SymPlGH.Evaluation.Parity.isAlgebraic_of_torsion (rowPhase_torsion' L x)))
        (mem_algebraicClosure_iff.mpr (SymPlGH.Evaluation.Parity.isAlgebraic_of_torsion
          ⟨_, torsionExp_pos _, roots _ _⟩))
  obtain ⟨F', B', hB'⟩ := SymPlGH.Evaluation.Parity.exists_rectPresentation (memberB L R) hEalg
  refine ⟨R, mem_r, ⟨by rw [restore]; exact hrel, ⟨liftOfScaled lift hl memberRead⟩⟩,
    F', B', hB', ⟨liftOfScaled lift hl fun x y => by rw [hB', memberRead]⟩,
    frt_of_scaled hl (fun x y => by rw [hB', memberRead]) frtB⟩

end Main

end SymPlGH.Paper.SecondList
