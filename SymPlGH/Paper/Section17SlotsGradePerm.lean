module

public import SymPlGH.Paper.Section17SlotsCliffordCut
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreNeutralChartBij

/-!
# Lemma 17.21 (i): the bijection of the multiplicity spaces of a part of a grade of the colour wire, in a fibre

Let a regular fibre carry a strand `A` (a letter) with an associative product `m` (the product of three wires), and
matrix-unit vectors `x_{ipq}(c)` of the algebra of grade zero at every face label `c` (`VecUnits`), whose left and
right multiplications are the left and right units on the coordinates of the strand (`MatrixUnitActs`). Let `G_γ` be
the grade readers of the strand, commuting with the units; the part of grade `γ` between `a` and `b` is the range of
`G_γ(a, b)` (`gradePartF`), with the units restricted to it (`gradeUnitsLF`, `gradeUnitsRF`).

* `unitCoef`: the coefficient of `w` at the matrix unit `x_{ipq}(c)`, `⟨x_{i00}, x_{i0p} w x_{iq0}⟩ / ⟨x_{i00}, x_{i00}⟩`;
  `unitCoef_left`, `unitCoef_right`, `unitCoef_unit`, and `eq_sum_unitCoef`: a vector in the span of the units is the
  sum of its coefficients times the units;
* `gradeMu`: the product `pr : P × P' → A_0^a` of the part `P` of grade `γ` between `a` and `b` and the part `P'` of
  grade `γ'` between `b` and `a`, in the coordinates of the units at `a`;
* `gradeSlots`: when the products of the two parts lie in the part of grade zero, which the units span, the units are
  nonzero, and the products reach every unit `x_{j00}` at `a` and at `b`, the two parts with their actions and
  products satisfy the laws of `InvertibleSlots`;
* `gradePart_exists_perm`: **so there is a bijection `ρ` of the blocks with `dim Q_{jj'} = [ρ j = j']`**: a part of a
  grade of the colour wire has no multiplicity slot.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open Module Matrix
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

section Fibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Rg : RegularFibre F J₀} {y : L}
  (m : Rg.Fam (.tensor (.letter y) (.letter y)) (.letter y))

/-- The product of two vectors of the strand, as a bilinear map. -/
def vecProdBil (a b c : J₀) :
    (Rg.Idx (.letter y) a b → ℂ) →ₗ[ℂ] (Rg.Idx (.letter y) b c → ℂ) →ₗ[ℂ] (Rg.Idx (.letter y) a c → ℂ) :=
  LinearMap.mk₂ ℂ (fun u v => Rg.vecProd m u v)
    (fun u u' v => by
      simp only [RegularFibre.vecProd, RegularFibre.relTensorVec_add_left', mulVec_add])
    (fun r u v => by
      simp only [RegularFibre.vecProd, RegularFermionFibre.relTensorVec_smul_left, mulVec_smul])
    (fun u v v' => by
      simp only [RegularFibre.vecProd, RegularFibre.relTensorVec_add_right', mulVec_add])
    (fun r u v => by
      simp only [RegularFibre.vecProd, RegularFermionFibre.relTensorVec_smul_right, mulVec_smul])

theorem vecProdBil_apply (a b c : J₀) (u : Rg.Idx (.letter y) a b → ℂ) (v : Rg.Idx (.letter y) b c → ℂ) :
    vecProdBil m a b c u v = Rg.vecProd m u v := rfl

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  (x : Blk → Fin B → Fin B → ∀ c : J₀, Rg.Idx (.letter y) c c → ℂ)

/-- **The coefficient at the matrix unit `x_{ipq}(c)`**: `⟨x_{i00}, x_{i0p} w x_{iq0}⟩ / ⟨x_{i00}, x_{i00}⟩`. -/
def unitCoef (c : J₀) (i : Blk) (p q : Fin B) : (Rg.Idx (.letter y) c c → ℂ) →ₗ[ℂ] ℂ where
  toFun w := (star (x i 0 0 c) ⬝ᵥ x i 0 0 c)⁻¹ *
    (star (x i 0 0 c) ⬝ᵥ vecProdBil m c c c (vecProdBil m c c c (x i 0 p c) w) (x i q 0 c))
  map_add' w w' := by
    simp only [map_add, LinearMap.add_apply, dotProduct_add, mul_add]
  map_smul' r w := by
    simp only [map_smul, LinearMap.smul_apply, dotProduct_smul, smul_eq_mul, RingHom.id_apply]
    ring

variable {m x}
variable {κ : ∀ a : J₀, Rg.Idx (.tensor (.letter y) (.letter y)) a a → ℂ} {e : ∀ b : J₀, Rg.Idx (.letter y) b b → ℂ}
  (hx : RegularFibre.VecUnits m κ e x)
  (hassoc : ∀ {a b c d : J₀} (u : Rg.Idx (.letter y) a b → ℂ) (v : Rg.Idx (.letter y) b c → ℂ)
    (w : Rg.Idx (.letter y) c d → ℂ), Rg.vecProd m (Rg.vecProd m u v) w = Rg.vecProd m u (Rg.vecProd m v w))

include hx hassoc in
theorem unitCoef_left (c : J₀) (i : Blk) (p q : Fin B) (i' : Blk) (p' r : Fin B) (w : Rg.Idx (.letter y) c c → ℂ) :
    unitCoef m x c i p q (Rg.vecProd m (x i' p' r c) w) = if i = i' ∧ p = p' then unitCoef m x c i r q w else 0 := by
  simp only [unitCoef, LinearMap.coe_mk, AddHom.coe_mk, vecProdBil_apply]
  rw [← hassoc, hx.mul]
  split_ifs with h
  · rfl
  · rw [RegularFibre.vecProd_zero_left, RegularFibre.vecProd_zero_left, dotProduct_zero, mul_zero]

include hx hassoc in
theorem unitCoef_right (c : J₀) (i : Blk) (p q : Fin B) (i' : Blk) (r q' : Fin B) (w : Rg.Idx (.letter y) c c → ℂ) :
    unitCoef m x c i p q (Rg.vecProd m w (x i' r q' c)) = if i = i' ∧ q = q' then unitCoef m x c i p r w else 0 := by
  simp only [unitCoef, LinearMap.coe_mk, AddHom.coe_mk, vecProdBil_apply]
  rw [← hassoc, hassoc _ (x i' r q' c), hx.mul]
  by_cases h : i = i' ∧ q = q'
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
  · rw [ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), ite_eq_right h, RegularFibre.vecProd_zero_right,
      dotProduct_zero, mul_zero]

include hx hassoc in
theorem unitCoef_unit (c : J₀) (i : Blk) (hne : x i 0 0 c ≠ 0) (p q : Fin B) (i' : Blk) (p' q' : Fin B) :
    unitCoef m x c i p q (x i' p' q' c) = if i = i' ∧ p = p' ∧ q = q' then 1 else 0 := by
  simp only [unitCoef, LinearMap.coe_mk, AddHom.coe_mk, vecProdBil_apply]
  rw [hx.mul]
  by_cases h : i = i' ∧ p = p'
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl⟩, hx.mul]
    by_cases hq : q' = q
    · subst hq
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl, rfl⟩]
      have h0 : star (x i 0 0 c) ⬝ᵥ x i 0 0 c ≠ 0 := by
        rw [star_dotProduct_self_eq_normSq]
        exact Complex.ofReal_ne_zero.mpr (sum_normSq_pos hne).ne'
      exact inv_mul_cancel₀ h0
    · rw [ite_eq_right (fun h' => hq h'.2), ite_eq_right (fun h' => hq h'.2.2.symm), dotProduct_zero, mul_zero]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩), RegularFibre.vecProd_zero_left,
      dotProduct_zero, mul_zero]

include hx hassoc in
/-- **A vector in the span of the units is the sum of its coefficients times the units.** -/
theorem eq_sum_unitCoef (c : J₀) (hne : ∀ i, x i 0 0 c ≠ 0) {w : Rg.Idx (.letter y) c c → ℂ}
    (hw : w ∈ Submodule.span ℂ (Set.range fun t : Blk × Fin B × Fin B => x t.1 t.2.1 t.2.2 c)) :
    w = ∑ i, ∑ p, ∑ q, unitCoef m x c i p q w • x i p q c := by
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  have hc : ∀ i p q, unitCoef m x c i p q (∑ t, g t • x t.1 t.2.1 t.2.2 c) = g (i, p, q) := by
    intro i p q
    simp only [map_sum, map_smul, unitCoef_unit hx hassoc c i (hne i), smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (i, p, q)]
    · simp
    · rintro ⟨i', p', q'⟩ _ hne'
      rw [ite_eq_right]
      rintro ⟨rfl, rfl, rfl⟩
      exact hne' rfl
    · simp
  simp only [hc]
  rw [Fintype.sum_prod_type, Fintype.sum_congr _ _ fun i => Fintype.sum_prod_type _]

/-! ## The parts of a grade -/

variable {ML MR : ∀ y : L, Blk → Fin B → Fin B → ∀ l r : J₀, Matrix (Rg.Idx (.letter y) l r) (Rg.Idx (.letter y) l r) ℂ}
  {Γ : Type} (Gr : Γ → ∀ l r : J₀, Matrix (Rg.Idx (.letter y) l r) (Rg.Idx (.letter y) l r) ℂ)

/-- **The part of grade `γ` of the strand between `l` and `r`**: the range of the grade reader `G_γ(l, r)`. -/
def gradePartF (γ : Γ) (l r : J₀) : Submodule ℂ (Rg.Idx (.letter y) l r → ℂ) where
  carrier := {v | Gr γ l r *ᵥ v = v}
  add_mem' {v w} hv hw := by
    simp only [Set.mem_ofPred_eq, mulVec_add] at *
    rw [hv, hw]
  zero_mem' := by simp
  smul_mem' c v hv := by
    simp only [Set.mem_ofPred_eq, mulVec_smul] at *
    rw [hv]

variable {Gr} (h : MatrixUnitActs ML MR y)
  (hGL : ∀ γ i p q l r, Gr γ l r * ML y i p q l r = ML y i p q l r * Gr γ l r)
  (hGR : ∀ γ i p q l r, Gr γ l r * MR y i p q l r = MR y i p q l r * Gr γ l r)

include hGL in
theorem unitL_mem_gradePartF (γ : Γ) (l r : J₀) (s t : Blk × Fin B) (v : Rg.Idx (.letter y) l r → ℂ)
    (hv : v ∈ gradePartF Gr γ l r) : unitL ML y l r s t v ∈ gradePartF Gr γ l r := by
  change Gr γ l r *ᵥ _ = _
  unfold unitL
  split_ifs
  · try simp only [Matrix.toLin'_apply]
    rw [mulVec_mulVec, hGL, ← mulVec_mulVec, show Gr γ l r *ᵥ v = v from hv]
  · simp

include hGR in
theorem unitR_mem_gradePartF (γ : Γ) (l r : J₀) (s t : Blk × Fin B) (v : Rg.Idx (.letter y) l r → ℂ)
    (hv : v ∈ gradePartF Gr γ l r) : unitR MR y l r s t v ∈ gradePartF Gr γ l r := by
  change Gr γ l r *ᵥ _ = _
  unfold unitR
  split_ifs
  · try simp only [Matrix.toLin'_apply]
    rw [mulVec_mulVec, hGR, ← mulVec_mulVec, show Gr γ l r *ᵥ v = v from hv]
  · simp

/-- **The left units on the part of a grade.** -/
def gradeUnitsLF (γ : Γ) (l r : J₀) : Units (gradePartF Gr γ l r) (Prod.fst : Blk × Fin B → Blk) where
  E s t := (unitL ML y l r s t).restrict fun v hv => unitL_mem_gradePartF hGL γ l r s t v hv
  mul s t s' t' v := Subtype.ext (by
    change unitL ML y l r s t (unitL ML y l r s' t' v) = _
    rw [unitL_mul l r h]
    split_ifs <;> rfl)
  off s t hst := LinearMap.ext fun v => Subtype.ext (by
    change unitL ML y l r s t v = (0 : Rg.Idx (.letter y) l r → ℂ)
    rw [unitL_off l r hst, LinearMap.zero_apply])
  sum v := Subtype.ext (by
    rw [Submodule.coe_sum]
    exact unitL_sum l r h v)

/-- **The right units on the part of a grade.** -/
def gradeUnitsRF (γ : Γ) (l r : J₀) : Units (gradePartF Gr γ l r) (Prod.fst : Blk × Fin B → Blk) where
  E s t := (unitR MR y l r s t).restrict fun v hv => unitR_mem_gradePartF hGR γ l r s t v hv
  mul s t s' t' v := Subtype.ext (by
    change unitR MR y l r s t (unitR MR y l r s' t' v) = _
    rw [unitR_mul l r h]
    split_ifs <;> rfl)
  off s t hst := LinearMap.ext fun v => Subtype.ext (by
    change unitR MR y l r s t v = (0 : Rg.Idx (.letter y) l r → ℂ)
    rw [unitR_off l r hst, LinearMap.zero_apply])
  sum v := Subtype.ext (by
    rw [Submodule.coe_sum]
    exact unitR_sum l r h v)

theorem gradeUnitsF_comm (γ : Γ) (l r : J₀) (s t s' t' : Blk × Fin B) (v : gradePartF Gr γ l r) :
    (gradeUnitsLF h hGL γ l r).E s t ((gradeUnitsRF h hGR γ l r).E s' t' v) =
      (gradeUnitsRF h hGR γ l r).E s' t' ((gradeUnitsLF h hGL γ l r).E s t v) :=
  Subtype.ext (unitL_unitR_comm l r h s t s' t' v)

/-! ## The products of two parts in the coordinates of the units -/

/-- An entry of a matrix unit times a matrix. -/
theorem single_one_mul_apply {ι : Type} [Fintype ι] [DecidableEq ι] (s t : ι) (M : Matrix ι ι ℂ) (u v : ι) :
    (single s t (1 : ℂ) * M) u v = if u = s then M t v else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single t]
  · rw [single_apply]
    by_cases h : u = s
    · subst h
      simp
    · rw [ite_eq_right (fun h' => h h'.1.symm), ite_eq_right h, zero_mul]
  · intro k _ hk
    rw [single_apply, ite_eq_right (fun h' => hk h'.2.symm), zero_mul]
  · simp

/-- An entry of a matrix times a matrix unit. -/
theorem mul_single_one_apply {ι : Type} [Fintype ι] [DecidableEq ι] (t s : ι) (M : Matrix ι ι ℂ) (u v : ι) :
    (M * single t s (1 : ℂ)) u v = if v = s then M u t else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single t]
  · rw [single_apply]
    by_cases h : v = s
    · subst h
      simp
    · rw [ite_eq_right (fun h' => h h'.2.symm), ite_eq_right h, mul_zero]
  · intro k _ hk
    rw [single_apply, ite_eq_right (fun h' => hk h'.1.symm), mul_zero]
  · simp

variable (m x) in
/-- **The product of the parts of grades `γ` between `l` and `r` and `γ'` between `r` and `l`, in the coordinates of
the units at `l`**: block-diagonal matrices, the entry at `((i,p),(i,q))` the coefficient of `ξ ζ` at `x_{ipq}(l)`. -/
def gradeMu (γ γ' : Γ) (l r : J₀) :
    gradePartF Gr γ l r →ₗ[ℂ] gradePartF Gr γ' r l →ₗ[ℂ] Matrix (Blk × Fin B) (Blk × Fin B) ℂ :=
  LinearMap.mk₂ ℂ (fun ξ ζ => Matrix.of fun s t =>
      if s.1 = t.1 then unitCoef m x l s.1 s.2 t.2 (vecProdBil m l r l ξ.1 ζ.1) else 0)
    (fun ξ ξ' ζ => by
      ext s t
      simp only [Submodule.coe_add, map_add, LinearMap.add_apply, Matrix.of_apply, Matrix.add_apply]
      split_ifs <;> simp)
    (fun c ξ ζ => by
      ext s t
      simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul]
      split_ifs <;> simp)
    (fun ξ ζ ζ' => by
      ext s t
      simp only [Submodule.coe_add, map_add, Matrix.of_apply, Matrix.add_apply]
      split_ifs <;> simp)
    (fun c ξ ζ => by
      ext s t
      simp only [Submodule.coe_smul, map_smul, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp)

theorem gradeMu_apply (γ γ' : Γ) (l r : J₀) (ξ : gradePartF Gr γ l r) (ζ : gradePartF Gr γ' r l)
    (s t : Blk × Fin B) :
    gradeMu m x γ γ' l r ξ ζ s t =
      if s.1 = t.1 then unitCoef m x l s.1 s.2 t.2 (Rg.vecProd m ξ.1 ζ.1) else 0 := rfl

variable (hML : ∀ i p q l r (v : Rg.Idx (.letter y) l r → ℂ), ML y i p q l r *ᵥ v = Rg.vecProd m (x i p q l) v)
  (hMR : ∀ i p q l r (v : Rg.Idx (.letter y) l r → ℂ), MR y i p q l r *ᵥ v = Rg.vecProd m v (x i p q r))

include hML in
theorem unitL_eq_vecProd (l r : J₀) (s t : Blk × Fin B) (hst : s.1 = t.1) (v : Rg.Idx (.letter y) l r → ℂ) :
    unitL ML y l r s t v = Rg.vecProd m (x s.1 s.2 t.2 l) v := by
  unfold unitL
  rw [ite_eq_left hst, Matrix.toLin'_apply, hML]

include hMR in
theorem unitR_eq_vecProd (l r : J₀) (s t : Blk × Fin B) (hst : s.1 = t.1) (v : Rg.Idx (.letter y) l r → ℂ) :
    unitR MR y l r s t v = Rg.vecProd m v (x s.1 t.2 s.2 r) := by
  unfold unitR
  rw [ite_eq_left hst, Matrix.toLin'_apply, hMR]

include hx hassoc hML in
theorem gradeMu_L (γ γ' : Γ) (l r : J₀) (s t : Blk × Fin B) (hst : s.1 = t.1) (ξ : gradePartF Gr γ l r)
    (ζ : gradePartF Gr γ' r l) :
    gradeMu m x γ γ' l r ((gradeUnitsLF h hGL γ l r).E s t ξ) ζ = single s t 1 * gradeMu m x γ γ' l r ξ ζ := by
  ext u v
  rw [gradeMu_apply]
  change (if u.1 = v.1 then unitCoef m x l u.1 u.2 v.2 (Rg.vecProd m (unitL ML y l r s t ξ) ζ.1) else 0) = _
  rw [unitL_eq_vecProd hML l r s t hst, hassoc, single_one_mul_apply, gradeMu_apply]
  by_cases huv : u.1 = v.1
  · rw [ite_eq_left huv, unitCoef_left hx hassoc]
    by_cases hus : u = s
    · subst hus
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, ite_eq_left (hst.symm.trans huv), hst]
    · rw [ite_eq_right (fun h' => hus (Prod.ext h'.1 h'.2)), ite_eq_right hus]
  · rw [ite_eq_right huv]
    by_cases hus : u = s
    · subst hus
      rw [ite_eq_left rfl, ite_eq_right (fun h' => huv (hst.trans h'))]
    · rw [ite_eq_right hus]

include hx hassoc hMR in
theorem gradeMu_R (γ γ' : Γ) (l r : J₀) (s t : Blk × Fin B) (hst : s.1 = t.1) (ξ : gradePartF Gr γ l r)
    (ζ : gradePartF Gr γ' r l) :
    gradeMu m x γ γ' l r ξ ((gradeUnitsRF h hGR γ' r l).E s t ζ) = gradeMu m x γ γ' l r ξ ζ * single t s 1 := by
  ext u v
  rw [gradeMu_apply]
  change (if u.1 = v.1 then unitCoef m x l u.1 u.2 v.2 (Rg.vecProd m ξ (unitR MR y r l s t ζ)) else 0) = _
  rw [unitR_eq_vecProd hMR r l s t hst, ← hassoc, mul_single_one_apply, gradeMu_apply]
  by_cases huv : u.1 = v.1
  · rw [ite_eq_left huv, unitCoef_right hx hassoc]
    by_cases hvs : v = s
    · subst hvs
      rw [ite_eq_left ⟨huv, rfl⟩, ite_eq_left rfl, ite_eq_left (huv.trans hst)]
    · rw [ite_eq_right (fun h' => hvs (Prod.ext (huv.symm.trans h'.1) h'.2)), ite_eq_right hvs]
  · rw [ite_eq_right huv]
    by_cases hvs : v = s
    · subst hvs
      rw [ite_eq_left rfl, ite_eq_right (fun h' => huv (h'.trans hst.symm))]
    · rw [ite_eq_right hvs]

include hassoc hML hMR in
theorem gradeMu_bal (γ γ' : Γ) (l r : J₀) (s t : Blk × Fin B) (ξ : gradePartF Gr γ l r) (ζ : gradePartF Gr γ' r l) :
    gradeMu m x γ γ' l r ((gradeUnitsRF h hGR γ l r).E s t ξ) ζ =
      gradeMu m x γ γ' l r ξ ((gradeUnitsLF h hGL γ' r l).E t s ζ) := by
  by_cases hst : s.1 = t.1
  · ext u v
    rw [gradeMu_apply, gradeMu_apply]
    change (if u.1 = v.1 then unitCoef m x l u.1 u.2 v.2 (Rg.vecProd m (unitR MR y l r s t ξ) ζ.1) else 0) =
      (if u.1 = v.1 then unitCoef m x l u.1 u.2 v.2 (Rg.vecProd m ξ (unitL ML y r l t s ζ)) else 0)
    rw [unitR_eq_vecProd hMR l r s t hst, unitL_eq_vecProd hML r l t s hst.symm, hassoc, hst]
  · have h1 : (gradeUnitsRF h hGR γ l r).E s t ξ = 0 := by
      rw [(gradeUnitsRF h hGR γ l r).off s t hst, LinearMap.zero_apply]
    have h2 : (gradeUnitsLF h hGL γ' r l).E t s ζ = 0 := by
      rw [(gradeUnitsLF h hGL γ' r l).off t s (Ne.symm hst), LinearMap.zero_apply]
    rw [h1, h2, map_zero, map_zero, LinearMap.zero_apply]

theorem gradeMu_blk (γ γ' : Γ) (l r : J₀) (ξ : gradePartF Gr γ l r) (ζ : gradePartF Gr γ' r l)
    (s t : Blk × Fin B) (hst : s.1 ≠ t.1) : gradeMu m x γ γ' l r ξ ζ s t = 0 := by
  rw [gradeMu_apply, ite_eq_right hst]

include hx hassoc in
theorem gradeMu_surj (γ γ' : Γ) (l r : J₀) (hne : ∀ i, x i 0 0 l ≠ 0) (j : Blk)
    (hj : x j 0 0 l ∈ Submodule.span ℂ {w | ∃ (ξ : gradePartF Gr γ l r) (ζ : gradePartF Gr γ' r l),
      w = Rg.vecProd m ξ.1 ζ.1}) :
    ∃ (n : ℕ) (ξ : Fin n → gradePartF Gr γ l r) (ζ : Fin n → gradePartF Gr γ' r l),
      ∑ k, gradeMu m x γ γ' l r (ξ k) (ζ k) = single (blkBase j) (blkBase j) 1 := by
  obtain ⟨n, f, g, hfg⟩ := (Submodule.mem_span_set').mp hj
  choose ξ ζ hξζ using fun k => (g k).2
  refine ⟨n, fun k => f k • ξ k, ζ, ?_⟩
  ext u v
  simp only [Matrix.sum_apply, map_smul, LinearMap.smul_apply, Matrix.smul_apply, gradeMu_apply, smul_eq_mul]
  have e : ∀ k, (if u.1 = v.1 then unitCoef m x l u.1 u.2 v.2 (Rg.vecProd m (ξ k).1 (ζ k).1) else 0) =
      if u.1 = v.1 then unitCoef m x l u.1 u.2 v.2 (g k) else 0 := fun k => by rw [← hξζ k]
  simp only [e, mul_ite, mul_zero]
  by_cases huv : u.1 = v.1
  · simp only [ite_eq_left huv]
    rw [show (∑ k, f k * unitCoef m x l u.1 u.2 v.2 (g k)) = unitCoef m x l u.1 u.2 v.2 (∑ k, f k • (g k : _ → ℂ))
      by simp only [map_sum, map_smul, smul_eq_mul], hfg, unitCoef_unit hx hassoc l u.1 (hne u.1)]
    rw [single_apply]
    by_cases hc : u.1 = j ∧ u.2 = 0 ∧ v.2 = 0
    · rw [ite_eq_left hc, ite_eq_left]
      exact ⟨Prod.ext hc.1.symm hc.2.1.symm, Prod.ext (huv ▸ hc.1).symm hc.2.2.symm⟩
    · rw [ite_eq_right hc, ite_eq_right]
      rintro ⟨e1, e2⟩
      exact hc ⟨(congrArg Prod.fst e1).symm, (congrArg Prod.snd e1).symm, (congrArg Prod.snd e2).symm⟩
  · simp only [ite_eq_right huv, Finset.sum_const_zero]
    rw [single_apply, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact huv rfl

/-! ## The laws of `InvertibleSlots` -/

/-- Sums over pairs of indices of one block are sums over the block and two indices. -/
theorem sum_blockPairs_ite {N : Type*} [AddCommMonoid N] (f : Blk → Fin B → Fin B → N) :
    (∑ s : Blk × Fin B, ∑ t : Blk × Fin B, if s.1 = t.1 then f s.1 s.2 t.2 else 0) =
      ∑ i, ∑ p, ∑ q, f i p q := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi
    exact Finset.sum_eq_zero fun q _ => by simp [Ne.symm hi]
  · simp

include hx hassoc hML hMR in
theorem gradeMu_assoc (γ γ' : Γ) (l r : J₀) (hnel : ∀ i, x i 0 0 l ≠ 0) (hner : ∀ i, x i 0 0 r ≠ 0)
    (hspl : ∀ (ξ : gradePartF Gr γ l r) (ζ : gradePartF Gr γ' r l), Rg.vecProd m ξ.1 ζ.1 ∈
      Submodule.span ℂ (Set.range fun t : Blk × Fin B × Fin B => x t.1 t.2.1 t.2.2 l))
    (hspr : ∀ (ζ : gradePartF Gr γ' r l) (ξ : gradePartF Gr γ l r), Rg.vecProd m ζ.1 ξ.1 ∈
      Submodule.span ℂ (Set.range fun t : Blk × Fin B × Fin B => x t.1 t.2.1 t.2.2 r))
    (ξ : gradePartF Gr γ l r) (ζ : gradePartF Gr γ' r l) (ξ' : gradePartF Gr γ l r) :
    ∑ s, ∑ t, gradeMu m x γ γ' l r ξ ζ s t • (gradeUnitsLF h hGL γ l r).E s t ξ' =
      ∑ s, ∑ t, gradeMu m x γ' γ r l ζ ξ' s t • (gradeUnitsRF h hGR γ l r).E t s ξ := by
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  have hL : ∀ s t : Blk × Fin B, (gradeMu m x γ γ' l r ξ ζ s t • ((gradeUnitsLF h hGL γ l r).E s t ξ' :
      Rg.Idx (.letter y) l r → ℂ)) = if s.1 = t.1 then unitCoef m x l s.1 s.2 t.2 (Rg.vecProd m ξ.1 ζ.1) •
        Rg.vecProd m (x s.1 s.2 t.2 l) ξ'.1 else 0 := by
    intro s t
    rw [gradeMu_apply]
    split_ifs with hst
    · change _ • unitL ML y l r s t ξ' = _
      rw [unitL_eq_vecProd hML l r s t hst]
    · rw [zero_smul]
  have hR : ∀ s t : Blk × Fin B, (gradeMu m x γ' γ r l ζ ξ' s t • ((gradeUnitsRF h hGR γ l r).E t s ξ :
      Rg.Idx (.letter y) l r → ℂ)) = if s.1 = t.1 then unitCoef m x r s.1 s.2 t.2 (Rg.vecProd m ζ.1 ξ'.1) •
        Rg.vecProd m ξ.1 (x s.1 s.2 t.2 r) else 0 := by
    intro s t
    rw [gradeMu_apply]
    split_ifs with hst
    · change _ • unitR MR y l r t s ξ = _
      rw [unitR_eq_vecProd hMR l r t s hst.symm, hst]
    · rw [zero_smul]
  simp only [hL, hR]
  rw [sum_blockPairs_ite (fun i p q => unitCoef m x l i p q (Rg.vecProd m ξ.1 ζ.1) •
      Rg.vecProd m (x i p q l) ξ'.1),
    sum_blockPairs_ite (fun i p q => unitCoef m x r i p q (Rg.vecProd m ζ.1 ξ'.1) •
      Rg.vecProd m ξ.1 (x i p q r))]
  have eL : (∑ i, ∑ p, ∑ q, unitCoef m x l i p q (Rg.vecProd m ξ.1 ζ.1) •
      Rg.vecProd m (x i p q l) ξ'.1) = Rg.vecProd m (Rg.vecProd m ξ.1 ζ.1) ξ'.1 := by
    conv_rhs => rw [eq_sum_unitCoef hx hassoc l hnel (hspl ξ ζ)]
    simp only [← vecProdBil_apply m, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have eR : (∑ i, ∑ p, ∑ q, unitCoef m x r i p q (Rg.vecProd m ζ.1 ξ'.1) •
      Rg.vecProd m ξ.1 (x i p q r)) = Rg.vecProd m ξ.1 (Rg.vecProd m ζ.1 ξ'.1) := by
    conv_rhs => rw [eq_sum_unitCoef hx hassoc r hner (hspr ζ ξ')]
    simp only [← vecProdBil_apply m, map_sum, map_smul]
  rw [eL, eR, hassoc]

include hx hassoc hML hMR in
/-- **The two parts of grades `γ` between `l` and `r` and `γ'` between `r` and `l` satisfy the laws of
`InvertibleSlots`**, when the units are nonzero at `l` and `r`, the products of the two parts lie in the span of the
units, and they reach the units `x_{j00}` at `l` and at `r`. -/
def gradeSlots (γ γ' : Γ) (l r : J₀) (hnel : ∀ i, x i 0 0 l ≠ 0) (hner : ∀ i, x i 0 0 r ≠ 0)
    (hspl : ∀ (ξ : gradePartF Gr γ l r) (ζ : gradePartF Gr γ' r l), Rg.vecProd m ξ.1 ζ.1 ∈
      Submodule.span ℂ (Set.range fun t : Blk × Fin B × Fin B => x t.1 t.2.1 t.2.2 l))
    (hspr : ∀ (ζ : gradePartF Gr γ' r l) (ξ : gradePartF Gr γ l r), Rg.vecProd m ζ.1 ξ.1 ∈
      Submodule.span ℂ (Set.range fun t : Blk × Fin B × Fin B => x t.1 t.2.1 t.2.2 r))
    (hsl : ∀ j, x j 0 0 l ∈ Submodule.span ℂ {w | ∃ (ξ : gradePartF Gr γ l r) (ζ : gradePartF Gr γ' r l),
      w = Rg.vecProd m ξ.1 ζ.1})
    (hsr : ∀ j, x j 0 0 r ∈ Submodule.span ℂ {w | ∃ (ζ : gradePartF Gr γ' r l) (ξ : gradePartF Gr γ l r),
      w = Rg.vecProd m ζ.1 ξ.1}) :
    InvertibleSlots blkBase blkBase (gradeUnitsLF h hGL γ l r) (gradeUnitsRF h hGR γ l r)
      (gradeUnitsLF h hGL γ' r l) (gradeUnitsRF h hGR γ' r l) where
  base_blk _ := rfl
  base_blk' _ := rfl
  comm := gradeUnitsF_comm h hGL hGR γ l r
  comm' := gradeUnitsF_comm h hGL hGR γ' r l
  μ := gradeMu m x γ γ' l r
  ν := gradeMu m x γ' γ r l
  μL s t hst ξ ζ := gradeMu_L (h := h) (hGL := hGL) (hx := hx) (hassoc := hassoc) (hML := hML) γ γ' l r s t hst ξ ζ
  μR s t hst ξ ζ := gradeMu_R (h := h) (hGR := hGR) (hx := hx) (hassoc := hassoc) (hMR := hMR) γ γ' l r s t hst ξ ζ
  μbal s t ξ ζ := gradeMu_bal (h := h) (hGL := hGL) (hGR := hGR) (hassoc := hassoc) (hML := hML) (hMR := hMR)
    γ γ' l r s t ξ ζ
  μblk ξ ζ s t hst := gradeMu_blk γ γ' l r ξ ζ s t hst
  μsurj j := gradeMu_surj (hx := hx) (hassoc := hassoc) γ γ' l r hnel j (hsl j)
  νL s t hst ζ ξ := gradeMu_L (h := h) (hGL := hGL) (hx := hx) (hassoc := hassoc) (hML := hML) γ' γ r l s t hst ζ ξ
  νR s t hst ζ ξ := gradeMu_R (h := h) (hGR := hGR) (hx := hx) (hassoc := hassoc) (hMR := hMR) γ' γ r l s t hst ζ ξ
  νbal s t ζ ξ := gradeMu_bal (h := h) (hGL := hGL) (hGR := hGR) (hassoc := hassoc) (hML := hML) (hMR := hMR)
    γ' γ r l s t ζ ξ
  νblk ζ ξ s t hst := gradeMu_blk γ' γ r l ζ ξ s t hst
  νsurj j := gradeMu_surj (hx := hx) (hassoc := hassoc) γ' γ r l hner j (hsr j)
  assoc ξ ζ ξ' := gradeMu_assoc (h := h) (hGL := hGL) (hGR := hGR) (hx := hx) (hassoc := hassoc) (hML := hML)
    (hMR := hMR) γ γ' l r hnel hner hspl hspr ξ ζ ξ'
  assoc' ζ ξ ζ' := gradeMu_assoc (h := h) (hGL := hGL) (hGR := hGR) (hx := hx) (hassoc := hassoc) (hML := hML)
    (hMR := hMR) γ' γ r l hner hnel hspr hspl ζ ξ ζ'

include hx hassoc hML hMR in
/-- **Lemma 17.21 (i), the bijection, in a fibre**: under the hypotheses of `gradeSlots`, there is a bijection `ρ` of
the blocks such that the multiplicity space `Q_{jj'}` of the part of grade `γ` between `l` and `r` has dimension `1`
for `j' = ρ j` and is zero otherwise. -/
theorem gradePart_exists_perm (γ γ' : Γ) (l r : J₀) (hnel : ∀ i, x i 0 0 l ≠ 0) (hner : ∀ i, x i 0 0 r ≠ 0)
    (hspl : ∀ (ξ : gradePartF Gr γ l r) (ζ : gradePartF Gr γ' r l), Rg.vecProd m ξ.1 ζ.1 ∈
      Submodule.span ℂ (Set.range fun t : Blk × Fin B × Fin B => x t.1 t.2.1 t.2.2 l))
    (hspr : ∀ (ζ : gradePartF Gr γ' r l) (ξ : gradePartF Gr γ l r), Rg.vecProd m ζ.1 ξ.1 ∈
      Submodule.span ℂ (Set.range fun t : Blk × Fin B × Fin B => x t.1 t.2.1 t.2.2 r))
    (hsl : ∀ j, x j 0 0 l ∈ Submodule.span ℂ {w | ∃ (ξ : gradePartF Gr γ l r) (ζ : gradePartF Gr γ' r l),
      w = Rg.vecProd m ξ.1 ζ.1})
    (hsr : ∀ j, x j 0 0 r ∈ Submodule.span ℂ {w | ∃ (ζ : gradePartF Gr γ' r l) (ξ : gradePartF Gr γ l r),
      w = Rg.vecProd m ζ.1 ξ.1}) :
    ∃ ρ : Blk ≃ Blk, ∀ j j', finrank ℂ (corner (gradeUnitsLF h hGL γ l r) (gradeUnitsRF h hGR γ l r)
      blkBase blkBase j j') = if ρ j = j' then 1 else 0 :=
  (gradeSlots (h := h) (hGL := hGL) (hGR := hGR) (hx := hx) (hassoc := hassoc) (hML := hML) (hMR := hMR)
    γ γ' l r hnel hner hspl hspr hsl hsr).exists_perm

end Fibre

/-! ## At the fermionic cut: the product of the strand and the units -/

section Cut

open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural Word
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Symmetric SymPlGH.IdempotentCompletion SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

/-- **The product of three wires of the strand is associative** in the fibre over the pairs at the cut. -/
theorem cutF_vecProd_assoc {a b c e : J₀} (u : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a b → ℂ)
    (v : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) b c → ℂ)
    (w : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) c e → ℂ) :
    (cutFibreF pd R Mv).vecProd ((cutFibreF pd R Mv).mulFam (mulF pd))
        ((cutFibreF pd R Mv).vecProd ((cutFibreF pd R Mv).mulFam (mulF pd)) u v) w =
      (cutFibreF pd R Mv).vecProd ((cutFibreF pd R Mv).mulFam (mulF pd)) u
        ((cutFibreF pd R Mv).vecProd ((cutFibreF pd R Mv).mulFam (mulF pd)) v w) := by
  have hS := cut_strandLawsF pd R
  have H := (cutFibreF pd R Mv).actLaws_strand hS.1 hS.2.1 hS.2.2.1 hS.2.2.2
  have e1 := congrArg (· *ᵥ w) (RegularFibre.vecL_mul H.hmL H.hactL H.assocL u v e)
  simp only [← mulVec_mulVec] at e1
  rw [RegularFibre.vecL_mulVec, RegularFibre.vecL_mulVec, RegularFibre.vecL_mulVec] at e1
  exact e1.symm

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)

/-- The left units on the strand at the cut are the products by the matrix-unit vectors on the left. -/
theorem cutF_unitL_vecProd (i : Blk) (p q : Fin B) (l r : J₀)
    (v : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) l r → ℂ) :
    cutUnitLF pd R Mv x (cutL .even) i p q l r *ᵥ v =
      (cutFibreF pd R Mv).vecProd ((cutFibreF pd R Mv).mulFam (mulF pd)) (x i p q l) v := by
  rw [cutUnitLF_even, RegularFibre.vecL_mulVec]
  rfl

/-- The right units on the strand at the cut are the products by the matrix-unit vectors on the right. -/
theorem cutF_unitR_vecProd (i : Blk) (p q : Fin B) (l r : J₀)
    (v : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) l r → ℂ) :
    cutUnitRF pd R Mv x (cutL .even) i p q l r *ᵥ v =
      (cutFibreF pd R Mv).vecProd ((cutFibreF pd R Mv).mulFam (mulF pd)) v (x i p q r) := by
  rw [cutUnitRF_even, RegularFibre.vecR_mulVec]
  rfl

end Cut

end SymPlGH.Paper.Section17
