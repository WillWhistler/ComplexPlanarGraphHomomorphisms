module

public import SymPlGH.Paper.Section17StepsTablesMoves

/-!
# Lemma 17.14: the four operations on tables

* `table_sbs`: two diagrams side by side (the second one tensored over `𝒩` before the first) have as table the product
  of their tables, at disjoint positions: the numbered diagrams are central (Lemma 17.13) and the reading at a base
  point is multiplicative on the centre;
* the constant table is the table of the row of ones; reindexing is the relabelling of the legs; summation over the last
  position is the closing of the last leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker ComplexOrder

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

/-- **The passage of the unit back through a wire** is trivial: `P_{𝒩Y}⁻¹(e_b ⊗ 1) = 1 ⊗ e_b`. -/
theorem pv_one (A : Wire F) (a b : A.Y) :
    A.pv s n a b (F.regularUnit s n) = if a = b then F.regularUnit s n else 0 := by
  have unit := (SymPlGH.Paper.AdjoiningNumbering.numbering_passage F s n A.P).2.2.2.1
  have iso := (SymPlGH.Paper.AdjoiningNumbering.numbering_passage F s n A.P).2.1
  set np := numPass F s n (A.P.pass s) with hnp
  -- forward: `P(1 ⊗ e_b) = e_b ⊗ 1`
  have fw : ∀ (y : A.Y) (k : H), ∑ h, np (y, k) (h, b) * F.regularUnit s n h =
      if y = b then F.regularUnit s n k else 0 := by
    intro y k
    have e := congrFun (congrFun unit (y, k)) ((), b)
    simp only [MatrixPassNatural, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply] at e
    have l : ∑ h, np (y, k) (h, b) * F.regularUnit s n h = ∑ x, ∑ x_1, np (y, k) (x, x_1) *
        (physicalRegularProductUnit (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
          (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s) x () * if x_1 = b then 1 else 0) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_eq_single b]
      · simp [CodeFamily.regularUnit]
      · intro c _ hc; simp [hc]
      · simp
    rw [l]
    refine e.trans ?_
    rw [Finset.sum_eq_single y (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    by_cases hy : y = b
    · subst hy; simp [unitCarrierPassage, Matrix.one_apply, CodeFamily.regularUnit]
    · simp [hy, unitCarrierPassage, Matrix.one_apply]
  funext t
  have e : ∀ h₀, ∑ y, ∑ k, npᴴ (t, a) (y, k) * np (y, k) (h₀, b) = O t h₀ * (if a = b then 1 else 0) := by
    intro h₀
    have e := congrFun (congrFun iso (t, a)) (h₀, b)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply] at e
    exact e
  have hu : InN F s n (F.regularUnit s n) := inN_unit F s n
  have hu' := fun k => congrFun hu k
  simp only [Matrix.mulVec, dotProduct] at hu'
  calc A.pv s n a b (F.regularUnit s n) t
      = ∑ y, ∑ k, npᴴ (t, a) (y, k) * ∑ h, np (y, k) (h, b) * F.regularUnit s n h := by
        simp only [Wire.pv, passVec, fw]
        rw [Finset.sum_eq_single b]
        · simp [← hnp]
        · intro c _ hc; simp [hc]
        · simp
    _ = ∑ h, (∑ y, ∑ k, npᴴ (t, a) (y, k) * np (y, k) (h, b)) * F.regularUnit s n h := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [sum3_rev]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [e]
        by_cases hab : a = b
        · simp only [hab, ite_true, mul_one]; exact hu' t
        · simp [hab]

/-! ### The numbered diagrams are central; the reading is multiplicative on the centre -/

/-- The elements of a map of the class of Lemma 17.13. -/
theorem built_toMap (full : Fintype.card (F.X s) = n + 2) {A B : Wire F} {T : MapN F s n A B}
    (h : Built F s n A B T) : ∃ t : B.Y → A.Y → H → ℂ, (∀ a b, InN F s n (t a b)) ∧ T = toMap s n t := by
  obtain ⟨t, ht, rfl⟩ := built_good F s n full h
  exact ⟨t, ht.1, rfl⟩

theorem elem_numbered {k : ℕ} (tD : (Wire.unit F).Y → (Lpow F s k).Y → H → ℂ) (t : Fin k → Fin (n + 2)) :
    elemOf F s n (toMap s n tD * legsM F s n k t) = ∑ v, prod F s n (legsT F s n k t v) (tD () v) := by
  rw [toMap_legs, toMap_comp,
    elemOf_toMap F s n (compT F s n (fun v _ => legsT F s n k t v) tD)
      (inN_sum F s n _ fun _ => prod_inN F s n _ _)]
  simp only [compT]

/-- **A map with elements having the two properties of Lemma 17.13.** -/
def GoodMap {A B : Wire F} (T : MapN F s n A B) : Prop := ∃ t, Good F s n A B t ∧ T = toMap s n t

theorem goodMap_comp {A B C : Wire F} {T : MapN F s n A B} {T' : MapN F s n B C}
    (h : GoodMap F s n T) (h' : GoodMap F s n T') : GoodMap F s n (T' * T) := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨t', ht', rfl⟩ := h'
  exact ⟨_, good_comp F s n ht ht', toMap_comp F s n t t'⟩

/-- **A numbered diagram of maps with the two properties is central** (Lemma 17.13). -/
theorem numbered_centralG (full : Fintype.card (F.X s) = n + 2) {k : ℕ}
    {D : MapN F s n (Lpow F s k) (Wire.unit F)} (hD : GoodMap F s n D) (t : Fin k → Fin (n + 2)) :
    IsCentral F s n (elemOf F s n (D * legsM F s n k t)) := by
  obtain ⟨u, ⟨hN, hR, -⟩, hu⟩ := goodMap_comp F s n (built_good F s n full (built_legs F s n k t)) hD
  rw [hu, elemOf_toMap F s n u (hN () ())]
  refine ⟨hN () (), fun w hw => ?_⟩
  have e := hR w hw () ()
  simp only [Fintype.univ_unit, Finset.sum_singleton, pv_unit F s n hw] at e
  exact e.symm

/-- **A numbered diagram is central** (Lemma 17.13). -/
theorem numbered_central (full : Fintype.card (F.X s) = n + 2) {k : ℕ}
    {D : MapN F s n (Lpow F s k) (Wire.unit F)} (hD : Built F s n _ _ D) (t : Fin k → Fin (n + 2)) :
    IsCentral F s n (elemOf F s n (D * legsM F s n k t)) :=
  numbered_centralG F s n full (built_good F s n full hD) t

theorem rhoZ_mul {e : H → ℂ} (he : BasePoint F s n e) {x y : H → ℂ} (hx : IsCentral F s n x)
    (hy : IsCentral F s n y) : rhoZ F s n e (prod F s n x y) = rhoZ F s n e x * rhoZ F s n e y := by
  obtain ⟨r, hr⟩ := he.2.2 x hx
  obtain ⟨r', hr'⟩ := he.2.2 y hy
  have hxy : prod F s n e (prod F s n x y) = (r * r') • e := by
    rw [← prod_assoc, hr, prod_smul_l, hr', smul_smul]
  rw [rhoZ_eq F s n he hxy, rhoZ_eq F s n he hr, rhoZ_eq F s n he hr']

/-! ### Two diagrams side by side -/

variable {F}

/-- **Two diagrams side by side**: `E` on the first `b` legs and `D` on the last `a` legs. -/
def sbsM {a b : ℕ} (D : MapN F s n (Lpow F s a) (Wire.unit F)) (E : MapN F s n (Lpow F s b) (Wire.unit F)) :
    MapN F s n (Lpow F s (b + a)) (Wire.unit F) :=
  D * (O ⊗ₖ CodeFamily.Carrier.leftUnitorMat (Lpow F s a).Y) *
    tensorN s n E (O ⊗ₖ (1 : Matrix (Lpow F s a).Y (Lpow F s a).Y ℂ)) * (O ⊗ₖ reassocM F s b a)

variable (F)

theorem valued_sbs {G₀ : ∀ A B : Wire F, Matrix B.Y A.Y ℂ → Prop} {a b : ℕ}
    {D : MapN F s n (Lpow F s a) (Wire.unit F)} {E : MapN F s n (Lpow F s b) (Wire.unit F)}
    (hD : Valued F s n G₀ _ _ D) (hE : Valued F s n G₀ _ _ E) : Valued F s n G₀ _ _ (sbsM s n D E) :=
  Valued.comp (Valued.lift _ (struct_reassocM F s b a))
    (Valued.comp (Valued.tensor hE (Valued.lift _ (Struct.id _)))
      (Valued.comp (Valued.lift _ (Struct.lunit _)) hD))

/-- **The table of two diagrams side by side is the product of their tables.** -/
theorem table_sbsG (full : Fintype.card (F.X s) = n + 2) {e : H → ℂ} (he : BasePoint F s n e) {a b : ℕ}
    {D : MapN F s n (Lpow F s a) (Wire.unit F)} {E : MapN F s n (Lpow F s b) (Wire.unit F)}
    (hD : GoodMap F s n D) (hE : GoodMap F s n E) (u : Fin (b + a) → Fin (n + 2)) :
    table s n e (sbsM s n D E) u = table s n e E (u ∘ Fin.castAdd a) * table s n e D (u ∘ Fin.natAdd b) := by
  have cE := numbered_centralG F s n full hE (u ∘ Fin.castAdd a)
  have cD := numbered_centralG F s n full hD (u ∘ Fin.natAdd b)
  obtain ⟨tD, ⟨hND, -⟩, rfl⟩ := hD
  obtain ⟨tE, ⟨hNE, -⟩, rfl⟩ := hE
  rw [elem_numbered] at cE cD
  rw [table_toMap, table_toMap, ← rhoZ_mul F s n he cE cD]
  unfold sbsM
  rw [toMap_lift F s n (A := (Wire.unit F).tensor (Lpow F s a)) (B := Lpow F s a)
      (CodeFamily.Carrier.leftUnitorMat (Lpow F s a).Y), toMap_comp,
    toMap_lift F s n (A := Lpow F s a) (B := Lpow F s a) (1 : Matrix (Lpow F s a).Y (Lpow F s a).Y ℂ),
    toMap_tensor F s n _ (liftT F s n (A := Lpow F s a) (B := Lpow F s a) 1)
      (fun _ _ => inN_smul F s n _ (inN_unit F s n)), toMap_comp,
    toMap_lift F s n (A := Lpow F s (b + a)) (B := (Lpow F s b).tensor (Lpow F s a)) (reassocM F s b a),
    toMap_comp, table_toMap]
  congr 1
  have X1 : ∀ a' : (Lpow F s a).Y, compT F s n (liftT F s n (A := (Wire.unit F).tensor (Lpow F s a)) (B := Lpow F s a)
        (CodeFamily.Carrier.leftUnitorMat (Lpow F s a).Y)) tD
      () ((), a') = tD () a' := by
    intro a'
    simp only [compT, liftT, CodeFamily.Carrier.leftUnitorMat, Matrix.of_apply, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_eq_single a']
    · simp only [ite_true]; exact prod_unit_l F s n (hND _ _)
    · intro c _ hc; simp [Ne.symm hc, prod_zero_l]
    · simp
  have T1 : ∀ (a' : (Lpow F s a).Y) (v₁ : (Lpow F s b).Y) (v₂ : (Lpow F s a).Y),
      tensorT s n tE (liftT F s n (A := Lpow F s a) (B := Lpow F s a) 1) ((), a') (v₁, v₂) =
        (if a' = v₂ then (1 : ℂ) else 0) • tE () v₁ := by
    intro a' v₁ v₂
    simp only [tensorT, liftT, Matrix.one_apply, pv_smul, pv_one, smul_ite, smul_zero, prod_smul_l]
    rw [Finset.sum_eq_single v₁]
    · simp only [ite_true]
      rw [prod_smul_l, prod_unit_l F s n (hNE _ _)]
    · intro c _ hc; simp [hc, prod_zero_l]
    · simp
  have X2 : ∀ (v₁ : (Lpow F s b).Y) (v₂ : (Lpow F s a).Y),
      compT F s n (tensorT s n tE (liftT F s n (A := Lpow F s a) (B := Lpow F s a) 1))
        (compT F s n (liftT F s n (A := (Wire.unit F).tensor (Lpow F s a)) (B := Lpow F s a)
        (CodeFamily.Carrier.leftUnitorMat (Lpow F s a).Y)) tD) () (v₁, v₂) =
          prod F s n (tE () v₁) (tD () v₂) := by
    intro v₁ v₂
    rw [show compT F s n (tensorT s n tE (liftT F s n (A := Lpow F s a) (B := Lpow F s a) 1))
        (compT F s n (liftT F s n (A := (Wire.unit F).tensor (Lpow F s a)) (B := Lpow F s a)
          (CodeFamily.Carrier.leftUnitorMat (Lpow F s a).Y)) tD) () (v₁, v₂) =
        ∑ c, prod F s n (tensorT s n tE (liftT F s n (A := Lpow F s a) (B := Lpow F s a) 1) c (v₁, v₂))
          (compT F s n (liftT F s n (A := (Wire.unit F).tensor (Lpow F s a)) (B := Lpow F s a)
            (CodeFamily.Carrier.leftUnitorMat (Lpow F s a).Y)) tD () c) from rfl]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.univ_unit, Finset.sum_singleton, X1, T1, prod_smul_l]
    rw [Finset.sum_eq_single v₂]
    · simp
    · intro c _ hc; simp [hc]
    · simp
  have X3 : ∀ w, compT F s n (liftT F s n (A := Lpow F s (b + a)) (B := (Lpow F s b).tensor (Lpow F s a))
        (reassocM F s b a))
      (compT F s n (tensorT s n tE (liftT F s n (A := Lpow F s a) (B := Lpow F s a) 1))
        (compT F s n (liftT F s n (A := (Wire.unit F).tensor (Lpow F s a)) (B := Lpow F s a)
        (CodeFamily.Carrier.leftUnitorMat (Lpow F s a).Y)) tD)) () w =
        ∑ v₁, ∑ v₂, reassocM F s b a (v₁, v₂) w • prod F s n (tE () v₁) (tD () v₂) := by
    intro w
    show ∑ c, prod F s n (liftT F s n (A := Lpow F s (b + a)) (B := (Lpow F s b).tensor (Lpow F s a))
        (reassocM F s b a) c w) (compT F s n (tensorT s n tE (liftT F s n (A := Lpow F s a) (B := Lpow F s a) 1))
          (compT F s n (liftT F s n (A := (Wire.unit F).tensor (Lpow F s a)) (B := Lpow F s a)
            (CodeFamily.Carrier.leftUnitorMat (Lpow F s a).Y)) tD) () c) = _
    rw [Fintype.sum_prod_type]
    simp only [X2, liftT, prod_smul_l]
    refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
    rw [prod_unit_l F s n (prod_inN F s n _ _)]
  simp only [X3]
  have law := reassocM_law F s n b a u
  calc ∑ w, prod F s n (legsT F s n (b + a) u w)
        (∑ v₁, ∑ v₂, reassocM F s b a (v₁, v₂) w • prod F s n (tE () v₁) (tD () v₂))
      = ∑ v₁, ∑ v₂, prod F s n (∑ w, reassocM F s b a (v₁, v₂) w • legsT F s n (b + a) u w)
          (prod F s n (tE () v₁) (tD () v₂)) := by
        simp only [prod_sum_r, prod_smul_r, prod_sum_l, prod_smul_l]
        rw [sum3_rev, Finset.sum_comm]
    _ = ∑ v₂, prod F s n (legsT F s n a (u ∘ Fin.natAdd b) v₂)
          (prod F s n (∑ v₁, prod F s n (legsT F s n b (u ∘ Fin.castAdd a) v₁) (tE () v₁)) (tD () v₂)) := by
        simp only [law]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        simp only [prod_sum_r, prod_sum_l]
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        simp only [prod_assoc]
    _ = ∑ v₂, prod F s n (∑ v₁, prod F s n (legsT F s n b (u ∘ Fin.castAdd a) v₁) (tE () v₁))
          (prod F s n (legsT F s n a (u ∘ Fin.natAdd b) v₂) (tD () v₂)) := by
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        rw [← prod_assoc, ← prod_assoc, cE.2 _ (legsT_inN F s n _ _ _)]
    _ = _ := (prod_sum_r F s n _ _).symm

/-- **The table of two diagrams side by side is the product of their tables.** -/
theorem table_sbs (full : Fintype.card (F.X s) = n + 2) {e : H → ℂ} (he : BasePoint F s n e) {a b : ℕ}
    {D : MapN F s n (Lpow F s a) (Wire.unit F)} {E : MapN F s n (Lpow F s b) (Wire.unit F)}
    (hD : Built F s n _ _ D) (hE : Built F s n _ _ E) (u : Fin (b + a) → Fin (n + 2)) :
    table s n e (sbsM s n D E) u = table s n e E (u ∘ Fin.castAdd a) * table s n e D (u ∘ Fin.natAdd b) :=
  table_sbsG F s n full he (built_good F s n full hD) (built_good F s n full hE) u

end SymPlGH.Paper.Section17Steps
