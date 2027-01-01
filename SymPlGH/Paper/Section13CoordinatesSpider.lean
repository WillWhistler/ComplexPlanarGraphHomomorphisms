module

public import SymPlGH.Paper.Section13CoordinatesMoves

/-!
# Vectors of standard form (Theorem 13.16)

In the proof of Theorem 13.16 the composite of the first layers of a closed diagram is a vector of
standard form `ν s_ϖ (c_{r_1} ⊗ ⋯ ⊗ c_{r_m})`, where `c_r = ∑_a e_a^{⊗ r}` carries one label on `r`
legs and `e_a^{⊗ r}` one given label. In coordinates the product `c_{r_1} ⊗ ⋯ ⊗ c_{r_m}` (with
basis vectors beside) is `spider g`: the indicator of the label assignments that are constant on
the fibres of `g : Fin n → ℕ ⊕ I` and equal to `a` where `g` takes the value `inr a`. It is of the
product form when the fibres of `g` on `inl` values are intervals (`IsSpider`).

The generators other than the exchange act on these vectors by the rules of the six cases of the
proof (`lay_cp_spider`, `lay_ones_spider`, `lay_basis_spider`, `lay_onesAdj_spider`,
`lay_basisAdj_spider`, `lay_cpAdj_spider`); they are equations between vectors written in the
basis, in which the exchange does not occur. They are stated with the generators as the matrices
`pullOp φ = [y = x ∘ φ]` of maps of places.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Coordinates

open Equiv
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

section Pull

variable {a b m m' m'' : ℕ}

/-- The matrix `[y = x ∘ φ]` of a map of places. -/
def pullOp (I : Type) [DecidableEq I] (φ : Fin m' → Fin m) : Mat I m' m := Matrix.of fun y x => if y = x ∘ φ then 1 else 0

/-- The map of places `1_a ⊔ φ ⊔ 1_b`. -/
def layMap (a b : ℕ) (φ : Fin m' → Fin m) : Fin (a + m' + b) → Fin (a + m + b) :=
  Fin.addCases (Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd m i))
    (fun i => Fin.castAdd b (Fin.natAdd a (φ i)))) (fun i => Fin.natAdd (a + m) i)

@[simp] theorem layMap_left (φ : Fin m' → Fin m) (i : Fin a) :
    layMap a b φ (Fin.castAdd b (Fin.castAdd m' i)) = Fin.castAdd b (Fin.castAdd m i) := by
  simp [layMap]

@[simp] theorem layMap_mid (φ : Fin m' → Fin m) (i : Fin m') :
    layMap a b φ (Fin.castAdd b (Fin.natAdd a i)) = Fin.castAdd b (Fin.natAdd a (φ i)) := by
  simp [layMap]

@[simp] theorem layMap_right (φ : Fin m' → Fin m) (i : Fin b) :
    layMap a b φ (Fin.natAdd (a + m') i) = Fin.natAdd (a + m) i := by
  simp [layMap]

theorem forall_three {P : Fin (a + m + b) → Prop} :
    (∀ k, P k) ↔ (∀ i : Fin a, P (Fin.castAdd b (Fin.castAdd m i))) ∧
      (∀ i : Fin m, P (Fin.castAdd b (Fin.natAdd a i))) ∧
      (∀ i : Fin b, P (Fin.natAdd (a + m) i)) :=
  ⟨fun h => ⟨fun _ => h _, fun _ => h _, fun _ => h _⟩, fun ⟨h1, h2, h3⟩ k =>
    Fin.addCases (motive := P) (fun k => Fin.addCases (motive := fun k => P (Fin.castAdd b k))
      h1 h2 k) h3 k⟩

theorem layMap_val (φ : Fin m' → Fin m) (k : Fin (a + m' + b)) :
    (layMap a b φ k).val = if h0 : k.val < a then k.val else if h : k.val < a + m' then
      a + (φ ⟨k.val - a, by omega⟩).val else k.val - m' + m := by
  revert k
  refine (forall_three (P := fun k : Fin (a + m' + b) => (layMap a b φ k).val =
    if h0 : k.val < a then k.val else if h : k.val < a + m' then
      a + (φ ⟨k.val - a, by omega⟩).val else k.val - m' + m)).2 ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · simp
  · simp only [layMap_mid, Fin.val_castAdd, Fin.val_natAdd]
    rw [dif_neg (by omega), dif_pos (by omega)]
    congr 3; ext; simp
  · simp only [layMap_right, Fin.val_natAdd]
    rw [dif_neg (by omega), dif_neg (by omega)]
    omega

theorem layMap_comp (φ : Fin m' → Fin m) (ψ : Fin m'' → Fin m') :
    layMap a b φ ∘ layMap a b ψ = layMap a b (φ ∘ ψ) := by
  funext k
  refine Fin.addCases (fun k => Fin.addCases (fun i => ?_) (fun i => ?_) k) (fun i => ?_) k <;>
    simp

theorem layMap_id : layMap a b (id : Fin m → Fin m) = id := by
  funext k
  refine Fin.addCases (fun k => Fin.addCases (fun i => ?_) (fun i => ?_) k) (fun i => ?_) k <;>
    simp

theorem ite_one_mul_ite_one (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then (1 : ℂ) else 0) * if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  split_ifs <;> simp_all

/-- `1_a ⊗ [y = x ∘ φ] ⊗ 1_b = [y = x ∘ (1 ⊔ φ ⊔ 1)]`. -/
theorem lay_pullOp (φ : Fin m' → Fin m) : lay a b ((pullOp I) φ) = (pullOp I) (layMap a b φ) := by
  ext y x
  rw [lay_apply]
  simp only [pullOp, Matrix.of_apply, ite_one_mul_ite_one]
  refine if_congr ?_ rfl rfl
  rw [funext_iff, funext_iff, forall_three (P := fun k => y k = (x ∘ layMap a b φ) k)]
  simp only [Function.comp_apply, layMap_left, layMap_mid, layMap_right]
  tauto

theorem lay_diagonal (f : (Fin m → I) → ℂ) :
    lay a b (Matrix.diagonal f) =
      Matrix.diagonal fun y : Fin (a + m + b) → I => f fun i => y (Fin.castAdd b (Fin.natAdd a i)) := by
  ext y x
  rw [lay_apply]
  simp only [Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h]
    have : ¬ ((∀ i : Fin a, y (Fin.castAdd b (Fin.castAdd m i)) = x (Fin.castAdd b (Fin.castAdd m i))) ∧
        (∀ i : Fin b, y (Fin.natAdd (a + m) i) = x (Fin.natAdd (a + m) i)) ∧
        (fun i => y (Fin.castAdd b (Fin.natAdd a i))) = fun i => x (Fin.castAdd b (Fin.natAdd a i))) :=
      fun ⟨h1, h2, h3⟩ => h (funext fun k => (forall_three (P := fun k => y k = x k)).2
        ⟨h1, fun i => congrFun h3 i, h2⟩ k)
    by_cases h1 : (∀ i : Fin a, y (Fin.castAdd b (Fin.castAdd m i)) =
      x (Fin.castAdd b (Fin.castAdd m i))) ∧
        (∀ i : Fin b, y (Fin.natAdd (a + m) i) = x (Fin.natAdd (a + m) i))
    · rw [if_pos h1, if_neg (fun h3 => this ⟨h1.1, h1.2, h3⟩)]; ring
    · rw [if_neg h1]; ring

theorem pullOp_conjTranspose_mul {j : ℕ} (ψ : Fin m' → Fin m) (V : Mat I m' j) :
    ((pullOp I) ψ)ᴴ * V = Matrix.of fun y u => V (y ∘ ψ) u := by
  refine Matrix.ext fun y u => ?_
  erw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, pullOp, Matrix.of_apply]
  rw [Finset.sum_eq_single (y ∘ ψ)]
  · simp
  · intro x _ hx; simp [hx]
  · simp

theorem pullOp_mul_of_section (c : Fin m' → Fin m) (σ : Fin m → Fin m') (hcs : ∀ i, c (σ i) = i)
    (V : Mat I m 0) :
    (pullOp I) c * V = Matrix.of fun y u => if y = (y ∘ σ) ∘ c then V (y ∘ σ) u else 0 := by
  refine Matrix.ext fun y u => ?_
  erw [Matrix.mul_apply]
  simp only [pullOp, Matrix.of_apply]
  have key : ∀ x : Fin m → I, y = x ∘ c → x = y ∘ σ := fun x hx => by
    subst hx; funext i; simp [hcs]
  rw [Finset.sum_eq_single (y ∘ σ)]
  · split_ifs <;> simp
  · intro x _ hx
    rw [if_neg (fun h => hx (key x h)), zero_mul]
  · simp

end Pull

section Places

variable {a b : ℕ}

/-- The places of `a + b` among those of `a + 1 + b`, skipping the place `a`. -/
def skip (a b : ℕ) : Fin (a + 0 + b) → Fin (a + 1 + b) := layMap a b (Fin.elim0 : Fin 0 → Fin 1)

/-- The place `a` among `a + 1 + b`. -/
def pt (a b : ℕ) : Fin (a + 1 + b) := Fin.castAdd b (Fin.natAdd a 0)

/-- `a + 2 + b` places onto `a + 1 + b`, the places `a, a + 1` to `a`. -/
def collapse (a b : ℕ) : Fin (a + 2 + b) → Fin (a + 1 + b) := layMap a b fun _ : Fin 2 => (0 : Fin 1)

/-- The section of `collapse` that skips the place `a + 1`. -/
def expand (a b : ℕ) : Fin (a + 1 + b) → Fin (a + 2 + b) := layMap a b fun _ : Fin 1 => (0 : Fin 2)

theorem collapse_expand (i : Fin (a + 1 + b)) : collapse a b (expand a b i) = i := by
  have := congrFun (layMap_comp (a := a) (b := b) (fun _ : Fin 2 => (0 : Fin 1))
    (fun _ : Fin 1 => (0 : Fin 2))) i
  simp only [Function.comp_apply] at this
  rw [collapse, expand, this]
  have h : ((fun _ : Fin 2 => (0 : Fin 1)) ∘ fun _ : Fin 1 => (0 : Fin 2)) = id := by
    funext j; exact Subsingleton.elim _ _
  rw [h, layMap_id]; rfl

theorem skip_val (i : Fin (a + 0 + b)) : (skip a b i).val = if i.val < a then i.val else i.val + 1 := by
  rw [skip, layMap_val]
  split_ifs <;> omega

@[simp] theorem pt_val : (pt a b).val = a := by simp [pt]

theorem skip_ne_pt (i : Fin (a + 0 + b)) : skip a b i ≠ pt a b := by
  intro h; have := congrArg Fin.val h; rw [skip_val, pt_val] at this; split_ifs at this <;> omega

theorem skip_injective : Function.Injective (skip a b) := by
  intro i j h
  have := congrArg Fin.val h
  rw [skip_val, skip_val] at this
  exact Fin.ext (by split_ifs at this <;> omega)

theorem eq_pt_or_skip (k : Fin (a + 1 + b)) : k = pt a b ∨ ∃ i, k = skip a b i := by
  have hk := k.isLt
  by_cases h : k.val = a
  · left; ext; simp [h]
  · right
    refine ⟨⟨if k.val < a then k.val else k.val - 1, by split_ifs <;> simp <;> omega⟩, ?_⟩
    ext; rw [skip_val]; simp only; split_ifs <;> omega

/-- Inserting the value `c` at the place `a`. -/
def ins (a b : ℕ) (y : Fin (a + 0 + b) → I) (c : I) : Fin (a + 1 + b) → I := fun k =>
  if h : k.val < a then y ⟨k.val, lt_of_lt_of_le h (by omega)⟩ else if h' : k.val = a then c else
    y ⟨k.val - 1, by have := k.isLt; omega⟩

@[simp] theorem ins_skip (y : Fin (a + 0 + b) → I) (c : I) (i : Fin (a + 0 + b)) :
    ins a b y c (skip a b i) = y i := by
  simp only [ins]
  have := skip_val i
  split_ifs with h1 h2
  · congr 1; ext; simp only; split_ifs at this <;> omega
  · exfalso; split_ifs at this <;> omega
  · congr 1; ext; simp only; split_ifs at this <;> omega

@[simp] theorem ins_pt (y : Fin (a + 0 + b)  → I) (c : I) : ins a b y c (pt a b) = c := by
  simp [ins]

theorem ins_eta (x : Fin (a + 1 + b) → I) : ins a b (x ∘ skip a b) (x (pt a b)) = x := by
  funext k
  rcases eq_pt_or_skip k with rfl | ⟨i, rfl⟩
  · simp
  · simp

/-- The functions on `a + 1 + b` places as pairs of a value at the place `a` and a function on the
other places. -/
def insEquiv (a b : ℕ) : I × (Fin (a + 0 + b) → I) ≃ (Fin (a + 1 + b) → I) where
  toFun p := ins a b p.2 p.1
  invFun x := (x (pt a b), x ∘ skip a b)
  left_inv p := by
    obtain ⟨c, y⟩ := p
    simp only [ins_pt, Prod.mk.injEq, true_and]
    funext i; simp
  right_inv x := ins_eta x

theorem pullOp_skip_mul {j : ℕ} (V : Mat I (a + 1 + b) j) :
    (pullOp I) (skip a b) * V = Matrix.of fun y u => ∑ c : I, V (ins a b y c) u := by
  refine Matrix.ext fun y u => ?_
  erw [Matrix.mul_apply]
  simp only [pullOp, Matrix.of_apply]
  rw [← (insEquiv (I := I) a b).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : ∀ z : Fin (a + 0 + b) → I, ins a b z c ∘ skip a b = z := fun z => funext fun i => by simp
  simp only [insEquiv, Equiv.coe_fn_mk, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

end Places

section Generators

theorem cpM_eq : ((cpM I) : Mat I 2 1) = (pullOp I) fun _ : Fin 2 => (0 : Fin 1) := by
  refine Matrix.ext fun y x => ?_
  simp only [cpM, pullOp, Matrix.of_apply, funext_iff, Fin.forall_fin_two, Function.comp_apply]

theorem onesM_eq : ((onesM I) : Mat I 1 0) = ((pullOp I) (Fin.elim0 : Fin 0 → Fin 1))ᴴ := by
  refine Matrix.ext fun y x => ?_
  simp only [onesM, pullOp, Matrix.of_apply, Matrix.conjTranspose_apply]
  rw [if_pos (funext fun i => i.elim0)]; simp

theorem basisM_eq (c : I) : ((basisM I) c : Mat I 1 0) =
    Matrix.diagonal (fun y : Fin 1 → I => if y 0 = c then (1 : ℂ) else 0) * (onesM I) := by
  refine Matrix.ext fun y x => ?_
  erw [Matrix.diagonal_mul]
  simp [basisM, onesM]

variable {a b : ℕ}

theorem lay_cpM : lay a b ((cpM I) : Mat I 2 1) = (pullOp I) (collapse a b) := by
  rw [cpM_eq, lay_pullOp]; rfl

theorem lay_cpMH : lay a b ((cpM I)ᴴ : Mat I 1 2) = ((pullOp I) (collapse a b))ᴴ := by
  rw [← lay_conjTranspose, lay_cpM]

theorem lay_onesM : lay a b ((onesM I) : Mat I 1 0) = ((pullOp I) (skip a b))ᴴ := by
  rw [onesM_eq, ← lay_conjTranspose, lay_pullOp]; rfl

theorem lay_onesMH : lay a b ((onesM I)ᴴ : Mat I 0 1) = (pullOp I) (skip a b) := by
  rw [onesM_eq, Matrix.conjTranspose_conjTranspose, lay_pullOp]; rfl

theorem lay_basisM (c : I) : lay a b ((basisM I) c : Mat I 1 0) =
    Matrix.diagonal (fun y : Fin (a + 1 + b) → I => if y (pt a b) = c then (1 : ℂ) else 0) *
      ((pullOp I) (skip a b))ᴴ := by
  rw [basisM_eq, ← lay_mul, lay_diagonal, lay_onesM]; rfl

theorem lay_basisMH (c : I) : lay a b (((basisM I) c)ᴴ : Mat I 0 1) =
    (pullOp I) (skip a b) *
      Matrix.diagonal (fun y : Fin (a + 1 + b) → I => if y (pt a b) = c then (1 : ℂ) else 0) := by
  rw [← lay_conjTranspose, lay_basisM, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose]
  congr 2
  funext y; split_ifs <;> simp_all

end Generators

section Spider

/-- The label assignment `y` is constant on the fibres of `g` and equal to `c` where `g` is
`inr c`. -/
def Fits {n : ℕ} (y : Fin n → I) (g : Fin n → ℕ ⊕ I) : Prop :=
  (∀ i j, g i = g j → y i = y j) ∧ ∀ i c, g i = Sum.inr c → y i = c

instance {n : ℕ} (y : Fin n → I) (g : Fin n → ℕ ⊕ I) : Decidable (Fits y g) := by
  unfold Fits; infer_instance

/-- The vector `c_{r_1} ⊗ ⋯ ⊗ c_{r_m}`, with basis vectors beside, in coordinates: the indicator of
the label assignments that fit `g`. -/
def spider {n : ℕ} (g : Fin n → ℕ ⊕ I) : Mat I n 0 :=
  Matrix.of fun y _ => if Fits y g then 1 else 0

/-- `g` is of standard form: its fibres on `inl` values are intervals, and its `inr` values are
labels of `S`. -/
def IsSpider (S : Set I) {n : ℕ} (g : Fin n → ℕ ⊕ I) : Prop :=
  (∀ i j k : Fin n, i ≤ j → j ≤ k → g i = g k → (g i).isLeft → g j = g i) ∧
    ∀ i c, g i = Sum.inr c → c ∈ S

theorem spider_zero (g : Fin 0 → ℕ ⊕ I) : spider g = (1 : Mat I 0 0) := by
  refine Matrix.ext fun y u => ?_
  simp only [spider, Matrix.of_apply, Matrix.one_apply]
  rw [if_pos ⟨fun i => i.elim0, fun i => i.elim0⟩, if_pos (Subsingleton.elim _ _)]

theorem fits_comp_section {m m' : ℕ} (c : Fin m' → Fin m) (σ : Fin m → Fin m')
    (hcs : ∀ i, c (σ i) = i) (y : Fin m' → I) (h : Fin m → ℕ ⊕ I) :
    Fits y (h ∘ c) ↔ y = (y ∘ σ) ∘ c ∧ Fits (y ∘ σ) h := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun i => ?_, fun k l hkl => h1 _ _ (by simp [hcs, hkl]), fun k d hk =>
      h2 _ _ (by simp [hcs, hk])⟩
    exact (h1 _ _ (by simp [hcs])).symm
  · rintro ⟨e, h1, h2⟩
    rw [e]
    exact ⟨fun i j hij => h1 _ _ hij, fun i d hi => h2 _ _ hi⟩

variable {a b : ℕ}

/-- The copying tensor at a leg of `c_r` gives `c_{r+1}`. -/
theorem lay_cp_spider (h : Fin (a + 1 + b) → ℕ ⊕ I) :
    lay a b ((cpM I) : Mat I 2 1) * spider h = spider (h ∘ collapse a b) := by
  rw [lay_cpM, pullOp_mul_of_section (collapse a b) (expand a b) collapse_expand]
  refine Matrix.ext fun y u => ?_
  have key := fits_comp_section (collapse a b) (expand a b) collapse_expand y h
  simp only [spider, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem ins_comp_skip (y : Fin (a + 0 + b) → I) (c : I) : ins a b y c ∘ skip a b = y :=
  funext fun i => by simp

/-- A place alone in its fibre without a label is a factor `c_1`. -/
theorem fits_alone (g : Fin (a + 1 + b) → ℕ ⊕ I) (alone : ∀ k, g k = g (pt a b) → k = pt a b)
    (untagged : ∀ c, g (pt a b) ≠ Sum.inr c) (y : Fin (a + 1 + b) → I) :
    Fits y g ↔ Fits (y ∘ skip a b) (g ∘ skip a b) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j h => h1 _ _ h, fun i c h => h2 _ _ h⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hij => ?_, fun i c hi => ?_⟩
    · rcases eq_pt_or_skip i with rfl | ⟨k, rfl⟩
      · rw [alone j hij.symm]
      · rcases eq_pt_or_skip j with rfl | ⟨l, rfl⟩
        · exact absurd (alone _ hij) (skip_ne_pt k)
        · exact h1 k l hij
    · rcases eq_pt_or_skip i with rfl | ⟨k, rfl⟩
      · exact absurd hi (untagged c)
      · exact h2 k c hi

/-- A place with the label `c` is a factor `e_c`. -/
theorem fits_tag (g : Fin (a + 1 + b) → ℕ ⊕ I) {c : I} (hc : g (pt a b) = Sum.inr c)
    (y : Fin (a + 1 + b) → I) :
    Fits y g ↔ y (pt a b) = c ∧ Fits (y ∘ skip a b) (g ∘ skip a b) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2 _ _ hc, fun i j h => h1 _ _ h, fun i d h => h2 _ _ h⟩
  · rintro ⟨h0, h1, h2⟩
    have tag : ∀ k, g k = Sum.inr c → y k = c := fun k hk => by
      rcases eq_pt_or_skip k with rfl | ⟨l, rfl⟩
      · exact h0
      · exact h2 l c hk
    refine ⟨fun i j hij => ?_, fun i d hi => ?_⟩
    · rcases eq_pt_or_skip i with rfl | ⟨k, rfl⟩
      · rw [h0, tag j (hij.symm.trans hc)]
      · rcases eq_pt_or_skip j with rfl | ⟨l, rfl⟩
        · rw [h0, tag _ (hij.trans hc)]
        · exact h1 k l hij
    · rcases eq_pt_or_skip i with rfl | ⟨k, rfl⟩
      · obtain rfl : c = d := Sum.inr.inj (hc.symm.trans hi)
        exact h0
      · exact h2 k d hi

/-- A place that shares its fibre with another place `skip k0`. -/
theorem fits_shared (g : Fin (a + 1 + b) → ℕ ⊕ I) (k0 : Fin (a + 0 + b))
    (hk0 : g (skip a b k0) = g (pt a b)) (y : Fin (a + 1 + b) → I) :
    Fits y g ↔ y (pt a b) = y (skip a b k0) ∧ Fits (y ∘ skip a b) (g ∘ skip a b) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1 _ _ hk0.symm, fun i j h => h1 _ _ h, fun i d h => h2 _ _ h⟩
  · rintro ⟨h0, h1, h2⟩
    have same : ∀ l, g (skip a b l) = g (pt a b) → y (skip a b l) = y (pt a b) := fun l hl => by
      rw [h0]; exact h1 l k0 (hl.trans hk0.symm)
    refine ⟨fun i j hij => ?_, fun i d hi => ?_⟩
    · rcases eq_pt_or_skip i with rfl | ⟨k, rfl⟩
      · rcases eq_pt_or_skip j with rfl | ⟨l, rfl⟩
        · rfl
        · exact (same l hij.symm).symm
      · rcases eq_pt_or_skip j with rfl | ⟨l, rfl⟩
        · exact same k hij
        · exact h1 k l hij
    · rcases eq_pt_or_skip i with rfl | ⟨k, rfl⟩
      · rw [h0]; exact h2 k0 d (hk0.trans hi)
      · exact h2 k d hi

/-- The vector `1` at a new place alone in its fibre. -/
theorem lay_ones_spider (g : Fin (a + 1 + b) → ℕ ⊕ I) (alone : ∀ k, g k = g (pt a b) → k = pt a b)
    (untagged : ∀ c, g (pt a b) ≠ Sum.inr c) :
    lay a b (onesM I) * spider (g ∘ skip a b) = spider g := by
  rw [lay_onesM, pullOp_conjTranspose_mul]
  refine Matrix.ext fun y u => ?_
  simp only [spider, Matrix.of_apply]
  exact if_congr (fits_alone g alone untagged y).symm rfl rfl

/-- The basis vector `e_c` at a new place with the label `c`. -/
theorem lay_basis_spider (g : Fin (a + 1 + b) → ℕ ⊕ I) {c : I} (hc : g (pt a b) = Sum.inr c) :
    lay a b (basisM I c) * spider (g ∘ skip a b) = spider g := by
  rw [lay_basisM, Matrix.mul_assoc, pullOp_conjTranspose_mul]
  refine Matrix.ext fun y u => ?_
  erw [Matrix.diagonal_mul]
  simp only [spider, Matrix.of_apply, fits_tag g hc y, ite_one_mul_ite_one]

/-- The number that `1^*` at the place `a` contributes. -/
def onesAdjCoef (g : Fin (a + 1 + b) → ℕ ⊕ I) : ℂ :=
  if (∀ k, g k = g (pt a b) → k = pt a b) ∧ (∀ c, g (pt a b) ≠ Sum.inr c) then
    (Fintype.card I : ℂ) else 1

/-- The adjoint of `1` at a place: the place is removed, and a fibre that becomes empty gives the
number of labels, or `1` if it carries a label. -/
theorem lay_onesAdj_spider (g : Fin (a + 1 + b) → ℕ ⊕ I) :
    lay a b (onesM I)ᴴ * spider g = onesAdjCoef g • spider (g ∘ skip a b) := by
  unfold onesAdjCoef
  rw [lay_onesMH, pullOp_skip_mul]
  refine Matrix.ext fun y u => ?_
  simp only [spider, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hcase : (∀ k, g k = g (pt a b) → k = pt a b) ∧ (∀ c, g (pt a b) ≠ Sum.inr c)
  · rw [if_pos hcase]
    have h : ∀ c, Fits (ins a b y c) g ↔ Fits y (g ∘ skip a b) := fun c => by
      rw [fits_alone g hcase.1 hcase.2, ins_comp_skip]
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [if_neg hcase, one_mul]
    have hrest : ∃ e : I, ∀ c', Fits (ins a b y c') g ↔ c' = e ∧ Fits y (g ∘ skip a b) := by
      by_cases ht : ∃ c, g (pt a b) = Sum.inr c
      · obtain ⟨c, hc⟩ := ht
        exact ⟨c, fun c' => by rw [fits_tag g hc, ins_pt, ins_comp_skip]⟩
      · have hn : ¬ ∀ k, g k = g (pt a b) → k = pt a b := fun h => hcase ⟨h, fun c hc => ht ⟨c, hc⟩⟩
        push_neg at hn
        obtain ⟨k, hk, hne⟩ := hn
        obtain ⟨k0, rfl⟩ := (eq_pt_or_skip k).resolve_left hne
        exact ⟨y k0, fun c' => by rw [fits_shared g k0 hk, ins_pt, ins_skip, ins_comp_skip]⟩
    obtain ⟨e, he⟩ := hrest
    simp only [he]
    rw [Finset.sum_eq_single e (fun c' _ hc' => by simp [hc']) (by simp)]
    simp

/-- The labels after `e_c^*` at the place `a`: the fibre of that place, without it, carries the
label `c`. -/
def retag (g : Fin (a + 1 + b) → ℕ ⊕ I) (c : I) : Fin (a + 0 + b) → ℕ ⊕ I :=
  fun i => if g (skip a b i) = g (pt a b) then Sum.inr c else g (skip a b i)

theorem fits_retag (g : Fin (a + 1 + b) → ℕ ⊕ I) (c : I) (y : Fin (a + 0 + b) → I) :
    Fits (ins a b y c) g ↔ (∀ d, g (pt a b) = Sum.inr d → d = c) ∧ Fits y (retag g c) := by
  rcases hg : g (pt a b) with β | d
  · have hx : ∀ i, ins a b y c (skip a b i) = y i := fun i => ins_skip y c i
    constructor
    · rintro ⟨h1, h2⟩
      have hA : ∀ i, g (skip a b i) = g (pt a b) → y i = c := fun i hi => by
        have := h1 _ _ hi; rwa [hx, ins_pt] at this
      refine ⟨fun d hd => by simp at hd, fun i j hij => ?_, fun i d hi => ?_⟩
      · simp only [retag] at hij
        split_ifs at hij with hi hj hj
        · rw [hA i hi, hA j hj]
        · rw [hA i hi]; rw [← hx j]; exact (h2 _ _ hij.symm).symm
        · rw [hA j hj, ← hx i]; exact h2 _ _ hij
        · rw [← hx i, ← hx j]; exact h1 _ _ hij
      · simp only [retag] at hi
        split_ifs at hi with hA'
        · obtain rfl := Sum.inr.inj hi; exact hA i hA'
        · rw [← hx i]; exact h2 _ _ hi
    · rintro ⟨-, h1, h2⟩
      have key : ∀ k, g (skip a b k) = g (pt a b) → y k = c := fun k hk =>
        h2 k c (by simp [retag, hk])
      refine ⟨fun i j hij => ?_, fun i d hi => ?_⟩
      · rcases eq_pt_or_skip i with rfl | ⟨k, rfl⟩
        · rcases eq_pt_or_skip j with rfl | ⟨l, rfl⟩
          · rfl
          · rw [ins_pt, ins_skip, key l hij.symm]
        · rcases eq_pt_or_skip j with rfl | ⟨l, rfl⟩
          · rw [ins_pt, ins_skip, key k hij]
          · rw [ins_skip, ins_skip]
            by_cases hk : g (skip a b k) = g (pt a b)
            · rw [key k hk, key l (hij ▸ hk)]
            · have hl : ¬ g (skip a b l) = g (pt a b) := fun hl => hk (hij.trans hl)
              exact h1 k l (by simp [retag, hk, hl, hij])
      · rcases eq_pt_or_skip i with rfl | ⟨k, rfl⟩
        · rw [hg] at hi; exact absurd hi (by simp)
        · rw [ins_skip]
          have hk : ¬ g (skip a b k) = g (pt a b) := by rw [hi, hg]; simp
          exact h2 k d (by simp only [retag, if_neg hk]; exact hi)
  · rw [fits_tag g hg, ins_pt, ins_comp_skip]
    by_cases hdc : d = c
    · subst hdc
      have hr : retag g d = g ∘ skip a b := by
        funext i; simp only [retag, Function.comp_apply, hg]
        split_ifs with h
        · exact h.symm
        · rfl
      rw [hr]
      exact ⟨fun h => ⟨fun d' hd' => (Sum.inr.inj hd').symm, h.2⟩, fun h => ⟨rfl, h.2⟩⟩
    · exact ⟨fun h => absurd h.1.symm hdc, fun h => absurd (h.1 d rfl) hdc⟩

/-- The number that `e_c^*` at the place `a` contributes. -/
def basisAdjCoef (g : Fin (a + 1 + b) → ℕ ⊕ I) (c : I) : ℂ :=
  if ∀ d, g (pt a b) = Sum.inr d → d = c then (1 : ℂ) else 0

/-- The adjoint of a basis vector `e_c` at a place: the place is removed and its fibre carries the
label `c`; the vector is zero if the fibre carries another label. -/
theorem lay_basisAdj_spider (g : Fin (a + 1 + b) → ℕ ⊕ I) (c : I) :
    lay a b ((basisM I) c)ᴴ * spider g = basisAdjCoef g c • spider (retag g c) := by
  unfold basisAdjCoef
  rw [lay_basisMH, Matrix.mul_assoc, pullOp_skip_mul]
  refine Matrix.ext fun y u => ?_
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hd : ∀ c', ((Matrix.diagonal fun y : Fin (a + 1 + b) → I =>
      if y (pt a b) = c then (1 : ℂ) else 0) * spider g) (ins a b y c') u =
      if c' = c then spider g (ins a b y c') u else 0 := by
    intro c'
    erw [Matrix.diagonal_mul]
    simp only [ins_pt]
    split_ifs <;> simp
  simp only [hd, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [spider, Matrix.of_apply, fits_retag g c y, ite_one_mul_ite_one]

/-- The places `a` and `a + 1` of `a + 2 + b`. -/
def q0 (a b : ℕ) : Fin (a + 2 + b) := ⟨a, by omega⟩

/-- The place `a + 1` of `a + 2 + b`. -/
def q1 (a b : ℕ) : Fin (a + 2 + b) := ⟨a + 1, by omega⟩

theorem collapse_val (i : Fin (a + 2 + b)) :
    (collapse a b i).val = if i.val ≤ a then i.val else i.val - 1 := by
  rw [collapse, layMap_val]; split_ifs <;> (try simp) <;> omega

theorem expand_val (i : Fin (a + 1 + b)) :
    (expand a b i).val = if i.val ≤ a then i.val else i.val + 1 := by
  rw [expand, layMap_val]; split_ifs <;> (try simp) <;> omega

theorem collapse_q0 : collapse a b (q0 a b) = pt a b := by ext; rw [collapse_val]; simp [q0]

theorem collapse_q1 : collapse a b (q1 a b) = pt a b := by ext; rw [collapse_val]; simp [q1]

theorem expand_pt : expand a b (pt a b) = q0 a b := by ext; rw [expand_val]; simp [q0]

theorem expand_collapse (i : Fin (a + 2 + b)) (hi : i ≠ q1 a b) : expand a b (collapse a b i) = i := by
  have : i.val ≠ a + 1 := fun h => hi (Fin.ext h)
  ext; rw [expand_val, collapse_val]; split_ifs <;> omega

/-- Two labels united: the fibres `u` and `v` become one, with the label of either. -/
def mergeLab (u v w : ℕ ⊕ I) : ℕ ⊕ I :=
  if w = u ∨ w = v then (if u.isRight then u else v) else w

/-- The labels after `cp^*` at the places `a, a + 1`. -/
def merge (g : Fin (a + 2 + b) → ℕ ⊕ I) : Fin (a + 1 + b) → ℕ ⊕ I :=
  fun k => mergeLab (g (q0 a b)) (g (q1 a b)) (g (expand a b k))

theorem mergeLab_eq {u v w₁ w₂ : ℕ ⊕ I} (h : mergeLab u v w₁ = mergeLab u v w₂) :
    w₁ = w₂ ∨ ((w₁ = u ∨ w₁ = v) ∧ (w₂ = u ∨ w₂ = v)) := by
  unfold mergeLab at h
  split_ifs at h with h1 h2 h3 h4 h4 h3 h4 h4 <;> first | tauto | (subst_vars; tauto)

theorem mergeLab_in {u v w : ℕ ⊕ I} (h : w = u ∨ w = v) :
    mergeLab u v w = if u.isRight then u else v := by
  simp [mergeLab, h]

theorem mergeLab_out {u v w : ℕ ⊕ I} (h : ¬ (w = u ∨ w = v)) : mergeLab u v w = w := by
  simp only [mergeLab, if_neg h]

theorem merge_collapse (g : Fin (a + 2 + b) → ℕ ⊕ I) (i : Fin (a + 2 + b)) :
    merge g (collapse a b i) = mergeLab (g (q0 a b)) (g (q1 a b)) (g i) := by
  simp only [merge]
  by_cases hi : i = q1 a b
  · subst hi
    rw [collapse_q1, expand_pt, mergeLab_in (Or.inl rfl), mergeLab_in (Or.inr rfl)]
  · rw [expand_collapse i hi]

theorem fits_merge (g : Fin (a + 2 + b) → ℕ ⊕ I) (y : Fin (a + 1 + b) → I) :
    Fits (y ∘ collapse a b) g ↔
      ¬ ((g (q0 a b)).isRight ∧ (g (q1 a b)).isRight ∧ g (q0 a b) ≠ g (q1 a b)) ∧
        Fits y (merge g) := by
  set u := g (q0 a b)
  set v := g (q1 a b)
  have ht : (if u.isRight then u else v) = u ∨ (if u.isRight then u else v) = v := by
    split_ifs <;> tauto
  constructor
  · rintro ⟨h1, h2⟩
    have inUV : ∀ i, (g i = u ∨ g i = v) → y (collapse a b i) = y (pt a b) := by
      rintro i (hi | hi)
      · rw [← collapse_q0]; exact h1 _ _ hi
      · rw [← collapse_q1 (a := a) (b := b)]; exact h1 _ _ hi
    have hyk : ∀ k, y k = y (collapse a b (expand a b k)) := fun k => by rw [collapse_expand]
    refine ⟨?_, fun k l hkl => ?_, fun k d hk => ?_⟩
    · rintro ⟨hu, hv, hne⟩
      obtain ⟨d, hd⟩ := Sum.isRight_iff.mp hu
      obtain ⟨d', hd'⟩ := Sum.isRight_iff.mp hv
      have e1 := h2 (q0 a b) d hd
      have e2 := h2 (q1 a b) d' hd'
      simp only [Function.comp_apply, collapse_q0, collapse_q1] at e1 e2
      exact hne (by rw [hd, hd', ← e1, ← e2])
    · rcases mergeLab_eq hkl with h | ⟨hk, hl⟩
      · rw [hyk k, hyk l]; exact h1 _ _ h
      · rw [hyk k, hyk l, inUV _ hk, inUV _ hl]
    · simp only [merge] at hk
      by_cases hin : g (expand a b k) = u ∨ g (expand a b k) = v
      · rw [mergeLab_in hin] at hk
        rw [hyk k, inUV _ hin]
        rcases ht with h | h <;> rw [h] at hk
        · have := h2 (q0 a b) d hk; simpa [collapse_q0] using this
        · have := h2 (q1 a b) d hk; simpa [collapse_q1] using this
      · rw [mergeLab_out hin] at hk
        rw [hyk k]; exact h2 _ _ hk
  · rintro ⟨hnb, h1, h2⟩
    refine ⟨fun i j hij => ?_, fun i d hi => ?_⟩
    · apply h1
      rw [merge_collapse, merge_collapse, hij]
    · apply h2
      rw [merge_collapse]
      by_cases hin : g i = u ∨ g i = v
      · rw [mergeLab_in hin]
        rcases hin with h | h
        · rw [← h, hi]; simp [← h, hi]
        · by_cases hu : u.isRight
          · rw [if_pos hu]
            have : u = v := by
              by_contra hne
              exact hnb ⟨hu, by rw [← h, hi]; rfl, hne⟩
            rw [this, ← h, hi]
          · rw [if_neg hu, ← h, hi]
      · rw [mergeLab_out hin, hi]

/-- The number that `cp^*` at the places `a, a + 1` contributes. -/
def cpAdjCoef (g : Fin (a + 2 + b) → ℕ ⊕ I) : ℂ :=
  if (g (q0 a b)).isRight ∧ (g (q1 a b)).isRight ∧ g (q0 a b) ≠ g (q1 a b) then (0 : ℂ) else 1

/-- The adjoint of the copying tensor at two adjacent places: the two places become one and their
fibres are united; the vector is zero if they carry two different labels. -/
theorem lay_cpAdj_spider (g : Fin (a + 2 + b) → ℕ ⊕ I) :
    lay a b ((cpM I)ᴴ : Mat I 1 2) * spider g = cpAdjCoef g • spider (merge g) := by
  unfold cpAdjCoef
  rw [lay_cpMH, pullOp_conjTranspose_mul]
  refine Matrix.ext fun y u => ?_
  simp only [spider, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, fits_merge g y]
  split_ifs <;> simp_all

end Spider

end SymPlGH.Paper.Coordinates
