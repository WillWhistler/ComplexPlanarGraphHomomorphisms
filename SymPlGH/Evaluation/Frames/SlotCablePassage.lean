module

public import SymPlGH.Evaluation.Frames.SlotReadersResolution
public import SymPlGH.Evaluation.Frames.RegularCentral
public import SymPlGH.Even.Record.ActionReaderLine
public import SymPlGH.Core.OpenedBaseColumn

/-!
# Merged lines pass a reference by the frame passage

See Lemma 13.19 (the frame multiplies slotwise using the symmetries to interleave the factors; moving
`γ_i(d)` from the left to the right of `Y` by `c_Y` equals passing `d` through `Y` and merging it into that same slot
there).

On a slot resolution `R`, write `m` for the compressed product, `γ_j(c)` for the compressed image of the
point `c` at the slot `j` and `ι_t = ιᴴ e_t` for the compression of the frame basis vector `t`.

* `linePass c' t' c t`: a code line carrying `c`, left of the frame vector `t`, passes the frame and
  carries `c'`, the frame becoming `t'` (the inverse of the frame passage through the line of the sort of
  `c`, zero between distinct sorts).
* `compSlotImage_pass`: `m(γ_j(c) ⊗ ι_t) = Σ linePass c' t' c t · m(ι_{t'} ⊗ γ_j(c'))` (from
  `compSlotCols_pass` and the commutation of the passage with the regular projection).
* `cablePass' x' t' x t`: the lines `x` pass the frame one after the other, the last line first.
* `lineProd_pass`: for lines merged into the slots `js`, with `Λ` their merges,
  `m(Λ(x) v ⊗ ι_t) = Σ cablePass' x' t' x t · Λ(x') m(v ⊗ ι_{t'})`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Even.Record
open scoped BigOperators Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- A fourfold finite sum can be reordered from `t, d, a, c` to `a, c, d, t`. -/
theorem sum_four_reorder {α : Type} [Fintype α] (f : α → α → α → α → ℂ) :
    ∑ t, ∑ d, ∑ a, ∑ c, f t d a c = ∑ a, ∑ c, ∑ d, ∑ t, f t d a c := by
  calc ∑ t, ∑ d, ∑ a, ∑ c, f t d a c = ∑ d, ∑ t, ∑ a, ∑ c, f t d a c := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ t, ∑ c, f t d a c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ t, f t d a c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ c, ∑ t, f t d a c := Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ t, f t d a c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **Right multiplication is a map of left modules** (associativity): `v (w u) = (v w) u`. -/
theorem SlotResolution.mul_columnTensor_assoc (v w u : Matrix (Fin k) Unit ℂ) :
    F.compMulOf sort R.ι * columnTensor v (F.compMulOf sort R.ι * columnTensor w u) =
      F.compMulOf sort R.ι * columnTensor (F.compMulOf sort R.ι * columnTensor v w) u := by
  ext i ⟨⟩
  simp only [Matrix.mul_apply, columnTensor_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  have key := fun a c d => R.compMulOf_assoc i a c d
  calc ∑ a, ∑ b, ∑ c, ∑ d, F.compMulOf sort R.ι i (a, b) * (v a () * (F.compMulOf sort R.ι b (c, d) *
          (w c () * u d ())))
      = ∑ a, ∑ c, ∑ d, v a () * w c () * u d () *
          ∑ t, F.compMulOf sort R.ι i (a, t) * F.compMulOf sort R.ι t (c, d) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ a, ∑ c, ∑ d, v a () * w c () * u d () *
          ∑ t, F.compMulOf sort R.ι i (t, d) * F.compMulOf sort R.ι t (a, c) := by
        simp only [key]
    _ = _ := by
        rw [sum_four_reorder]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring

/-- The compression `ιᴴ e_t` of a frame basis vector. -/
def SlotResolution.frameCol (t : F.Tup sort) : Matrix (Fin k) Unit ℂ :=
  Matrix.of fun r _ => star (R.ι t r)

/-- The inverse passage of the frame through the line of the code `s`: the line passes the frame from
its left to its right. -/
abbrev linePassOf (s : σ) : Matrix (F.Tup sort × F.X s) (F.X s × F.Tup sort) ℂ :=
  (F.framePassage (F.lineCarrier s) sort)ᴴ

/-- The passage of the merged images of the points of one code through the compressed frame vectors, in
matrix form. -/
theorem SlotResolution.compSlotCols_pass_frame (s : σ) (j : Fin (n + 2)) :
    F.compMulOf sort R.ι * (compSlotCols R s j ⊗ₖ R.ιᴴ) =
      F.compMulOf sort R.ι * (R.ιᴴ ⊗ₖ compSlotCols R s j) * linePassOf (F := F) (sort := sort) s := by
  have hcomm := congrArg Matrix.conjTranspose (R.comm (F.lineCarrier s))
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] at hcomm
  have hcD : (F.compPass (F.lineCarrier s) sort R.ι)ᴴ =
      (R.ιᴴ ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * linePassOf (F := F) (sort := sort) s *
        ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ R.ι) := by
    simp only [CodeFamily.compPass, linePassOf, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have split : compSlotCols R s j ⊗ₖ R.ιᴴ = (compSlotCols R s j ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
      ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ R.ιᴴ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have join : R.ιᴴ ⊗ₖ compSlotCols R s j = ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ compSlotCols R s j) *
      (R.ιᴴ ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have tail : ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ R.ι) * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ R.ιᴴ) =
      (1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (R.ι * R.ιᴴ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have head : (R.ιᴴ ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) =
      R.ιᴴ ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, R.iso, Matrix.one_mul]
  rw [split, ← Matrix.mul_assoc, compSlotCols_pass, hcD]
  simp only [Matrix.mul_assoc]
  rw [tail, ← hcomm, ← Matrix.mul_assoc (R.ιᴴ ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)), head, join]
  simp only [Matrix.mul_assoc, linePassOf]

variable (F sort) in
/-- **A code line passes the frame**: the line carrying `c`, left of the frame vector `t`, carries `c'`
right of the frame vector `t'`; zero between points of distinct codes. -/
def linePass (c' : F.Pt) (t' : F.Tup sort) (c : F.Pt) (t : F.Tup sort) : ℂ :=
  if h : c'.1 = c.1 then linePassOf (F := F) (sort := sort) c.1 (t', cast (congrArg F.X h) c'.2) (c.2, t)
  else 0

/-- **A merged point passes a compressed frame vector** (Lemma 13.19): `m(γ_j(c) ⊗ ι_t) = Σ linePass c' t' c t ·
m(ι_{t'} ⊗ γ_j(c'))`. -/
theorem SlotResolution.compSlotImage_pass (c : F.Pt) (j : Fin (n + 2)) (t : F.Tup sort) :
    F.compMulOf sort R.ι * columnTensor (F.compSlotImage sort R c j) (R.frameCol t) =
      ∑ c', ∑ t', F.linePass sort c' t' c t •
        (F.compMulOf sort R.ι * columnTensor (R.frameCol t') (F.compSlotImage sort R c' j)) := by
  obtain ⟨s, x⟩ := c
  ext i ⟨⟩
  have hi := congrFun (congrFun (R.compSlotCols_pass_frame s j) i) (x, t)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, compSlotCols_apply] at hi
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply, SlotResolution.frameCol,
    Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single s (fun s' _ hs' => Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun t' _ => by
      simp [linePass, hs']) (by simp)]
  simp only [linePass, cast_eq, dite_true]
  convert hi using 1
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.conjTranspose_apply, RCLike.star_def]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun x' _ => ?_
    simp only [Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [RCLike.star_def]
    ring

/-- A right multiplication applied to a vector is the product with the multiplier on the right. -/
theorem rightMul_apply_vec {Y : Type} [Fintype Y] [DecidableEq Y] (m : Matrix Y (Y × Y) ℂ)
    (u w : Matrix Y Unit ℂ) : (m * insertRightUnit u) * w = m * columnTensor w u := by
  ext i ⟨⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [mul_insertRightUnit_apply, columnTensor_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => by ring

/-- The column tensor is additive in its right factor. -/
theorem columnTensor_sum_right {Y Z ι' : Type} (v : Matrix Y Unit ℂ) (s : Finset ι')
    (w : ι' → Matrix Z Unit ℂ) : columnTensor v (∑ a ∈ s, w a) = ∑ a ∈ s, columnTensor v (w a) := by
  ext ⟨y, z⟩ ⟨⟩
  simp only [columnTensor_apply, Matrix.sum_apply, Finset.mul_sum]

/-- The column tensor is additive in its left factor. -/
theorem columnTensor_sum_left {Y Z ι' : Type} (v : Matrix Z Unit ℂ) (s : Finset ι')
    (w : ι' → Matrix Y Unit ℂ) : columnTensor (∑ a ∈ s, w a) v = ∑ a ∈ s, columnTensor (w a) v := by
  ext ⟨y, z⟩ ⟨⟩
  simp only [columnTensor_apply, Matrix.sum_apply, Finset.sum_mul]

variable (F sort) in
/-- **The lines `x` pass the frame one after the other**, the last line first: the lines carry `x'`
right of the frame vector `t'`. -/
def cablePass' : (p : ℕ) → (Fin p → F.Pt) → F.Tup sort → (Fin p → F.Pt) → F.Tup sort → ℂ
  | 0, _, t', _, t => if t' = t then 1 else 0
  | p + 1, x', t', x, t => ∑ t'', F.linePass sort (x' (Fin.last p)) t'' (x (Fin.last p)) t *
      cablePass' p (Fin.init x') t' (Fin.init x) t''

variable (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))

/-- **Merged lines pass a compressed frame vector** (Lemma 13.19): with `Λ` the merges of the lines `x`
into the slots `js`, `m(Λ(x) v ⊗ ι_t) = Σ cablePass' x' t' x t · Λ(x') m(v ⊗ ι_{t'})`. -/
theorem SlotResolution.lineProd_pass : ∀ {p : ℕ} (x : Fin p → F.Pt) (js : Fin p → Fin (n + 2))
    (v : Matrix (Fin k) Unit ℂ) (t : F.Tup sort),
    F.compMulOf sort R.ι * columnTensor ((R.slotReaders full).lineProd x js * v) (R.frameCol t) =
      ∑ x', ∑ t', F.cablePass' sort p x' t' x t •
        ((R.slotReaders full).lineProd x' js * (F.compMulOf sort R.ι * columnTensor v (R.frameCol t')))
  | 0, x, js, v, t => by
    rw [Fintype.sum_unique]
    simp only [cablePass', SlotReaders.lineProd_zero, Matrix.one_mul, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | p + 1, x, js, v, t => by
    have hz : ∀ c j (w : Matrix (Fin k) Unit ℂ), (R.slotReaders full).z c j * w =
        F.compMulOf sort R.ι * columnTensor w (F.compSlotImage sort R c j) :=
      fun c j w => rightMul_apply_vec _ _ _
    have ih := fun t'' => SlotResolution.lineProd_pass (Fin.init x) (Fin.init js) v t''
    rw [SlotReaders.lineProd_snoc, Matrix.mul_assoc, hz, ← R.mul_columnTensor_assoc, R.compSlotImage_pass]
    simp only [columnTensor_sum_right, columnTensor_smul_right, Matrix.mul_sum, Matrix.mul_smul]
    have step : ∀ c' t'', F.compMulOf sort R.ι * columnTensor ((R.slotReaders full).lineProd (Fin.init x)
        (Fin.init js) * v) (F.compMulOf sort R.ι * columnTensor (R.frameCol t'') (F.compSlotImage sort R c'
          (js (Fin.last p)))) = (R.slotReaders full).z c' (js (Fin.last p)) *
        (F.compMulOf sort R.ι * columnTensor ((R.slotReaders full).lineProd (Fin.init x) (Fin.init js) * v)
          (R.frameCol t'')) := fun c' t'' => by rw [R.mul_columnTensor_assoc, hz]
    simp only [step, ih, Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    rw [← (Fin.snocEquiv (fun _ => F.Pt)).sum_comp, Fintype.sum_prod_type]
    simp only [cablePass', Finset.sum_smul, SlotReaders.lineProd_snoc, Matrix.mul_assoc, Fin.snocEquiv_apply,
      Fin.snoc_last]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.sum_comm]
    simp only [Fin.init_snoc]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_comm

/-- **The compressed product of two compressed frame vectors** is the compression of their frame
product: `m (ιᴴ ⊗ ιᴴ) = ιᴴ m_frame`, the regular projection being central for the frame product. -/
theorem SlotResolution.compMulOf_frameCols :
    F.compMulOf sort R.ι * (R.ιᴴ ⊗ₖ R.ιᴴ) = R.ιᴴ * F.frameMul sort := by
  have hQ : R.ιᴴ * (R.ι * R.ιᴴ) = R.ιᴴ := by rw [← Matrix.mul_assoc, R.iso, Matrix.one_mul]
  have split : (R.ι ⊗ₖ R.ι) * (R.ιᴴ ⊗ₖ R.ιᴴ) =
      ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) *
        ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (R.ι * R.ιᴴ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [R.compMulOf_eq, Matrix.mul_assoc, split]
  calc R.ιᴴ * F.frameMul sort * (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) *
        ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (R.ι * R.ιᴴ)))
      = R.ιᴴ * (F.frameMul sort * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ))) *
        ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (R.ι * R.ιᴴ)) := by simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * (R.ι * R.ιᴴ) * (F.frameMul sort *
        ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (R.ι * R.ιᴴ))) := by
        rw [R.frameMul_regular_left]; simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * F.frameMul sort := by
        rw [R.frameMul_regular_right, hQ, ← Matrix.mul_assoc, hQ]

/-- The compressed multiplication of two frame columns is the combination of frame columns with the
    frame product coefficients. -/
theorem SlotResolution.mul_frameCol_frameCol (t₁ t₂ : F.Tup sort) :
    F.compMulOf sort R.ι * columnTensor (R.frameCol t₁) (R.frameCol t₂) =
      ∑ t, F.frameMul sort t (t₁, t₂) • R.frameCol t := by
  ext r ⟨⟩
  have hr := congrFun (congrFun R.compMulOf_frameCols r) (t₁, t₂)
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply] at hr
  simp only [Matrix.mul_apply, SlotResolution.frameCol, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact hr.trans (Finset.sum_congr rfl fun t _ => by ring)

/-- Merged lines act on the right factor of a product: `m(a ⊗ Λ(x) b) = Λ(x) m(a ⊗ b)`. -/
theorem SlotResolution.mul_lineProd_right : ∀ {p : ℕ} (x : Fin p → F.Pt) (js : Fin p → Fin (n + 2))
    (a b : Matrix (Fin k) Unit ℂ),
    F.compMulOf sort R.ι * columnTensor a ((R.slotReaders full).lineProd x js * b) =
      (R.slotReaders full).lineProd x js * (F.compMulOf sort R.ι * columnTensor a b)
  | 0, x, js, a, b => by simp only [SlotReaders.lineProd_zero, Matrix.one_mul]
  | p + 1, x, js, a, b => by
    have hz : ∀ c j (w : Matrix (Fin k) Unit ℂ), (R.slotReaders full).z c j * w =
        F.compMulOf sort R.ι * columnTensor w (F.compSlotImage sort R c j) :=
      fun c j w => rightMul_apply_vec _ _ _
    rw [SlotReaders.lineProd_snoc, Matrix.mul_assoc, hz, R.mul_columnTensor_assoc,
      SlotResolution.mul_lineProd_right (Fin.init x) (Fin.init js), Matrix.mul_assoc, hz]

end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.Evaluation.Frames.SlotReaders

variable {k : ℕ} {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  (S : SlotReaders k P Q)

/-- **The merges of concatenated blocks of lines**: the lines of the first block are merged first. -/
theorem lineProd_append {p₁ : ℕ} (x₁ : Fin p₁ → P) (j₁ : Fin p₁ → Q) :
    ∀ {p₂ : ℕ} (x₂ : Fin p₂ → P) (j₂ : Fin p₂ → Q),
      S.lineProd (Fin.append x₁ x₂) (Fin.append j₁ j₂) = S.lineProd x₂ j₂ * S.lineProd x₁ j₁
  | 0, x₂, j₂ => by
    rw [S.lineProd_zero x₂ j₂, Matrix.one_mul]
    congr 1 <;> funext i <;> simp [Fin.append_right_nil]
  | p₂ + 1, x₂, j₂ => by
    have hl : ∀ {α : Type} (u : Fin p₁ → α) (v : Fin (p₂ + 1) → α),
        Fin.append (m := p₁) (n := p₂ + 1) u v (Fin.last (p₁ + p₂)) = v (Fin.last p₂) := fun u v => by
      rw [show Fin.last (p₁ + p₂) = Fin.natAdd p₁ (Fin.last p₂) from Fin.ext rfl, Fin.append_right]
    have hi : ∀ {α : Type} (u : Fin p₁ → α) (v : Fin (p₂ + 1) → α),
        Fin.init (n := p₁ + p₂) (Fin.append (m := p₁) (n := p₂ + 1) u v) = Fin.append u (Fin.init v) :=
      fun u v => by
      rw [← Fin.snoc_init_self v, Fin.append_snoc, Fin.init_snoc, Fin.init_snoc]
    rw [S.lineProd_snoc (p := p₁ + p₂) (Fin.append (m := p₁) (n := p₂ + 1) x₁ x₂), hl, hl, hi, hi, lineProd_append x₁ j₁ (Fin.init x₂) (Fin.init j₂),
      S.lineProd_snoc x₂, Matrix.mul_assoc]

end SymPlGH.Evaluation.Frames.SlotReaders
