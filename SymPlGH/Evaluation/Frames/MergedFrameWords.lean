module

public import SymPlGH.Evaluation.Frames.MergedFramePassage

/-!
# Passages of a merged frame through words

See Lemma 13.19.

The passages of a merged frame `MF` through carriers (`MergedFrame.Passage`) combine as the passages through words.
Write `B_(y',y)` for the slice `v, u ↦ c((y', v), (u, y))` of a passage `c` (`passMat`) and `A_(y',y)` for the slice of
its frame passage (`frameSlice`). Then the regular projection `Q = ι ιᴴ` commutes with the frame slices, `B = ιᴴ A ι`,
the product law reads `B_(y',y) m = Σ_(y₁) m (B_(y',y₁) ⊗ B_(y₁,y))` and a merged line passes by
`B_(y',y) γ_j(c) = Σ_(c') linePass(y', c', c, y) γ_j(c')`.

* `Passage.unitP`: the passage through the empty carrier, nothing passes (`B = 1`);
* `Passage.tensor`: the passage through two carriers side by side, through the first and then through the second,
  `B_((y₁',y₂'),(z₁,z₂)) = B₂_(y₂',z₂) B₁_(y₁',z₁)`, the line passing the first carrier and then the second;
* `Passage.CableUnitary`: the cable of a passage is unitary (the lines keep their sorts while passing, and the cable
  has orthonormal rows);
* `Passage.Unitary`: the frame passage and the passage of a line have orthonormal rows, and a passing line keeps its
  sort; then the cable of the passage is unitary (`Passage.Unitary.cableUnitary`, contracting one line passage at a
  time, `sum_contract`), and the empty passage and the passage through two carriers of unitary passages are unitary
  (`Passage.unitP_unitary`, `Passage.Unitary.tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Matrix Kronecker

namespace MergedFrame

section Slices

variable {Y T₀ T₁ T₂ T₃ : Type} [Fintype Y] [DecidableEq Y] [Fintype T₁] [Fintype T₂]

/-- The slice of a passage of the frame at the carrier coordinates `(y', y)`. -/
def frameSlice (G : Matrix (Y × T₁) (T₂ × Y) ℂ) (y' y : Y) : Matrix T₁ T₂ ℂ := Matrix.of fun c b => G (y', c) (b, y)

/-- A slice of `G * (Q ⊗ₖ 1)`, entrywise. -/
theorem mul_kronecker_one_apply_slice (G : Matrix (Y × T₁) (T₂ × Y) ℂ) (Q : Matrix T₂ T₃ ℂ) (y' : Y) (c : T₁)
    (b : T₃) (y : Y) :
    (G * (Q ⊗ₖ (1 : Matrix Y Y ℂ))) (y', c) (b, y) = (frameSlice G y' y * Q) c b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_eq_single y (fun z _ h => by rw [kronecker_apply, Matrix.one_apply_ne h, mul_zero, mul_zero])
    (by simp), kronecker_apply, Matrix.one_apply_eq, mul_one]
  rfl

/-- A slice of `(1 ⊗ₖ Q) * G`, entrywise. -/
theorem one_kronecker_mul_apply_slice (G : Matrix (Y × T₁) (T₂ × Y) ℂ) (Q : Matrix T₀ T₁ ℂ) (y' : Y) (c : T₀)
    (b : T₂) (y : Y) :
    (((1 : Matrix Y Y ℂ) ⊗ₖ Q) * G) (y', c) (b, y) = (Q * frameSlice G y' y) c b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y' (fun y'' _ h => Finset.sum_eq_zero
    fun c' _ => by rw [kronecker_apply, Matrix.one_apply_ne (Ne.symm h), zero_mul, zero_mul]) (by simp),
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [kronecker_apply, Matrix.one_apply_eq, one_mul]
  rfl

/-- The frame slice of `(1 ⊗ₖ Q) * G`. -/
theorem frameSlice_one_kronecker_mul [Fintype T₀] (G : Matrix (Y × T₁) (T₂ × Y) ℂ) (Q : Matrix T₀ T₁ ℂ)
    (y' y : Y) : frameSlice (((1 : Matrix Y Y ℂ) ⊗ₖ Q) * G) y' y = Q * frameSlice G y' y := by
  ext c b
  exact one_kronecker_mul_apply_slice G Q y' c b y

/-- A slice of a passage compressed by `ι`. -/
theorem compress_apply_slice {k : ℕ} [Fintype T₀] (ι : Matrix T₀ (Fin k) ℂ) (G : Matrix (Y × T₀) (T₀ × Y) ℂ)
    (y' : Y) (v u : Fin k) (y : Y) :
    (((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * G * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) (y', v) (u, y) = (ιᴴ * frameSlice G y' y * ι) v u := by
  rw [mul_kronecker_one_apply_slice, frameSlice_one_kronecker_mul]

end Slices

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {MF : MergedFrame σ slots k}
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The slice of a passage of the regular part at the carrier coordinates `(y', y)`: `v, u ↦ c((y', v), (u, y))`. -/
def passMat (pass : Matrix (Y × Fin k) (Fin k × Y) ℂ) (y' y : Y) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun v u => pass (y', v) (u, y)

/-- **The product law of a passage in slices**: `B_(y',y) m = Σ_(y₁) m (B_(y',y₁) ⊗ B_(y₁,y))`. -/
theorem pass_mul_iff (mul : Matrix (Fin k) (Fin k × Fin k) ℂ) (pass : Matrix (Y × Fin k) (Fin k × Y) ℂ) :
    (∀ y' v x y y'', ∑ t, pass (y', v) (t, y) * mul t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, pass (y₁, s) (y'', y) * pass (y', t) (x, y₁) * mul v (t, s)) ↔
    ∀ y' y, passMat pass y' y * mul = ∑ y₁, mul * (passMat pass y' y₁ ⊗ₖ passMat pass y₁ y) := by
  have e : ∀ y' y v x y'', (passMat pass y' y * mul) v (x, y'') = ∑ t, pass (y', v) (t, y) * mul t (x, y'') :=
    fun _ _ _ _ _ => by simp only [Matrix.mul_apply, passMat, Matrix.of_apply]
  have e' : ∀ y' y v x y'', (∑ y₁, mul * (passMat pass y' y₁ ⊗ₖ passMat pass y₁ y)) v (x, y'') =
      ∑ y₁, ∑ s, ∑ t, pass (y₁, s) (y'', y) * pass (y', t) (x, y₁) * mul v (t, s) := fun y' y v x y'' => by
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, passMat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  constructor
  · intro h y' y
    ext v ⟨x, y''⟩
    rw [e, e', h]
  · intro h y' v x y y''
    rw [← e, ← e', h]

/-- **A merged line passes in slices**: `B_(y',y) γ_j(c) = Σ_(c') linePass(y', c', c, y) γ_j(c')`. -/
theorem image_pass_iff {P : Type} [Fintype P] (image : P → MF.Q → Matrix (Fin k) Unit ℂ)
    (pass : Matrix (Y × Fin k) (Fin k × Y) ℂ) (linePass : Y → P → P → Y → ℂ) :
    (∀ c j y, pass * columnTensor (image c j) (basisCol y) =
      ∑ y', ∑ c', linePass y' c' c y • columnTensor (basisCol y') (image c' j)) ↔
    ∀ c j y y', passMat pass y' y * image c j = ∑ c', linePass y' c' c y • image c' j := by
  have hl : ∀ c j y y' v, (pass * columnTensor (image c j) (basisCol y)) (y', v) () =
      (passMat pass y' y * image c j) v () := fun c j y y' v => by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply, basisCol, Matrix.of_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, passMat]
  have hr : ∀ c j y y' v, (∑ y'', ∑ c', linePass y'' c' c y • columnTensor (basisCol y'') (image c' j)) (y', v) () =
      (∑ c', linePass y' c' c y • image c' j) v () := fun c j y y' v => by
    simp only [Matrix.sum_apply, Matrix.smul_apply, columnTensor_apply, basisCol, Matrix.of_apply, smul_eq_mul,
      ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  constructor
  · intro h c j y y'
    ext v ⟨⟩
    rw [← hl, h, hr]
  · intro h c j y
    ext ⟨y', v⟩ ⟨⟩
    rw [hl, h, hr]

variable (P : MF.Passage Y)

/-- The slice of the frame passage of a passage. -/
abbrev Passage.slice (y' y : Y) : Matrix MF.T MF.T ℂ := frameSlice P.framePass y' y

/-- **The regular projection commutes with the slices of the frame passage.** -/
theorem Passage.slice_comm (y' y : Y) : P.slice y' y * (MF.ι * MF.ιᴴ) = (MF.ι * MF.ιᴴ) * P.slice y' y := by
  ext c b
  rw [← mul_kronecker_one_apply_slice, P.pass_regular, one_kronecker_mul_apply_slice]

/-- **The slices of a passage are the compressed slices of its frame passage**: `B = ιᴴ A ι`. -/
theorem Passage.passMat_eq (y' y : Y) : passMat P.pass y' y = MF.ιᴴ * P.slice y' y * MF.ι := by
  ext v u
  rw [← compress_apply_slice, ← P.pass_eq]
  rfl

/-- The passage matrices commute past the frame multiplication, summing over the middle colour. -/
theorem Passage.passMat_mul (y' y : Y) :
    passMat P.pass y' y * MF.Fr.mul = ∑ y₁, MF.Fr.mul * (passMat P.pass y' y₁ ⊗ₖ passMat P.pass y₁ y) :=
  (pass_mul_iff MF.Fr.mul P.pass).1 P.pass_mul y' y

/-- The passage matrices applied to a slot image expand in the slot images with the line passage
    coefficients. -/
theorem Passage.passMat_image (c : MF.P) (j : MF.Q) (y y' : Y) :
    passMat P.pass y' y * MF.image c j = ∑ c', P.linePass y' c' c y • MF.image c' j :=
  (image_pass_iff MF.image P.pass P.linePass).1 P.image_pass c j y y'

/-! ### The empty passage -/

variable (MF) in
/-- **The passage through the empty carrier**: nothing passes. -/
def Passage.unitP : MF.Passage Unit where
  pass := Matrix.of fun p q => if p.2 = q.1 then 1 else 0
  framePass := Matrix.of fun p q => if p.2 = q.1 then 1 else 0
  pass_regular := by
    ext ⟨⟨⟩, c⟩ ⟨b, ⟨⟩⟩
    rw [mul_kronecker_one_apply_slice, one_kronecker_mul_apply_slice]
    have h1 : frameSlice (Matrix.of fun (p : Unit × MF.T) (q : MF.T × Unit) => if p.2 = q.1 then (1 : ℂ) else 0)
        () () = 1 := by
      ext c b
      simp [frameSlice, Matrix.one_apply]
    rw [h1, Matrix.one_mul, Matrix.mul_one]
  pass_eq := by
    ext ⟨⟨⟩, v⟩ ⟨u, ⟨⟩⟩
    rw [compress_apply_slice]
    have h1 : frameSlice (Matrix.of fun (p : Unit × MF.T) (q : MF.T × Unit) => if p.2 = q.1 then (1 : ℂ) else 0)
        () () = 1 := by
      ext c b
      simp [frameSlice, Matrix.one_apply]
    rw [h1, Matrix.mul_one, MF.iso]
    simp [Matrix.one_apply]
  pass_mul := by
    refine (pass_mul_iff MF.Fr.mul _).2 fun y' y => ?_
    have h1 : ∀ y' y : Unit, passMat (Matrix.of fun (p : Unit × Fin k) (q : Fin k × Unit) =>
        if p.2 = q.1 then (1 : ℂ) else 0) y' y = 1 := fun _ _ => by
      ext v u
      simp [passMat, Matrix.one_apply]
    simp only [Fintype.sum_unique, h1, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  linePass _ c' c _ := if c' = c then 1 else 0
  image_pass := by
    refine (image_pass_iff MF.image _ _).2 fun c j y y' => ?_
    have h1 : ∀ y' y : Unit, passMat (Matrix.of fun (p : Unit × Fin k) (q : Fin k × Unit) =>
        if p.2 = q.1 then (1 : ℂ) else 0) y' y = 1 := fun _ _ => by
      ext v u
      simp [passMat, Matrix.one_apply]
    simp only [h1, Matrix.one_mul, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ### The passage through two carriers -/

variable {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- A slice of a tensor of passages is the product of the slices. -/
theorem slice_tensor (G₁ : Matrix (Y₁ × MF.T) (MF.T × Y₁) ℂ) (G₂ : Matrix (Y₂ × MF.T) (MF.T × Y₂) ℂ)
    (y₁' y₁ : Y₁) (y₂' y₂ : Y₂) :
    frameSlice (Matrix.of fun (p : (Y₁ × Y₂) × MF.T) (q : MF.T × (Y₁ × Y₂)) =>
        ∑ t, G₁ (p.1.1, t) (q.1, q.2.1) * G₂ (p.1.2, p.2) (t, q.2.2)) (y₁', y₂') (y₁, y₂) =
      frameSlice G₂ y₂' y₂ * frameSlice G₁ y₁' y₁ := by
  ext c b
  simp only [frameSlice, Matrix.of_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- The passage matrices of a tensor of passages are the products of the passage matrices. -/
theorem passMat_tensor (B₁ : Matrix (Y₁ × Fin k) (Fin k × Y₁) ℂ) (B₂ : Matrix (Y₂ × Fin k) (Fin k × Y₂) ℂ)
    (y₁' y₁ : Y₁) (y₂' y₂ : Y₂) :
    passMat (Matrix.of fun (p : (Y₁ × Y₂) × Fin k) (q : Fin k × (Y₁ × Y₂)) =>
        ∑ t, B₁ (p.1.1, t) (q.1, q.2.1) * B₂ (p.1.2, p.2) (t, q.2.2)) (y₁', y₂') (y₁, y₂) =
      passMat B₂ y₂' y₂ * passMat B₁ y₁' y₁ := by
  ext v u
  simp only [passMat, Matrix.of_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- **The passage through two carriers side by side** (Lemma 13.19): through the first carrier
and then through the second; the frame passages compose the same way, and a line passes the first carrier and then
the second. -/
def Passage.tensor (P₁ : MF.Passage Y₁) (P₂ : MF.Passage Y₂) : MF.Passage (Y₁ × Y₂) where
  pass := Matrix.of fun p q => ∑ t, P₁.pass (p.1.1, t) (q.1, q.2.1) * P₂.pass (p.1.2, p.2) (t, q.2.2)
  framePass := Matrix.of fun p q => ∑ t, P₁.framePass (p.1.1, t) (q.1, q.2.1) * P₂.framePass (p.1.2, p.2) (t, q.2.2)
  pass_regular := by
    ext ⟨⟨y₁', y₂'⟩, c⟩ ⟨b, ⟨y₁, y₂⟩⟩
    rw [mul_kronecker_one_apply_slice, one_kronecker_mul_apply_slice, slice_tensor, Matrix.mul_assoc, P₁.slice_comm,
      ← Matrix.mul_assoc, P₂.slice_comm, Matrix.mul_assoc]
  pass_eq := by
    ext ⟨⟨y₁', y₂'⟩, v⟩ ⟨u, ⟨y₁, y₂⟩⟩
    rw [compress_apply_slice, slice_tensor]
    show passMat (Matrix.of fun (p : (Y₁ × Y₂) × Fin k) (q : Fin k × (Y₁ × Y₂)) =>
        ∑ t, P₁.pass (p.1.1, t) (q.1, q.2.1) * P₂.pass (p.1.2, p.2) (t, q.2.2)) (y₁', y₂') (y₁, y₂) v u = _
    have key : MF.ιᴴ * P₂.slice y₂' y₂ * MF.ι * (MF.ιᴴ * P₁.slice y₁' y₁ * MF.ι) =
        MF.ιᴴ * (P₂.slice y₂' y₂ * P₁.slice y₁' y₁) * MF.ι :=
      calc MF.ιᴴ * P₂.slice y₂' y₂ * MF.ι * (MF.ιᴴ * P₁.slice y₁' y₁ * MF.ι)
          = MF.ιᴴ * P₂.slice y₂' y₂ * (P₁.slice y₁' y₁ * (MF.ι * MF.ιᴴ)) * MF.ι := by
            rw [P₁.slice_comm]
            simp only [Matrix.mul_assoc]
        _ = MF.ιᴴ * (P₂.slice y₂' y₂ * P₁.slice y₁' y₁) * MF.ι := by
            simp only [Matrix.mul_assoc]
            rw [MF.iso, Matrix.mul_one]
    rw [passMat_tensor, P₂.passMat_eq, P₁.passMat_eq, key]
  pass_mul := by
    refine (pass_mul_iff MF.Fr.mul _).2 fun y' y => ?_
    obtain ⟨y₁', y₂'⟩ := y'
    obtain ⟨y₁, y₂⟩ := y
    rw [passMat_tensor, Matrix.mul_assoc, P₁.passMat_mul, Matrix.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [← Matrix.mul_assoc, P₂.passMat_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, passMat_tensor, passMat_tensor]
  linePass y' c' c y := ∑ c₁, P₁.linePass y'.1 c₁ c y.1 * P₂.linePass y'.2 c' c₁ y.2
  image_pass := by
    refine (image_pass_iff MF.image _ _).2 fun c j y y' => ?_
    obtain ⟨y₁', y₂'⟩ := y'
    obtain ⟨y₁, y₂⟩ := y
    rw [passMat_tensor, Matrix.mul_assoc, P₁.passMat_image, Matrix.mul_sum]
    simp only [Matrix.mul_smul, P₂.passMat_image, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]

/-! ### Unitary passages -/

/-- A triple sum with the last two summations pulled to the front. -/
theorem sum_pull_two {A B C M : Type} [Fintype A] [Fintype B] [Fintype C] [AddCommMonoid M] (f : A → B → C → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- **Contracting with orthonormal rows**: when the rows of `X` and `X'` are orthogonal with norm `κ`, the products
through them contract to `κ` times the products of `F` and `F'`. -/
theorem sum_contract {S U₁ U₂ V : Type} [Fintype S] [DecidableEq S] [Fintype U₁] [Fintype U₂] [Fintype V]
    (X X' : S → U₁ → U₂ → ℂ) (F F' : S → V → ℂ) (κ : ℂ)
    (hX : ∀ s s', ∑ u₁, ∑ u₂, X s u₁ u₂ * star (X' s' u₁ u₂) = if s = s' then κ else 0) :
    ∑ u₁, ∑ u₂, ∑ v, (∑ s, X s u₁ u₂ * F s v) * star (∑ s', X' s' u₁ u₂ * F' s' v) =
      κ * ∑ s, ∑ v, F s v * star (F' s v) := by
  have e1 : ∀ u₁ u₂ v, (∑ s, X s u₁ u₂ * F s v) * star (∑ s', X' s' u₁ u₂ * F' s' v) =
      ∑ s, ∑ s', X s u₁ u₂ * star (X' s' u₁ u₂) * (F s v * star (F' s' v)) := fun u₁ u₂ v => by
    rw [star_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by rw [star_mul']; ring
  calc ∑ u₁, ∑ u₂, ∑ v, (∑ s, X s u₁ u₂ * F s v) * star (∑ s', X' s' u₁ u₂ * F' s' v)
      = ∑ u₁, ∑ u₂, ∑ v, ∑ s, ∑ s', X s u₁ u₂ * star (X' s' u₁ u₂) * (F s v * star (F' s' v)) := by
        simp only [e1]
    _ = ∑ u₁, ∑ u₂, ∑ s, ∑ s', ∑ v, X s u₁ u₂ * star (X' s' u₁ u₂) * (F s v * star (F' s' v)) :=
        Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => sum_pull_two _
    _ = ∑ u₁, ∑ s, ∑ s', ∑ u₂, ∑ v, X s u₁ u₂ * star (X' s' u₁ u₂) * (F s v * star (F' s' v)) :=
        Finset.sum_congr rfl fun u₁ _ => sum_pull_two _
    _ = ∑ s, ∑ s', ∑ u₁, ∑ u₂, ∑ v, X s u₁ u₂ * star (X' s' u₁ u₂) * (F s v * star (F' s' v)) :=
        sum_pull_two _
    _ = ∑ s, ∑ s', (∑ u₁, ∑ u₂, X s u₁ u₂ * star (X' s' u₁ u₂)) * ∑ v, F s v * star (F' s' v) := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
    _ = κ * ∑ s, ∑ v, F s v * star (F' s v) := by
        simp only [hX, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [Finset.mul_sum]

/-- **The cable of a passage is unitary**: the lines keep their sorts while passing, and the cable has orthonormal
rows. -/
structure Passage.CableUnitary (Pa : MF.Passage Y) : Prop where
  sorts : ∀ {p : ℕ} {y' : Y} {t' : MF.T} {x' : Fin p → MF.P} {t : MF.T} {x : Fin p → MF.P} {y : Y},
    Pa.cable p y' t' x' t x y ≠ 0 → ∀ l, MF.sortP (x' l) = MF.sortP (x l)
  rows : ∀ {p : ℕ} (y' y'' : Y) (t' t'' : MF.T) (x' x'' : Fin p → MF.P),
    ∑ t, ∑ x, ∑ y, Pa.cable p y' t' x' t x y * star (Pa.cable p y'' t'' x'' t x y) =
      if y' = y'' ∧ t' = t'' ∧ x' = x'' then 1 else 0

/-- **A unitary passage** (Lemma 13.19): the frame passage and the passage of a line have orthonormal rows, and a line
keeps its sort while passing. -/
structure Passage.Unitary (Pa : MF.Passage Y) : Prop where
  frame : ∀ (y' y'' : Y) (t' t'' : MF.T),
    ∑ t, ∑ y, Pa.framePass (y', t') (t, y) * star (Pa.framePass (y'', t'') (t, y)) =
      if y' = y'' ∧ t' = t'' then 1 else 0
  line : ∀ (y₁ y₂ : Y) (c' c'' : MF.P),
    ∑ c, ∑ y, Pa.linePass y₁ c' c y * star (Pa.linePass y₂ c'' c y) = if y₁ = y₂ ∧ c' = c'' then 1 else 0
  sorts : ∀ {y' : Y} {c' c : MF.P} {y : Y}, Pa.linePass y' c' c y ≠ 0 → MF.sortP c' = MF.sortP c

/-- The cable of a passage through `p + 1` letters splits off the last letter: it is the line
    passage of the last letter summed against the cable of the first `p` letters. -/
theorem Passage.cable_succ (Pa : MF.Passage Y) (p : ℕ) (y' : Y) (t' : MF.T) (x' : Fin (p + 1) → MF.P) (t : MF.T)
    (x : Fin (p + 1) → MF.P) (y : Y) :
    Pa.cable (p + 1) y' t' x' t x y = ∑ y₁, Pa.linePass y₁ (x' (Fin.last p)) (x (Fin.last p)) y *
      Pa.cable p y' t' (Fin.init x') t (Fin.init x) y₁ := rfl

/-- **The cable of a unitary passage is unitary.** -/
theorem Passage.Unitary.cableUnitary {Pa : MF.Passage Y} (h : Pa.Unitary) : Pa.CableUnitary where
  sorts := by
    intro p
    induction p with
    | zero => exact fun _ l => l.elim0
    | succ p ih =>
      intro y' t' x' t x y hc l
      rw [Pa.cable_succ] at hc
      obtain ⟨y₁, -, hy₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      have h1 := left_ne_zero_of_mul hy₁
      have h2 := right_ne_zero_of_mul hy₁
      cases l using Fin.lastCases with
      | last => exact h.sorts h1
      | cast i => exact ih h2 i
  rows := by
    intro p
    induction p with
    | zero =>
      intro y' y'' t' t'' x' x''
      have hx : x' = x'' := Subsingleton.elim _ _
      simp only [Passage.cable, Fintype.sum_unique, hx, and_true]
      exact h.frame y' y'' t' t''
    | succ p ih =>
      intro y' y'' t' t'' x' x''
      have hsplit : ∀ f : (Fin (p + 1) → MF.P) → ℂ, ∑ x, f x = ∑ w, ∑ c, f (Fin.snoc w c) := fun f => by
        rw [← (Fin.snocEquiv (fun _ => MF.P)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        rfl
      simp only [hsplit, Pa.cable_succ, Fin.init_snoc, Fin.snoc_last]
      have key : ∀ t (w : Fin p → MF.P), ∑ c, ∑ y, (∑ y₁, Pa.linePass y₁ (x' (Fin.last p)) c y *
            Pa.cable p y' t' (Fin.init x') t w y₁) *
          star (∑ y₂, Pa.linePass y₂ (x'' (Fin.last p)) c y * Pa.cable p y'' t'' (Fin.init x'') t w y₂) =
          (if x' (Fin.last p) = x'' (Fin.last p) then 1 else 0) *
            ∑ y₁, Pa.cable p y' t' (Fin.init x') t w y₁ * star (Pa.cable p y'' t'' (Fin.init x'') t w y₁) := by
        intro t w
        have hc := sum_contract (S := Y) (U₁ := MF.P) (U₂ := Y) (V := Unit)
          (fun y₁ c y => Pa.linePass y₁ (x' (Fin.last p)) c y) (fun y₂ c y => Pa.linePass y₂ (x'' (Fin.last p)) c y)
          (fun y₁ _ => Pa.cable p y' t' (Fin.init x') t w y₁) (fun y₂ _ => Pa.cable p y'' t'' (Fin.init x'') t w y₂)
          (if x' (Fin.last p) = x'' (Fin.last p) then 1 else 0) (fun y₁ y₂ => by
            simp only [h.line]
            by_cases hy : y₁ = y₂ <;> by_cases ha : x' (Fin.last p) = x'' (Fin.last p) <;> simp [hy, ha])
        simp only [Fintype.sum_unique] at hc
        exact hc
      simp only [key, ← Finset.mul_sum]
      rw [ih]
      have hx : x' = x'' ↔ (Fin.init x' = Fin.init x'' ∧ x' (Fin.last p) = x'' (Fin.last p)) :=
        ⟨fun e => e ▸ ⟨rfl, rfl⟩, fun e => by rw [← Fin.snoc_init_self x', ← Fin.snoc_init_self x'', e.1, e.2]⟩
      by_cases ha : x' (Fin.last p) = x'' (Fin.last p)
      · by_cases hb : y' = y'' ∧ t' = t'' ∧ Fin.init x' = Fin.init x''
        · rw [ite_eq_left ha, ite_eq_left hb, one_mul, ite_eq_left ⟨hb.1, hb.2.1, hx.2 ⟨hb.2.2, ha⟩⟩]
        · rw [ite_eq_left ha, ite_eq_right hb, one_mul,
            ite_eq_right (fun e => hb ⟨e.1, e.2.1, (hx.1 e.2.2).1⟩)]
      · rw [ite_eq_right ha, zero_mul, ite_eq_right (fun e => ha (hx.1 e.2.2).2)]

/-- **The passage through two carriers of unitary passages is unitary.** -/
theorem Passage.Unitary.tensor {P₁ : MF.Passage Y₁} {P₂ : MF.Passage Y₂} (h₁ : P₁.Unitary) (h₂ : P₂.Unitary) :
    (P₁.tensor P₂).Unitary where
  frame y' y'' t' t'' := by
    obtain ⟨y₁', y₂'⟩ := y'
    obtain ⟨y₁'', y₂''⟩ := y''
    simp only [Passage.tensor, Matrix.of_apply, Fintype.sum_prod_type]
    rw [sum_contract (fun s t z₁ => P₁.framePass (y₁', s) (t, z₁)) (fun s t z₁ => P₁.framePass (y₁'', s) (t, z₁))
      (fun s z₂ => P₂.framePass (y₂', t') (s, z₂)) (fun s z₂ => P₂.framePass (y₂'', t'') (s, z₂))
      (if y₁' = y₁'' then 1 else 0) (fun s s' => by
        rw [h₁.frame]
        by_cases hy : y₁' = y₁'' <;> by_cases hs : s = s' <;> simp [hy, hs]), h₂.frame]
    rw [ite_zero_mul_ite_zero, mul_one]
    simp only [Prod.mk.injEq, and_assoc]
  line y₁ y₂ c' c'' := by
    obtain ⟨y₁', y₂'⟩ := y₁
    obtain ⟨y₁'', y₂''⟩ := y₂
    simp only [Passage.tensor, Fintype.sum_prod_type]
    rw [sum_contract (fun c₁ c z₁ => P₁.linePass y₁' c₁ c z₁) (fun c₁ c z₁ => P₁.linePass y₁'' c₁ c z₁)
      (fun c₁ z₂ => P₂.linePass y₂' c' c₁ z₂) (fun c₁ z₂ => P₂.linePass y₂'' c'' c₁ z₂)
      (if y₁' = y₁'' then 1 else 0) (fun c₁ c₂ => by
        rw [h₁.line]
        by_cases hy : y₁' = y₁'' <;> by_cases hc : c₁ = c₂ <;> simp [hy, hc]), h₂.line]
    rw [ite_zero_mul_ite_zero, mul_one]
    simp only [Prod.mk.injEq, and_assoc]
  sorts {y' c' c y} h := by
    obtain ⟨c₁, -, hc₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (h₂.sorts (right_ne_zero_of_mul hc₁)).trans (h₁.sorts (left_ne_zero_of_mul hc₁))

end MergedFrame

end SymPlGH.Evaluation.Frames
