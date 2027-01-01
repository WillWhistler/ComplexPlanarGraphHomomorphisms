module

public import SymPlGH.Evaluation.Frames.MergedFrameLaws

/-!
# Passages of a merged frame through carriers

See Lemma 13.19 (moving `γ_i(d)` from the left to the right of `Y` by `c_Y` equals passing
`d` through `Y` and merging it into that same slot there; a reference with its block passes by cabling and
restricting, if the passages respect the generating operations of the frame, including the crossings between
slots).

A **passage** of a merged frame `MF` through a carrier with coordinates `Y` (`MergedFrame.Passage`) is the passage
`pass` of the regular part: the compression of a passage `framePass` of the full frame commuting with the regular
projection, multiplicative for the product of the regular part, through which a merged line passes by the passage
`linePass` of the line. The letters of `MergedFrame.Letters` are passages (`Letters.passage`). Write `c` for `pass`,
`e_y` for the basis vectors of `Y` and `ι_t` for the compressed frame vectors.

* `Passage.frameCol_pass`: `c(ι_t ⊗ e_y) = Σ framePass(y', t'; t, y) · e_{y'} ⊗ ι_{t'}`;
* `Passage.mul_vec`: when `c(b ⊗ e_y) = Σ e_{y₁} ⊗ B_{y₁}` and `c(a ⊗ e_{y₁}) = Σ e_{y'} ⊗ A_{y' y₁}`, then
  `c(m(a ⊗ b) ⊗ e_y) = Σ e_{y'} ⊗ m(A_{y' y₁} ⊗ B_{y₁})`;
* `Passage.cable`: the lines `x` pass the carrier one after the other, the last line first, and then the frame
  passes it;
* `Passage.lineProd_pass`: `c(Λ(x) ι_t ⊗ e_y) = Σ cable y' t' x' t x y · e_{y'} ⊗ Λ(x') ι_{t'}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Matrix Kronecker

namespace MergedFrame

/-- A triple finite sum can be cyclically reordered. -/
theorem sum_rot3 {α β γ M : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (g : α → β → γ → M) : ∑ a, ∑ b, ∑ c, g a b c = ∑ c, ∑ a, ∑ b, g a b c := by
  calc ∑ a, ∑ b, ∑ c, g a b c = ∑ a, ∑ c, ∑ b, g a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} (MF : MergedFrame σ slots k)

/-- **A passage of the frame through a carrier** (Lemma 13.19): the passage `pass` of the regular part through the
carrier with coordinates `Y`, at `((y', v), (u, y))`, is the compression of a passage `framePass` of the full frame
commuting with the regular projection; it is multiplicative for the product of the regular part; and a merged line
passes it by the passage `linePass` of the line through the carrier, staying merged into the same place. -/
structure Passage (Y : Type) [Fintype Y] [DecidableEq Y] where
  /-- The passage of the regular part. -/
  pass : Matrix (Y × Fin k) (Fin k × Y) ℂ
  /-- The passage of the full frame. -/
  framePass : Matrix (Y × MF.T) (MF.T × Y) ℂ
  pass_regular : framePass * ((MF.ι * MF.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
    ((1 : Matrix Y Y ℂ) ⊗ₖ (MF.ι * MF.ιᴴ)) * framePass
  pass_eq : pass = ((1 : Matrix Y Y ℂ) ⊗ₖ MF.ιᴴ) * framePass * (MF.ι ⊗ₖ (1 : Matrix Y Y ℂ))
  pass_mul : ∀ y' v x y y'', ∑ t, pass (y', v) (t, y) * MF.Fr.mul t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, pass (y₁, s) (y'', y) * pass (y', t) (x, y₁) * MF.Fr.mul v (t, s)
  /-- The passage of a line through the carrier: the line carrying `c` left of `y` carries `c'` right of `y'`. -/
  linePass : Y → MF.P → MF.P → Y → ℂ
  /-- **A merged line passes the carrier** (Lemma 13.19). -/
  image_pass : ∀ c j y, pass * columnTensor (MF.image c j) (basisCol y) =
    ∑ y', ∑ c', linePass y' c' c y • columnTensor (basisCol y') (MF.image c' j)

variable {MF} {Y : Type} [Fintype Y] [DecidableEq Y] (Pa : MF.Passage Y)

/-- **A compressed frame vector passes the carrier**: `c(ι_t ⊗ e_y) = Σ framePass(y', t'; t, y) · e_{y'} ⊗ ι_{t'}`. -/
theorem Passage.frameCol_pass (t : MF.T) (y : Y) :
    Pa.pass * columnTensor (MF.frameCol t) (basisCol y) =
      ∑ y', ∑ t', Pa.framePass (y', t') (t, y) • columnTensor (basisCol y') (MF.frameCol t') := by
  have hcomm := Pa.pass_regular
  calc Pa.pass * columnTensor (MF.frameCol t) (basisCol y)
      = ((1 : Matrix Y Y ℂ) ⊗ₖ MF.ιᴴ) * Pa.framePass *
          (((MF.ι * MF.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * columnTensor (basisCol t) (basisCol y)) := by
        rw [kronecker_mul_columnTensor, Matrix.one_mul, MF.frameCol_eq_basis, Pa.pass_eq, Matrix.mul_assoc,
          kronecker_mul_columnTensor, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (MF.ιᴴ * (MF.ι * MF.ιᴴ))) *
          (Pa.framePass * columnTensor (basisCol t) (basisCol y)) := by
        rw [← Matrix.mul_assoc _ ((MF.ι * MF.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)), Matrix.mul_assoc _ Pa.framePass,
          hcomm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.mul_assoc MF.ιᴴ, MF.iso, Matrix.one_mul, mul_colTensor_basis,
          col_eq_sum_colTensor (Matrix.of fun i (_ : Unit) => Pa.framePass i (t, y))]
        simp only [Matrix.of_apply, Matrix.mul_sum, Matrix.mul_smul, kronecker_mul_columnTensor, Matrix.one_mul,
          ← MF.frameCol_eq_basis]

/-- **The product law of the passage, on vectors**: when `c(b ⊗ e_y) = Σ e_{y₁} ⊗ B_{y₁}` and
`c(a ⊗ e_{y₁}) = Σ e_{y'} ⊗ A_{y' y₁}`, then `c(m(a ⊗ b) ⊗ e_y) = Σ e_{y'} ⊗ m(A_{y' y₁} ⊗ B_{y₁})`. -/
theorem Passage.mul_vec (a b : Matrix (Fin k) Unit ℂ) (y : Y)
    (A : Y → Y → Matrix (Fin k) Unit ℂ) (B : Y → Matrix (Fin k) Unit ℂ)
    (hb : Pa.pass * columnTensor b (basisCol y) = ∑ y₁, columnTensor (basisCol y₁) (B y₁))
    (ha : ∀ y₁, Pa.pass * columnTensor a (basisCol y₁) = ∑ y', columnTensor (basisCol y') (A y' y₁)) :
    Pa.pass * columnTensor (MF.Fr.mul * columnTensor a b) (basisCol y) =
      ∑ y₁, ∑ y', columnTensor (basisCol y') (MF.Fr.mul * columnTensor (A y' y₁) (B y₁)) := by
  have slice : ∀ (V : Y → Matrix (Fin k) Unit ℂ) (y₀ : Y) (s : Fin k),
      (∑ y₁, columnTensor (basisCol y₁) (V y₁)) (y₀, s) () = V y₀ s () := fun V y₀ s => by
    simp [Matrix.sum_apply, columnTensor_apply, basisCol]
  have hb' := fun y₁ s => (congrFun (congrFun hb (y₁, s)) ()).trans (slice B y₁ s)
  have ha' := fun y₁ y' t => (congrFun (congrFun (ha y₁) (y', t)) ()).trans (slice (fun y' => A y' y₁) y' t)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply, basisCol, Matrix.of_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hb' ha'
  ext ⟨y'', v⟩ ⟨⟩
  have hm := fun x z => Pa.pass_mul y'' v x y z
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply, basisCol, Matrix.of_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.sum_apply]
  simp only [← hb', ← ha', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have lhs : ∑ t, Pa.pass (y'', v) (t, y) * ∑ x, ∑ z, MF.Fr.mul t (x, z) * (a x () * b z ()) =
      ∑ x, ∑ z, a x () * b z () * ∑ t, Pa.pass (y'', v) (t, y) * MF.Fr.mul t (x, z) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => by ring
  rw [lhs]
  simp only [hm, Finset.mul_sum, Finset.sum_mul]
  calc ∑ x, ∑ z, ∑ y₁, ∑ s, ∑ t', a x () * b z () * (Pa.pass (y₁, s) (z, y) *
          Pa.pass (y'', t') (x, y₁) * MF.Fr.mul v (t', s))
      = ∑ x, ∑ z, ∑ y₁, ∑ t', ∑ s, MF.Fr.mul v (t', s) *
          (Pa.pass (y'', t') (x, y₁) * a x ()) * (Pa.pass (y₁, s) (z, y) * b z ()) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ y₁, ∑ t', ∑ s, ∑ x, ∑ z, MF.Fr.mul v (t', s) *
          (Pa.pass (y'', t') (x, y₁) * a x ()) * (Pa.pass (y₁, s) (z, y) * b z ()) := by
        rw [sum_rot3]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [sum_rot3]
        refine Finset.sum_congr rfl fun t' _ => ?_
        rw [sum_rot3]
    _ = _ := by
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring

/-- **The lines `x` pass the carrier** one after the other, the last line first, and then the frame passes it: the
lines carry `x'`, the frame `t'`, the carrier coordinate becomes `y'`. -/
def Passage.cable : (p : ℕ) → Y → MF.T → (Fin p → MF.P) → MF.T → (Fin p → MF.P) → Y → ℂ
  | 0, y', t', _, t, _, y => Pa.framePass (y', t') (t, y)
  | p + 1, y', t', x', t, x, y => ∑ y₁, Pa.linePass y₁ (x' (Fin.last p)) (x (Fin.last p)) y *
      Passage.cable p y' t' (Fin.init x') t (Fin.init x) y₁

/-- **A reference with merged lines passes the carrier** (Lemma 13.19): `c(Λ(x) ι_t ⊗ e_y) = Σ cable ·
e_{y'} ⊗ Λ(x') ι_{t'}`. -/
theorem Passage.lineProd_pass : ∀ {p : ℕ} (x : Fin p → MF.P) (js : Fin p → MF.Q) (t : MF.T) (y : Y),
    Pa.pass * columnTensor (MF.merges.lineProd x js * MF.frameCol t) (basisCol y) =
      ∑ y', ∑ x', ∑ t', Pa.cable p y' t' x' t x y •
        columnTensor (basisCol y') (MF.merges.lineProd x' js * MF.frameCol t')
  | 0, x, js, t, y => by
    simp only [LineMerges.lineProd_zero, Matrix.one_mul, Fintype.sum_unique, Passage.cable]
    exact Pa.frameCol_pass t y
  | p + 1, x, js, t, y => by
    have hb : Pa.pass * columnTensor (MF.image (x (Fin.last p)) (js (Fin.last p))) (basisCol y) =
        ∑ y₁, columnTensor (basisCol y₁) (∑ c', Pa.linePass y₁ c' (x (Fin.last p)) y •
          MF.image c' (js (Fin.last p))) := by
      rw [Pa.image_pass]
      simp only [colTensor_sum_right, colTensor_smul_right]
    have ha : ∀ y₁, Pa.pass * columnTensor (MF.merges.lineProd (Fin.init x) (Fin.init js) * MF.frameCol t)
        (basisCol y₁) = ∑ y', columnTensor (basisCol y') (∑ x', ∑ t',
          Pa.cable p y' t' x' t (Fin.init x) y₁ • (MF.merges.lineProd x' (Fin.init js) * MF.frameCol t')) :=
      fun y₁ => by
      rw [Passage.lineProd_pass (Fin.init x) (Fin.init js) t y₁]
      simp only [colTensor_sum_right, colTensor_smul_right]
    rw [LineMerges.lineProd_snoc, merges_z_apply, Matrix.mul_assoc, z_mul, Pa.mul_vec _ _ y _ _ hb ha]
    simp only [colTensor_sum_left, colTensor_sum_right, colTensor_smul_left, colTensor_smul_right,
      Matrix.mul_sum, Matrix.mul_smul, ← MF.z_mul, ← Matrix.mul_assoc, Finset.smul_sum, smul_smul]
    have hi : ∀ (c : MF.P) (w : Fin p → MF.P), Fin.init ((Fin.snocEquiv fun _ => MF.P) (c, w)) = w :=
      fun c w => by funext i; simp [Fin.snocEquiv, Fin.init]
    have hR : ∀ y', ∑ x', ∑ t', Pa.cable (p + 1) y' t' x' t x y •
        columnTensor (basisCol y') (MF.merges.lineProd x' js * MF.frameCol t') =
        ∑ c', ∑ x', ∑ t', ∑ y₁, (Pa.linePass y₁ c' (x (Fin.last p)) y *
          Pa.cable p y' t' x' t (Fin.init x) y₁) • columnTensor (basisCol y')
            (MF.z c' (js (Fin.last p)) * MF.merges.lineProd x' (Fin.init js) * MF.frameCol t') := fun y' => by
      rw [← (Fin.snocEquiv (fun _ => MF.P)).sum_comp, Fintype.sum_prod_type]
      simp only [Passage.cable, Finset.sum_smul, LineMerges.lineProd_snoc, merges_z_apply, Fin.snocEquiv_apply,
        Fin.snoc_last, hi, Fin.init_snoc]
    simp only [hR]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_comm]

variable (MF) in
/-- **The letters are passages** of the frame. -/
def Letters.passage {letters : ℕ} {dim : Fin letters → ℕ} (LT : MF.Letters letters dim) (a : Fin letters) :
    MF.Passage (Fin (dim a)) where
  pass := LT.Lt.pass a
  framePass := LT.framePass a
  pass_regular := LT.pass_regular a
  pass_eq := LT.pass_eq a
  pass_mul := LT.Lt.pass_mul a
  linePass := LT.linePassLetter a
  image_pass := LT.image_passLetter a

end MergedFrame

end SymPlGH.Evaluation.Frames
