module

public import SymPlGH.Evaluation.Odd.Fine.FrameSlotConj
public import SymPlGH.Evaluation.Odd.Structure.PositionLaws

/-!
# The slot action on the corner (Section 44)

Lemma 13.27 (`α_g`, moving factor `i` to `g_s(i)`, is a unitary algebra automorphism), Lemma 15.16 (the
specified slot is moved to the last place; the argument also works for one slot of each sort kept last
together).

At a slot resolution `R` and coordinates `V` of a corner of the reference with `V Vᴴ = 1`:

* `cornerSlotMat`: the slot action read in the coordinates of the corner, `Vᴴ α_g V`, a unitary
  (`cornerSlotMat_adj_mul`, `cornerSlotMat_mul_adj`);
* `cornerSlotAut`: **the slot action as a star automorphism of the corner**, `x ↦ (Vᴴ α_g V) x (Vᴴ α_g V)ᴴ`; the
  reference is carried to itself because `α_g` is an automorphism of the product (`conj_intertwines`); it composes as
  the slot permutations (`cornerSlotMat_mul`, `cornerSlotAut_mul`, `cornerSlotAut_one`);
* `OuterOpening.cornerSlotAut_cornerPos`: **the slot action moves the positions in the corner**, the position at the
  slot `i` to the position at `g(i)` (`slotAct_position`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (h_vv : V * Vᴴ = 1)

/-- **The slot action in the coordinates of the corner**: `Vᴴ α_g V`. -/
def cornerSlotMat (V : Matrix (Fin k) (Fin r) ℂ) (g : SlotPerm (F.slotCount sort)) : Matrix (Fin r) (Fin r) ℂ :=
  Vᴴ * R.α g * V

include hV h_vv in
/-- The corner slot matrix is an isometry. -/
theorem cornerSlotMat_adj_mul (g : SlotPerm (F.slotCount sort)) :
    (cornerSlotMat R V g)ᴴ * cornerSlotMat R V g = 1 := by
  simp only [cornerSlotMat, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V Vᴴ, h_vv, Matrix.one_mul, ← Matrix.mul_assoc (R.α g)ᴴ (R.α g), slotAct_adj_mul R g,
    Matrix.one_mul, hV.iso]

include hV h_vv in
/-- The corner slot matrix is a coisometry. -/
theorem cornerSlotMat_mul_adj (g : SlotPerm (F.slotCount sort)) :
    cornerSlotMat R V g * (cornerSlotMat R V g)ᴴ = 1 := by
  simp only [cornerSlotMat, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V Vᴴ, h_vv, Matrix.one_mul, ← Matrix.mul_assoc (R.α g) (R.α g)ᴴ, R.α_unitary g,
    Matrix.one_mul, hV.iso]

include h_vv in
/-- The slot conjugate of the compression of an element of the reference is the compression of its conjugate:
`(Vᴴ α V) (Vᴴ T V) (Vᴴ α V)ᴴ = Vᴴ (α T αᴴ) V`. -/
theorem cornerSlotMat_conj (g : SlotPerm (F.slotCount sort)) (T : Matrix (Fin k) (Fin k) ℂ) :
    cornerSlotMat R V g * (Vᴴ * T * V) * (cornerSlotMat R V g)ᴴ = Vᴴ * (R.α g * T * (R.α g)ᴴ) * V := by
  simp only [cornerSlotMat, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V Vᴴ, h_vv, Matrix.one_mul, ← Matrix.mul_assoc V Vᴴ, h_vv, Matrix.one_mul]

include h_vv in
/-- The inverse slot conjugate of the compression of an element of the reference:
`(Vᴴ α V)ᴴ (Vᴴ T V) (Vᴴ α V) = Vᴴ (αᴴ T α) V`. -/
theorem cornerSlotMat_conj_adj (g : SlotPerm (F.slotCount sort)) (T : Matrix (Fin k) (Fin k) ℂ) :
    (cornerSlotMat R V g)ᴴ * (Vᴴ * T * V) * cornerSlotMat R V g = Vᴴ * ((R.α g)ᴴ * T * R.α g) * V := by
  simp only [cornerSlotMat, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V Vᴴ, h_vv, Matrix.one_mul, ← Matrix.mul_assoc V Vᴴ, h_vv, Matrix.one_mul]

include h_vv in
/-- Conjugation by the corner slot matrix preserves the corner algebra. -/
theorem cornerSlotMat_mem {g : SlotPerm (F.slotCount sort)} {x : Matrix (Fin r) (Fin r) ℂ}
    (hx : x ∈ cornerAlg hV) : cornerSlotMat R V g * x * (cornerSlotMat R V g)ᴴ ∈ cornerAlg hV := by
  obtain ⟨T, hT, rfl⟩ := (mem_cornerAlg hV).mp hx
  rw [cornerSlotMat_conj R h_vv]
  refine (mem_cornerAlg hV).mpr ⟨_, ?_, rfl⟩
  have h := conj_intertwines (α := (R.α g)ᴴ) (by rw [conjTranspose_conjTranspose]; exact R.α_unitary g)
    (by rw [conjTranspose_conjTranspose]; exact slotAct_adj_mul R g)
    (adj_mul_of_mul (slotAct_adj_mul R g) (R.α_unitary g) (slotAct_mul_hom R g)) hT
  rw [conjTranspose_conjTranspose] at h
  exact h

include h_vv in
/-- Conjugation by the adjoint corner slot matrix preserves the corner algebra. -/
theorem cornerSlotMat_adj_mem {g : SlotPerm (F.slotCount sort)} {x : Matrix (Fin r) (Fin r) ℂ}
    (hx : x ∈ cornerAlg hV) : (cornerSlotMat R V g)ᴴ * x * cornerSlotMat R V g ∈ cornerAlg hV := by
  obtain ⟨T, hT, rfl⟩ := (mem_cornerAlg hV).mp hx
  rw [cornerSlotMat_conj_adj R h_vv]
  exact (mem_cornerAlg hV).mpr
    ⟨_, conj_intertwines (slotAct_adj_mul R g) (R.α_unitary g) (slotAct_mul_hom R g) hT, rfl⟩

/-- **The slot action as a star automorphism of the corner** (Lemma 13.27): `x ↦ (Vᴴ α_g V) x (Vᴴ α_g V)ᴴ`. -/
def cornerSlotAut (g : SlotPerm (F.slotCount sort)) : cornerAlg hV ≃⋆ₐ[ℂ] cornerAlg hV where
  toFun x := ⟨cornerSlotMat R V g * x * (cornerSlotMat R V g)ᴴ, cornerSlotMat_mem R hV h_vv x.2⟩
  invFun x := ⟨(cornerSlotMat R V g)ᴴ * x * cornerSlotMat R V g, cornerSlotMat_adj_mem R hV h_vv x.2⟩
  left_inv x := Subtype.ext (by
    change (cornerSlotMat R V g)ᴴ * (cornerSlotMat R V g * x * (cornerSlotMat R V g)ᴴ) * cornerSlotMat R V g = x
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (cornerSlotMat R V g)ᴴ, cornerSlotMat_adj_mul R hV h_vv, Matrix.one_mul,
      Matrix.mul_one])
  right_inv x := Subtype.ext (by
    change cornerSlotMat R V g * ((cornerSlotMat R V g)ᴴ * x * cornerSlotMat R V g) * (cornerSlotMat R V g)ᴴ = x
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (cornerSlotMat R V g), cornerSlotMat_mul_adj R hV h_vv, Matrix.one_mul,
      Matrix.mul_one])
  map_mul' x y := Subtype.ext (by
    change cornerSlotMat R V g * ((x : Matrix (Fin r) (Fin r) ℂ) * y) * (cornerSlotMat R V g)ᴴ =
      cornerSlotMat R V g * x * (cornerSlotMat R V g)ᴴ * (cornerSlotMat R V g * y * (cornerSlotMat R V g)ᴴ)
    calc cornerSlotMat R V g * ((x : Matrix (Fin r) (Fin r) ℂ) * y) * (cornerSlotMat R V g)ᴴ
        = cornerSlotMat R V g * x * ((cornerSlotMat R V g)ᴴ * cornerSlotMat R V g) * y *
            (cornerSlotMat R V g)ᴴ := by
          rw [cornerSlotMat_adj_mul R hV h_vv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc])
  map_add' x y := Subtype.ext (by
    change cornerSlotMat R V g * ((x : Matrix (Fin r) (Fin r) ℂ) + y) * (cornerSlotMat R V g)ᴴ =
      cornerSlotMat R V g * x * (cornerSlotMat R V g)ᴴ + cornerSlotMat R V g * y * (cornerSlotMat R V g)ᴴ
    rw [Matrix.mul_add, Matrix.add_mul])
  map_star' x := Subtype.ext (by
    change cornerSlotMat R V g * (star (x : Matrix (Fin r) (Fin r) ℂ)) * (cornerSlotMat R V g)ᴴ =
      star (cornerSlotMat R V g * x * (cornerSlotMat R V g)ᴴ)
    rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc])
  map_smul' c x := Subtype.ext (by
    change cornerSlotMat R V g * (c • (x : Matrix (Fin r) (Fin r) ℂ)) * (cornerSlotMat R V g)ᴴ =
      c • (cornerSlotMat R V g * x * (cornerSlotMat R V g)ᴴ)
    rw [Matrix.mul_smul, Matrix.smul_mul])

/-- The slot automorphism of the corner is conjugation by the corner slot matrix. -/
theorem cornerSlotAut_apply (g : SlotPerm (F.slotCount sort)) (x : cornerAlg hV) :
    ((cornerSlotAut R hV h_vv g x : cornerAlg hV) : Matrix (Fin r) (Fin r) ℂ) =
      cornerSlotMat R V g * x * (cornerSlotMat R V g)ᴴ := rfl

include h_vv in
/-- **The slot action in the coordinates of the corner is multiplicative**: `Vᴴ α_{gh} V = (Vᴴ α_g V)(Vᴴ α_h V)`,
since `V Vᴴ = 1`. -/
theorem cornerSlotMat_mul (g h : SlotPerm (F.slotCount sort)) :
    cornerSlotMat R V (g * h) = cornerSlotMat R V g * cornerSlotMat R V h := by
  simp only [cornerSlotMat, R.α_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V Vᴴ, h_vv, Matrix.one_mul]

/-- **The slot automorphisms of the corner compose as the slot permutations** (Lemma 13.27): `α_{gh}` is `α_h` followed
by `α_g`, the composite used by the join of the lines `L_g`, `L_h` into `L_{gh}`. -/
theorem cornerSlotAut_mul (g h : SlotPerm (F.slotCount sort)) :
    cornerSlotAut R hV h_vv (g * h) = (cornerSlotAut R hV h_vv h).trans (cornerSlotAut R hV h_vv g) := by
  refine StarAlgEquiv.ext fun x => Subtype.ext ?_
  change cornerSlotMat R V (g * h) * (x : Matrix (Fin r) (Fin r) ℂ) * (cornerSlotMat R V (g * h))ᴴ =
    cornerSlotMat R V g * (cornerSlotMat R V h * x * (cornerSlotMat R V h)ᴴ) * (cornerSlotMat R V g)ᴴ
  rw [cornerSlotMat_mul R h_vv, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.OuterOpening

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {r : ℕ}
  {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (h_vv : V * Vᴴ = 1)

/-- **The slot action moves the positions in the corner** (Lemma 13.27: `α_g` moves factor `i` to `g_s(i)`): the
position of a point at the slot `i` goes to its position at `g(i)`. -/
theorem cornerSlotAut_cornerPos (g : SlotPerm (F.slotCount O.sort)) {s : σ} (x : F.X s) (i : Fin (O.n + 2)) :
    cornerSlotAut O.res hV h_vv g (O.cornerPos hV x i) = O.cornerPos hV x (slotPerm O.sort g i) := by
  apply Subtype.ext
  rw [cornerSlotAut_apply]
  change cornerSlotMat O.res V g * (Vᴴ * frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ i) * V) *
      (cornerSlotMat O.res V g)ᴴ =
    Vᴴ * frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x⟩ (slotPerm O.sort g i)) * V
  rw [cornerSlotMat_conj O.res h_vv]
  exact congrArg (fun T => Vᴴ * T * V) (slotAct_position O.res g ⟨s, x⟩ i)

end SymPlGH.Evaluation.Odd.OuterOpening
