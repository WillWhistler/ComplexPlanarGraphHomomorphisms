module

public import SymPlGH.Paper.Section15CutComponents
public import SymPlGH.Evaluation.Odd.Codes.CutPassage
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The centre points of a unit component as vectors of the host

Let `F` be a graded standard special dagger Frobenius matrix algebra on `X` (product `m`, unit `η`), read as the
matching cut of its left multiplications, and let `B` be a cut algebra on coordinates `B.ι` with an isometry
`v : X ← B.ι` that carries the vacuum of `B` into the vacuum of `F` by `y ↦ v y vᴴ`. The normalised block units
`s p_a` of the vacuum of `B` (`blockUnitScale`, `superBlocks`) are carried to elements `v (s p_a) vᴴ` of the vacuum
of `F`, that is to left multiplications `L_z`, and read as the vectors `z_a = v (s p_a) vᴴ η` of `X`
(`centrePoints`). Then:

* `centrePoints_iso`: **the points are orthonormal**. The left multiplications are isometric for the trace form of a
  standard algebra (`Tr(L_aᴴ L_b) = aᴴ b`), and the normalised block units are orthonormal for the trace form of
  `B`: all block units have one norm.
* `centrePoints_mul`: **the points multiply as the coordinates of the blocks**, up to the scale `s`:
  `m (z ⊗ z) = s · z Δᴴ`, `Δ` the coordinate copy.
* `centrePoints_unit`: **the sum of the points is `s` times the unit of the range of `v`**, `(v vᴴ) η`.

At a component `c` of the fine opening and a unit component `κ` of its matching cut (`compCut`, with the trivial
parity), this is `FineCut.compPoints`: the block units of the vacuum of the cut on `κ`, as vectors of the host
`c.strands.host`, with the flat product `hostFlatMul` and the unit `κ η` of the component
(`FineCut.compPoints_iso`, `FineCut.compPoints_mul`, `FineCut.compPoints_unit`); when `κ` is the whole unit,
the sum of the points is `s` times the flat unit `hostFlatUnit` (`FineCut.compPoints_unit_of_eq_one`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Generic

variable {X G : Type} [Fintype X] [DecidableEq X] [AddCommGroup G] [Fintype G] [DecidableEq G]
  (F : GradedFrobenius X G) (B : SuperCutAlgebra) (v : Matrix X B.ι ℂ)

/-- An element of a grade of the regular reading is the left multiplication by its value at the unit. -/
theorem gradedFrobenius_leftAction_mul_η {g : G} {x : Matrix X X ℂ} (hx : x ∈ F.part g) :
    frobeniusLeftAction F.m (x * F.η) = x := by
  obtain ⟨w, -, rfl⟩ := F.mem_part.mp hx
  rw [leftAction_unit F.laws]

/-- The block unit `a` of the vacuum of `B`, normalised and carried by `v`. -/
def pointOp (a : Fin B.superBlocks.r) : Matrix X X ℂ :=
  v * (blockUnitScale B • B.superBlocks.p a) * vᴴ

/-- The vector of the block unit `a`: the carried block unit applied to the unit. -/
def pointCol (a : Fin B.superBlocks.r) : Matrix X Unit ℂ := pointOp B v a * F.η

/-- **The centre points as vectors of `X`**: the columns `v (s p_a) vᴴ η`. -/
def centrePoints : Matrix X (Fin B.superBlocks.r) ℂ := Matrix.of fun i a => pointCol F B v a i ()

variable {B}

/-- The normalised block units lie in the vacuum. -/
theorem blockUnit_mem (a : Fin B.superBlocks.r) : blockUnitScale B • B.superBlocks.p a ∈ B.part 0 :=
  ((blockUnitScale_props (A := B)).2.2.2 _ |>.mpr (Submodule.subset_span ⟨a, rfl⟩)).1

variable {v}

theorem pointOp_mul (hv : vᴴ * v = 1) (a b : Fin B.superBlocks.r) :
    pointOp B v a * pointOp B v b = blockUnitScale B • (if a = b then pointOp B v a else 0) := by
  have h := (blockUnitScale_props (A := B)).2.1 a b
  have hm : (blockUnitScale B • B.superBlocks.p a) * (blockUnitScale B • B.superBlocks.p b) =
      blockUnitScale B • (if a = b then blockUnitScale B • B.superBlocks.p a else 0) := by
    rw [← h, smul_smul, mul_inv_cancel₀ blockUnitScale_ne_zero, one_smul]
  have e : pointOp B v a * pointOp B v b =
      v * ((blockUnitScale B • B.superBlocks.p a) * (blockUnitScale B • B.superBlocks.p b)) * vᴴ := by
    simp only [pointOp]
    calc v * (blockUnitScale B • B.superBlocks.p a) * vᴴ * (v * (blockUnitScale B • B.superBlocks.p b) * vᴴ)
        = v * (blockUnitScale B • B.superBlocks.p a) * (vᴴ * v) * (blockUnitScale B • B.superBlocks.p b) * vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e, hm]
  split_ifs
  · simp only [pointOp, Matrix.mul_smul, Matrix.smul_mul]
  · simp

theorem trace_pointOp (hv : vᴴ * v = 1) (a b : Fin B.superBlocks.r) :
    ((pointOp B v a)ᴴ * pointOp B v b).trace = if a = b then 1 else 0 := by
  have e : (pointOp B v a)ᴴ * pointOp B v b =
      v * ((blockUnitScale B • B.superBlocks.p a)ᴴ * (blockUnitScale B • B.superBlocks.p b)) * vᴴ := by
    simp only [pointOp, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc vᴴ v, hv, Matrix.one_mul]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hv, Matrix.one_mul]
  exact (blockUnitScale_props (A := B)).1 a b

variable (hlift : ∀ y ∈ B.part 0, v * y * vᴴ ∈ F.part 0)
include hlift

theorem pointOp_mem (a : Fin B.superBlocks.r) : pointOp B v a ∈ F.part 0 :=
  hlift _ (blockUnit_mem a)

theorem leftAction_pointCol (a : Fin B.superBlocks.r) :
    frobeniusLeftAction F.m (pointCol F B v a) = pointOp B v a :=
  gradedFrobenius_leftAction_mul_η F (pointOp_mem F hlift a)

omit hlift in
theorem centrePoints_col (a : Fin B.superBlocks.r) (i : X) : centrePoints F B v i a = pointCol F B v a i () := rfl

/-- **The centre points are orthonormal**: all block units have one norm. -/
theorem centrePoints_iso (hv : vᴴ * v = 1) : (centrePoints F B v)ᴴ * centrePoints F B v = 1 := by
  ext a b
  have e : ((centrePoints F B v)ᴴ * centrePoints F B v) a b = ((pointCol F B v a)ᴴ * pointCol F B v b) () () := by
    simp only [Matrix.mul_apply, conjTranspose_apply, centrePoints_col]
  rw [e, ← trace_leftAction_inner F.laws F.std, leftAction_pointCol F hlift, leftAction_pointCol F hlift,
    trace_pointOp hv, Matrix.one_apply]

omit hlift in
theorem insertLeftUnit_mul_apply (A C : Matrix X Unit ℂ) (j k : X) :
    (insertLeftUnit A * C) (j, k) () = A j () * C k () := by
  simp [insertLeftUnit, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply]

omit hlift in
theorem mul_kron_apply (m : Matrix X (X × X) ℂ) (E : Matrix X (Fin B.superBlocks.r) ℂ) (i : X)
    (a b : Fin B.superBlocks.r) :
    (m * (E ⊗ₖ E)) i (a, b) =
      (frobeniusLeftAction m (Matrix.of fun j (_ : Unit) => E j a) * Matrix.of fun j (_ : Unit) => E j b) i () := by
  rw [frobeniusLeftAction, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl ?_
  rintro ⟨j, k⟩ -
  rw [insertLeftUnit_mul_apply, kroneckerMap_apply]
  rfl

omit hlift in
theorem copyH_apply' (w : Fin B.superBlocks.r) (p : Fin B.superBlocks.r × Fin B.superBlocks.r) :
    (coordinateCopy (C := Fin B.superBlocks.r))ᴴ w p = if p = (w, w) then 1 else 0 := by
  rw [conjTranspose_apply, coordinateCopy]
  split_ifs <;> simp

/-- **The centre points multiply as the coordinates of the blocks**, up to the scale `s` of the block units:
`m (z ⊗ z) = s · z Δᴴ`. -/
theorem centrePoints_mul (hv : vᴴ * v = 1) :
    F.m * (centrePoints F B v ⊗ₖ centrePoints F B v) =
      blockUnitScale B • (centrePoints F B v * (coordinateCopy (C := Fin B.superBlocks.r))ᴴ) := by
  ext i ⟨a, b⟩
  rw [mul_kron_apply]
  have ca : (Matrix.of fun j (_ : Unit) => centrePoints F B v j a) = pointCol F B v a := by ext j u; rfl
  have cb : (Matrix.of fun j (_ : Unit) => centrePoints F B v j b) = pointCol F B v b := by ext j u; rfl
  rw [ca, cb, leftAction_pointCol F hlift]
  have e : pointOp B v a * pointCol F B v b = blockUnitScale B • (if a = b then pointCol F B v a else 0) := by
    rw [pointCol, ← Matrix.mul_assoc, pointOp_mul hv]
    split_ifs
    · rw [Matrix.smul_mul]; rfl
    · simp
  rw [e, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply]
  congr 1
  rw [Finset.sum_eq_single a (fun c _ hc => by rw [copyH_apply']; simp [Ne.symm hc]) (by simp)]
  rw [copyH_apply']
  by_cases hab : a = b
  · subst hab; simp [centrePoints_col]
  · simp [hab, Ne.symm hab]

omit hlift in
/-- **The sum of the centre points is `s` times the unit of the range of `v`.** -/
theorem centrePoints_unit {e₀ : Matrix X X ℂ} (he₀ : v * vᴴ = e₀) :
    centrePoints F B v *ᵥ (fun _ : Fin B.superBlocks.r => (1 : ℂ)) =
      blockUnitScale B • (fun i => (e₀ * F.η) i ()) := by
  subst he₀
  have hs := (blockUnitScale_props (A := B)).2.2.1
  have e : ∑ a, pointOp B v a = blockUnitScale B • (v * vᴴ) := by
    simp only [pointOp]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  funext i
  have e' : ((∑ a, pointOp B v a) * F.η) i () = ((blockUnitScale B • (v * vᴴ)) * F.η) i () := by rw [e]
  rw [Matrix.sum_mul, Matrix.sum_apply, Matrix.smul_mul, Matrix.smul_apply] at e'
  rw [Pi.smul_apply]
  simp only [Matrix.mulVec, dotProduct, mul_one, centrePoints_col, pointCol]
  exact e'

omit hlift in
theorem copy_iso : (coordinateCopy (C := Fin B.superBlocks.r))ᴴ * coordinateCopy (C := Fin B.superBlocks.r) = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (a, a)
    (fun p _ hp => by rw [copyH_apply']; simp [hp]) (by simp), copyH_apply']
  by_cases h : a = b
  · subst h; simp [coordinateCopy]
  · simp [coordinateCopy, h]

/-- **The product is special up to one nonzero scalar on the span of the centre points**: with `Z` the projection
onto the span of the points, `Z m (Z ⊗ Z) mᴴ Z = λ Z` with `λ = |s|²`. -/
theorem centre_special (hv : vᴴ * v = 1) :
    (centrePoints F B v * (centrePoints F B v)ᴴ) * F.m *
        ((centrePoints F B v * (centrePoints F B v)ᴴ) ⊗ₖ (centrePoints F B v * (centrePoints F B v)ᴴ)) *
        F.mᴴ * (centrePoints F B v * (centrePoints F B v)ᴴ) =
      (blockUnitScale B * star (blockUnitScale B)) • (centrePoints F B v * (centrePoints F B v)ᴴ) := by
  set E := centrePoints F B v with hE
  have iso : Eᴴ * E = 1 := centrePoints_iso F hlift hv
  have hm : F.m * (E ⊗ₖ E) = blockUnitScale B • (E * (coordinateCopy (C := Fin B.superBlocks.r))ᴴ) :=
    centrePoints_mul F hlift hv
  have hZZ : (E * Eᴴ) ⊗ₖ (E * Eᴴ) = (E ⊗ₖ E) * (E ⊗ₖ E)ᴴ := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul]
  have core : F.m * ((E * Eᴴ) ⊗ₖ (E * Eᴴ)) * F.mᴴ =
      (blockUnitScale B * star (blockUnitScale B)) • (E * Eᴴ) := by
    have e1 : F.m * ((E ⊗ₖ E) * (E ⊗ₖ E)ᴴ) * F.mᴴ = (F.m * (E ⊗ₖ E)) * (F.m * (E ⊗ₖ E))ᴴ := by
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hZZ, e1, hm, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (coordinateCopy (C := Fin B.superBlocks.r)), copy_iso,
      Matrix.one_mul]
  have idem : E * Eᴴ * (E * Eᴴ) = E * Eᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, iso, Matrix.one_mul]
  calc E * Eᴴ * F.m * ((E * Eᴴ) ⊗ₖ (E * Eᴴ)) * F.mᴴ * (E * Eᴴ)
      = E * Eᴴ * (F.m * ((E * Eᴴ) ⊗ₖ (E * Eᴴ)) * F.mᴴ) * (E * Eᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [core, Matrix.mul_smul, Matrix.smul_mul, idem, idem]

omit hlift in
/-- The scalar of the specialness is nonzero. -/
theorem centre_special_scalar_ne_zero : blockUnitScale B * star (blockUnitScale B) ≠ 0 :=
  mul_ne_zero blockUnitScale_ne_zero (star_ne_zero.mpr blockUnitScale_ne_zero)

omit hlift in
/-- When `v` is unitary, the sum of the centre points is `s` times the unit. -/
theorem centrePoints_unit_of_one (he : v * vᴴ = 1) :
    centrePoints F B v *ᵥ (fun _ : Fin B.superBlocks.r => (1 : ℂ)) =
      blockUnitScale B • (fun i => F.η i ()) := by
  rw [centrePoints_unit F he, Matrix.one_mul]

end Generic

/-! ### At a unit component of the matching cut of a component of the fine opening -/

namespace FineCut

open SymPlGH SymPlGH.Evaluation SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : FineCut d)

/-- The flat host of the component as a graded standard Frobenius algebra. -/
abbrev hostGraded := hostFlatGraded c.strands.host c.laws c.std

/-- **The cut on a unit component `κ`**, with the trivial parity. -/
abbrev compSuperCut (κ : Comp c.cutAlg) : SuperCutAlgebra :=
  (compCut c.cutAlg κ).trivialParity (compCut_factor κ)

/-- The vacuum of the cut on `κ` is carried into the vacuum of the host by `y ↦ v y vᴴ`. -/
theorem compV_lift (κ : Comp c.cutAlg) :
    ∀ y : Matrix (Fin (compR κ)) (Fin (compR κ)) ℂ, y ∈ (compCut c.cutAlg κ).part 0 →
      compV κ * y * (compV κ)ᴴ ∈ c.cutAlg.part 0 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  have e : compV κ * ((compV κ)ᴴ * x * compV κ) * (compV κ)ᴴ = κ.1 * x * κ.1 := by
    rw [← compV_proj κ]; simp only [Matrix.mul_assoc]
  show compV κ * ((compV κ)ᴴ * x * compV κ) * (compV κ)ᴴ ∈ c.cutAlg.part 0
  rw [e]
  have h1 : κ.1 * x ∈ c.cutAlg.part 0 := by
    convert c.cutAlg.mul_mem κ.2.vac.1 hx using 2
    exact (add_zero _).symm
  convert c.cutAlg.mul_mem h1 κ.2.vac.1 using 2
  exact (add_zero _).symm

/-- **The centre points of the unit component `κ`, as vectors of the host**: the normalised block units of the
vacuum of the cut on `κ`, carried into the host and applied to the flat unit. -/
def compPoints (κ : Comp c.cutAlg) : Matrix (c.strands.host.H.bo.bim.ι) (Fin (compSuperCut c κ).superBlocks.r) ℂ :=
  centrePoints (hostGraded c) (compSuperCut c κ) (compV κ)

/-- **The centre points of a unit component are orthonormal** (one norm for all block units). -/
theorem compPoints_iso (κ : Comp c.cutAlg) : (compPoints c κ)ᴴ * compPoints c κ = 1 :=
  centrePoints_iso (hostGraded c) (compV_lift c κ) (compV_iso κ)

/-- **The centre points multiply as the coordinates of the blocks** for the flat product of the host, with the
scale `s ≠ 0` of the block units (`blockUnitScale_ne_zero`). -/
theorem compPoints_mul (κ : Comp c.cutAlg) :
    hostFlatMul c.strands.host * (compPoints c κ ⊗ₖ compPoints c κ) =
      blockUnitScale (compSuperCut c κ) •
        (compPoints c κ * (coordinateCopy (C := Fin (compSuperCut c κ).superBlocks.r))ᴴ) :=
  centrePoints_mul (hostGraded c) (compV_lift c κ) (compV_iso κ)

/-- The unit component `κ` as an operator on the host. -/
def compProj (κ : Comp c.cutAlg) : Matrix (c.strands.host.H.bo.bim.ι) (c.strands.host.H.bo.bim.ι) ℂ := κ.1

/-- **The flat product of the host is special up to one nonzero scalar on the centre points of `κ`**:
`Z m (Z ⊗ Z) mᴴ Z = λ Z`, `Z` the projection onto their span, `λ = |s|² ≠ 0`
(`centre_special_scalar_ne_zero`). -/
theorem centre_special (κ : Comp c.cutAlg) :
    (compPoints c κ * (compPoints c κ)ᴴ) * hostFlatMul c.strands.host *
        ((compPoints c κ * (compPoints c κ)ᴴ) ⊗ₖ (compPoints c κ * (compPoints c κ)ᴴ)) *
        (hostFlatMul c.strands.host)ᴴ * (compPoints c κ * (compPoints c κ)ᴴ) =
      (blockUnitScale (compSuperCut c κ) * star (blockUnitScale (compSuperCut c κ))) •
        (compPoints c κ * (compPoints c κ)ᴴ) :=
  Section15.centre_special (hostGraded c) (compV_lift c κ) (compV_iso κ)

/-- **The sum of the centre points of `κ` is `s` times the unit `κ η` of the component.** -/
theorem compPoints_unit (κ : Comp c.cutAlg) :
    compPoints c κ *ᵥ (fun _ => (1 : ℂ)) =
      blockUnitScale (compSuperCut c κ) • (fun i => (compProj c κ * hostFlatUnit c.strands.host) i ()) :=
  centrePoints_unit (hostGraded c) (B := compSuperCut c κ) (compV_proj κ)

/-- **On the whole unit, the sum of the centre points is `s` times the flat unit of the host.** -/
theorem compPoints_unit_of_eq_one (κ : Comp c.cutAlg) (h1 : compProj c κ = 1) :
    compPoints c κ *ᵥ (fun _ => (1 : ℂ)) =
      blockUnitScale (compSuperCut c κ) • (fun i => hostFlatUnit c.strands.host i ()) :=
  centrePoints_unit_of_one (hostGraded c) (B := compSuperCut c κ) ((compV_proj κ).trans h1)

end FineCut

end SymPlGH.Paper.Section15
