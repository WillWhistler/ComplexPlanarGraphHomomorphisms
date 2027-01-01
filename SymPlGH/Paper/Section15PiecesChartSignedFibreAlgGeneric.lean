module

public import SymPlGH.Paper.Section15PiecesChartSummandDim
public import SymPlGH.Evaluation.Symmetric.FrobeniusStandard

/-!
# The fibre algebra at a cut, read in signed coordinates (Lemma 15.72, Step 8)

Let `ω` be signed coordinates of a calculus `K` at a cut, `X` an object and `I` the unit object, and let
`μ : X ⊗ X → X`, `η : I → X` be maps of the calculus satisfying the relations of a special dagger Frobenius algebra:
the unit laws, associativity, `μ μ^* = s · 1` and the Frobenius identity, together with the closure of the unit,
`s · tr(η η^*) = tr(1_X)`. The products of objects are read through the splittings of the coordinates, the
associators and unitors of the calculus being read as the identifications of the splittings (`SplitCoherent`).

Then, numbering the coordinates of `X` by `E : S_X ≃ Fin N`, the matrices
`m = c · ω(μ)`, `u = c⁻¹ · ω(η)` with `c c̄ s = 1` and the parity `γ` of `S_X` are those of a finite
`*`-superalgebra `F`, with `m mᴴ = 1`: the unit laws, associativity and the Frobenius identity are read in the
coordinates, the closure of the unit gives `‖u‖² = N`, and with it the counit is an ordinary trace
(`frob_trace_of_unitNorm`).

* `splitAssocL`, `splitAssocR`, `SplitCoherent`: the two readings of the coordinates of a triple product, and their
  agreement, with the unitors;
* `SignedFrobData`: the maps, the relations and the readings of the associator and unitors;
* `SignedFrobData.fibreAlgebra`: **the fibre algebra** `F`;
* `fibreAlgebra_m`, `fibreAlgebra_u`, `fibreAlgebra_γ`, `fibreAlgebra_special`: its product, unit, parity, and `m mᴴ
= 1`.

Paper: Lemma 15.72 (Step 8, *the calculus of the lifts*: the relations of Step 3 are read in the coordinates at `e`,
where the Frobenius identity gives the adjoint and the adjoint keeps norms); Lemma 15.17; Theorem 13.32.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

universe u

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open scoped Kronecker BigOperators

variable {Fr : MatFrame.{u}} {K : CutCalc Fr} (ω : CutSignedCoords K)

/-- The coordinates of `(X ⊗ X) ⊗ X`, split twice. -/
def splitAssocL (X : Fr.Obj) (s : ω.S (Fr.prod (Fr.prod X X) X)) : ω.S X × (ω.S X × ω.S X) :=
  ((ω.split X X (ω.split (Fr.prod X X) X s).1).1,
    ((ω.split X X (ω.split (Fr.prod X X) X s).1).2, (ω.split (Fr.prod X X) X s).2))

/-- The coordinates of `X ⊗ (X ⊗ X)`, split twice. -/
def splitAssocR (X : Fr.Obj) (t : ω.S (Fr.prod X (Fr.prod X X))) : ω.S X × (ω.S X × ω.S X) :=
  ((ω.split X (Fr.prod X X) t).1, ω.split X X (ω.split X (Fr.prod X X) t).2)

/-- **The splittings are coherent** along identifications `eT`, `eL`, `eR` of the coordinates of `(X ⊗ X) ⊗ X` with
those of `X ⊗ (X ⊗ X)`, and of `I ⊗ X`, `X ⊗ I` with those of `X`. -/
structure SplitCoherent (X I : Fr.Obj) (eT : ω.S (Fr.prod (Fr.prod X X) X) ≃ ω.S (Fr.prod X (Fr.prod X X)))
    (eL : ω.S (Fr.prod I X) ≃ ω.S X) (eR : ω.S (Fr.prod X I) ≃ ω.S X) : Prop where
  assoc : ∀ s, splitAssocR ω X (eT s) = splitAssocL ω X s
  left : ∀ s, (ω.split I X s).2 = eL s
  right : ∀ s, (ω.split X I s).1 = eR s

/-- **The splittings of signed coordinates are coherent** along the identifications of the coordinates of equal
objects: where `(X ⊗ X) ⊗ X = X ⊗ (X ⊗ X)`, `I ⊗ X = X` and `X ⊗ I = X`, the identifications are the casts. -/
theorem CutSignedCoords.splitCoherent (X I : Fr.Obj) (hA : Fr.prod (Fr.prod X X) X = Fr.prod X (Fr.prod X X))
    (hL : Fr.prod I X = X) (hR : Fr.prod X I = X) :
    SplitCoherent ω X I (Equiv.cast (congrArg ω.S hA)) (Equiv.cast (congrArg ω.S hL))
      (Equiv.cast (congrArg ω.S hR)) where
  assoc s := ω.split_assoc X X X hA s
  left s := ω.split_unitL I X hL s
  right s := ω.split_unitR X I hR s

/-- The splitting of `(X ⊗ X) ⊗ X` as an equivalence. -/
def splitAssocLEquiv (X : Fr.Obj) : ω.S (Fr.prod (Fr.prod X X) X) ≃ ω.S X × (ω.S X × ω.S X) :=
  (ω.split (Fr.prod X X) X).trans (((ω.split X X).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

theorem splitAssocLEquiv_apply (X : Fr.Obj) (s : ω.S (Fr.prod (Fr.prod X X) X)) :
    splitAssocLEquiv ω X s = splitAssocL ω X s := rfl

/-- **A special dagger Frobenius algebra of the calculus, with its readings** (Lemma 15.72, Step 8): the product `μ`,
the unit `η`, the associator `α` and the unitors `lu`, `ru` as maps of the calculus, the relations among them, the
closure of the unit `s · tr(η η^*) = tr(1_X)`, the readings of the associator and unitors as the identifications of
coherent splittings, the unit object of one even coordinate, and the normalisation `c c̄ s = 1`. -/
structure SignedFrobData (X I : Fr.Obj) where
  μ : Matrix (Fr.L X) (Fr.L (Fr.prod X X)) ℂ
  η : Matrix (Fr.L X) (Fr.L I) ℂ
  α : Matrix (Fr.L (Fr.prod X (Fr.prod X X))) (Fr.L (Fr.prod (Fr.prod X X) X)) ℂ
  lu : Matrix (Fr.L (Fr.prod I X)) (Fr.L X) ℂ
  ru : Matrix (Fr.L (Fr.prod X I)) (Fr.L X) ℂ
  s : ℂ
  c : ℂ
  hc : c * star c * s = 1
  mμ : μ ∈ K.maps (Fr.prod X X) X
  mμH : μᴴ ∈ K.maps X (Fr.prod X X)
  mη : η ∈ K.maps I X
  mηH : ηᴴ ∈ K.maps X I
  mI : K.idm X ∈ K.maps X X
  mα : α ∈ K.maps (Fr.prod (Fr.prod X X) X) (Fr.prod X (Fr.prod X X))
  mαH : αᴴ ∈ K.maps (Fr.prod X (Fr.prod X X)) (Fr.prod (Fr.prod X X) X)
  mlu : lu ∈ K.maps X (Fr.prod I X)
  mru : ru ∈ K.maps X (Fr.prod X I)
  mμI : Fr.prodMap μ (K.idm X) ∈ K.maps (Fr.prod (Fr.prod X X) X) (Fr.prod X X)
  mIμ : Fr.prodMap (K.idm X) μ ∈ K.maps (Fr.prod X (Fr.prod X X)) (Fr.prod X X)
  mIμH : Fr.prodMap (K.idm X) μᴴ ∈ K.maps (Fr.prod X X) (Fr.prod X (Fr.prod X X))
  mηI : Fr.prodMap η (K.idm X) ∈ K.maps (Fr.prod I X) (Fr.prod X X)
  mIη : Fr.prodMap (K.idm X) η ∈ K.maps (Fr.prod X I) (Fr.prod X X)
  mμηI : μ * Fr.prodMap η (K.idm X) ∈ K.maps (Fr.prod I X) X
  mμIη : μ * Fr.prodMap (K.idm X) η ∈ K.maps (Fr.prod X I) X
  mμIμ : μ * Fr.prodMap (K.idm X) μ ∈ K.maps (Fr.prod X (Fr.prod X X)) X
  mμIαH : Fr.prodMap μ (K.idm X) * αᴴ ∈ K.maps (Fr.prod X (Fr.prod X X)) (Fr.prod X X)
  mηηH : η * ηᴴ ∈ K.maps X X
  unitL : μ * Fr.prodMap η (K.idm X) * lu = K.idm X
  unitR : μ * Fr.prodMap (K.idm X) η * ru = K.idm X
  assoc : μ * Fr.prodMap μ (K.idm X) = μ * Fr.prodMap (K.idm X) μ * α
  special : μ * μᴴ = s • K.idm X
  frob : μᴴ * μ = Fr.prodMap μ (K.idm X) * αᴴ * Fr.prodMap (K.idm X) μᴴ
  norm : s * Matrix.trace (η * ηᴴ) = Matrix.trace (K.idm X)
  eT : ω.S (Fr.prod (Fr.prod X X) X) ≃ ω.S (Fr.prod X (Fr.prod X X))
  eL : ω.S (Fr.prod I X) ≃ ω.S X
  eR : ω.S (Fr.prod X I) ≃ ω.S X
  coh : SplitCoherent ω X I eT eL eR
  hα : ω.ω _ _ α = (1 : Matrix (ω.S (Fr.prod X (Fr.prod X X))) (ω.S (Fr.prod X (Fr.prod X X))) ℂ).submatrix id eT
  hlu : ω.ω _ _ lu = (1 : Matrix (ω.S (Fr.prod I X)) (ω.S (Fr.prod I X)) ℂ).submatrix id eL.symm
  hru : ω.ω _ _ ru = (1 : Matrix (ω.S (Fr.prod X I)) (ω.S (Fr.prod X I)) ℂ).submatrix id eR.symm
  i0 : ω.S I
  one_I : ∀ i : ω.S I, i = i0
  par_I : ∀ i, ω.par I i = 0

/-- The numbering of the coordinates of `X`. -/
def fibreNum (X : Fr.Obj) : ω.S X ≃ Fin (Fintype.card (ω.S X)) := Fintype.equivFin (ω.S X)

namespace SignedFrobData

variable {ω} {X I : Fr.Obj} (D : SignedFrobData ω X I)

/-- **The product** `m = c · ω(μ)` in the numbered coordinates. -/
def mulF : Matrix (Fin (Fintype.card (ω.S X))) (Fin (Fintype.card (ω.S X)) × Fin (Fintype.card (ω.S X))) ℂ :=
  D.c • (ω.ω _ _ D.μ).submatrix (fibreNum ω X).symm (pairNumbering ω (fibreNum ω X)).symm

/-- **The unit** `u = c⁻¹ · ω(η)` in the numbered coordinates. -/
def unitVecF : Fin (Fintype.card (ω.S X)) → ℂ := fun i => D.c⁻¹ * ω.ω I X D.η ((fibreNum ω X).symm i) D.i0

/-- **The parity** of the coordinates of `X`, numbered. -/
def parF (ω : CutSignedCoords K) (X : Fr.Obj) : Matrix (Fin (Fintype.card (ω.S X))) (Fin (Fintype.card (ω.S X))) ℂ :=
  (parityOpS (ω.par X)).submatrix (fibreNum ω X).symm (fibreNum ω X).symm

theorem c_ne : D.c ≠ 0 := by
  intro h; have := D.hc; rw [h, zero_mul, zero_mul] at this; exact zero_ne_one this

local notation "E" => fibreNum ω X
local notation "PN" => pairNumbering ω (fibreNum ω X)

theorem split_pairNumbering_symm (ij : Fin (Fintype.card (ω.S X)) × Fin (Fintype.card (ω.S X))) :
    ω.split X X ((pairNumbering ω (fibreNum ω X)).symm ij) = ((fibreNum ω X).symm ij.1, (fibreNum ω X).symm ij.2) := by
  simp only [pairNumbering, Equiv.symm_trans_apply, Equiv.apply_symm_apply]; rfl

theorem pairNumbering_symm_apply (ij : Fin (Fintype.card (ω.S X)) × Fin (Fintype.card (ω.S X))) :
    (pairNumbering ω (fibreNum ω X)).symm ij =
      (ω.split X X).symm ((fibreNum ω X).symm ij.1, (fibreNum ω X).symm ij.2) := by
  simp only [pairNumbering, Equiv.symm_trans_apply]; rfl

theorem sum_mul_one {α : Type} [Fintype α] [DecidableEq α] (f : α → ℂ) (t : α) :
    ∑ s, f s * (1 : Matrix α α ℂ) s t = f t := by
  simp [Matrix.one_apply]

theorem sum_mul_one_id {α : Type} [Fintype α] [DecidableEq α] (f : α → ℂ) (t : α) :
    ∑ s, f s * (1 : Matrix α α ℂ) (id s) t = f t := sum_mul_one f t

theorem split_eL_symm (x : ω.S X) : ω.split I X (D.eL.symm x) = (D.i0, x) :=
  Prod.ext (D.one_I _) (by rw [D.coh.left, Equiv.apply_symm_apply])

theorem split_eR_symm (x : ω.S X) : ω.split X I (D.eR.symm x) = (x, D.i0) :=
  Prod.ext (by rw [D.coh.right, Equiv.apply_symm_apply]) (D.one_I _)

theorem one_symm_apply {α β : Type} [DecidableEq α] [DecidableEq β] (e : β ≃ α) (i j : β) :
    (1 : Matrix α α ℂ) (e i) (e j) = (1 : Matrix β β ℂ) i j := by
  simp only [Matrix.one_apply, e.injective.eq_iff]

/-! ### The relations read in the coordinates -/

theorem reading_unitL : ω.ω _ _ D.μ * (((ω.ω I X D.η ⊗ₖ (1 : Matrix (ω.S X) (ω.S X) ℂ)).submatrix (ω.split X X)
    (ω.split I X)) * ω.ω _ _ D.lu) = 1 := by
  have h := congrArg (ω.ω X X) D.unitL
  rw [ω.comp _ _ D.mlu D.mμηI, ω.comp _ _ D.mηI D.mμ, ω.prod _ _ D.mη D.mI, ω.id] at h
  rw [← Matrix.mul_assoc]; exact h

theorem reading_unitR : ω.ω _ _ D.μ * ((((1 : Matrix (ω.S X) (ω.S X) ℂ) ⊗ₖ ω.ω I X D.η).submatrix (ω.split X X)
    (ω.split X I)) * ω.ω _ _ D.ru) = 1 := by
  have h := congrArg (ω.ω X X) D.unitR
  rw [ω.comp _ _ D.mru D.mμIη, ω.comp _ _ D.mIη D.mμ, ω.prod _ _ D.mI D.mη, ω.id] at h
  rw [← Matrix.mul_assoc]; exact h

theorem reading_assoc : ω.ω _ _ D.μ * ((ω.ω _ _ D.μ ⊗ₖ (1 : Matrix (ω.S X) (ω.S X) ℂ)).submatrix (ω.split X X)
    (ω.split (Fr.prod X X) X)) = ω.ω _ _ D.μ * ((((1 : Matrix (ω.S X) (ω.S X) ℂ) ⊗ₖ ω.ω _ _ D.μ).submatrix
      (ω.split X X) (ω.split X (Fr.prod X X))) * ω.ω _ _ D.α) := by
  have h := congrArg (ω.ω _ X) D.assoc
  rw [ω.comp _ _ D.mμI D.mμ, ω.comp _ _ D.mα D.mμIμ, ω.comp _ _ D.mIμ D.mμ, ω.prod _ _ D.mμ D.mI,
    ω.prod _ _ D.mI D.mμ, ω.id] at h
  rw [← Matrix.mul_assoc]; exact h

theorem reading_frob : (ω.ω _ _ D.μ)ᴴ * ω.ω _ _ D.μ =
    (ω.ω _ _ D.μ ⊗ₖ (1 : Matrix (ω.S X) (ω.S X) ℂ)).submatrix (ω.split X X) (ω.split (Fr.prod X X) X) *
      ((((1 : Matrix (ω.S X) (ω.S X) ℂ) ⊗ₖ ω.ω _ _ D.μ).submatrix (ω.split X X) (ω.split X (Fr.prod X X))) *
        ω.ω _ _ D.α)ᴴ := by
  have h := congrArg (ω.ω _ _) D.frob
  rw [ω.comp _ _ D.mμ D.mμH, ω.comp _ _ D.mIμH D.mμIαH, ω.comp _ _ D.mαH D.mμI, ω.prod _ _ D.mμ D.mI,
    ω.prod _ _ D.mI D.mμH, ω.id, ω.adj _ D.mμ, ω.adj _ D.mα] at h
  rw [h, Matrix.conjTranspose_mul, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.mul_assoc]

theorem reading_special : ω.ω _ _ D.μ * (ω.ω _ _ D.μ)ᴴ = D.s • 1 := by
  have h := congrArg (ω.ω X X) D.special
  rw [ω.comp _ _ D.mμH D.mμ, ω.adj _ D.mμ, LinearMap.map_smul, ω.id] at h
  exact h

/-! ### The laws in the numbered coordinates -/

theorem insertLeftUnit_eq : insertLeftUnit (colOf D.unitVecF) = D.c⁻¹ •
    ((((ω.ω I X D.η ⊗ₖ (1 : Matrix (ω.S X) (ω.S X) ℂ)).submatrix (ω.split X X) (ω.split I X)) *
      ω.ω _ _ D.lu).submatrix (PN).symm (E).symm) := by
  ext ⟨i, j⟩ k
  rw [D.hlu]
  simp only [insertLeftUnit, colOf, unitVecF, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.of_apply, id_eq, smul_eq_mul]
  rw [sum_mul_one_id, split_eL_symm, split_pairNumbering_symm]
  try dsimp only
  rw [one_symm_apply]
  ring

theorem insertRightUnit_eq : insertRightUnit (colOf D.unitVecF) = D.c⁻¹ •
    (((((1 : Matrix (ω.S X) (ω.S X) ℂ) ⊗ₖ ω.ω I X D.η).submatrix (ω.split X X) (ω.split X I)) *
      ω.ω _ _ D.ru).submatrix (PN).symm (E).symm) := by
  ext ⟨i, j⟩ k
  rw [D.hru]
  simp only [insertRightUnit, colOf, unitVecF, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.of_apply, id_eq, smul_eq_mul]
  rw [sum_mul_one_id, split_eR_symm, split_pairNumbering_symm]
  try dsimp only
  rw [one_symm_apply]
  ring

theorem leftUnitF : D.mulF * insertLeftUnit (colOf D.unitVecF) = 1 := by
  rw [insertLeftUnit_eq, mulF, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ D.c_ne, one_smul,
    Matrix.submatrix_mul_equiv, D.reading_unitL, Matrix.submatrix_one_equiv]

theorem rightUnitF : D.mulF * insertRightUnit (colOf D.unitVecF) = 1 := by
  rw [insertRightUnit_eq, mulF, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ D.c_ne, one_smul,
    Matrix.submatrix_mul_equiv, D.reading_unitR, Matrix.submatrix_one_equiv]

/-- The numbering of the coordinates of `(X ⊗ X) ⊗ X`. -/
def tripleNum : ω.S (Fr.prod (Fr.prod X X) X) ≃ Fin (Fintype.card (ω.S X)) × (Fin (Fintype.card (ω.S X)) ×
    Fin (Fintype.card (ω.S X))) :=
  (splitAssocLEquiv ω X).trans ((fibreNum ω X).prodCongr ((fibreNum ω X).prodCongr (fibreNum ω X)))

theorem splitAssocL_tripleNum_symm (t : Fin (Fintype.card (ω.S X)) × (Fin (Fintype.card (ω.S X)) ×
    Fin (Fintype.card (ω.S X)))) :
    splitAssocL ω X ((tripleNum (ω := ω) (X := X)).symm t) =
      ((fibreNum ω X).symm t.1, ((fibreNum ω X).symm t.2.1, (fibreNum ω X).symm t.2.2)) := by
  rw [← splitAssocLEquiv_apply]
  simp [tripleNum]; rfl

theorem split_tripleNum_symm (t : Fin (Fintype.card (ω.S X)) × (Fin (Fintype.card (ω.S X)) ×
    Fin (Fintype.card (ω.S X)))) :
    ω.split (Fr.prod X X) X ((tripleNum (ω := ω) (X := X)).symm t) =
      ((ω.split X X).symm ((fibreNum ω X).symm t.1, (fibreNum ω X).symm t.2.1), (fibreNum ω X).symm t.2.2) := by
  have h := splitAssocL_tripleNum_symm (ω := ω) (X := X) t
  simp only [splitAssocL, Prod.mk.injEq] at h
  refine Prod.ext ?_ h.2.2
  rw [← h.1, ← h.2.1]
  simp

theorem multiplyFirstPair_eq : multiplyFirstPair D.mulF = D.c •
    ((ω.ω _ _ D.μ ⊗ₖ (1 : Matrix (ω.S X) (ω.S X) ℂ)).submatrix (ω.split X X)
      (ω.split (Fr.prod X X) X)).submatrix (PN).symm (tripleNum (ω := ω) (X := X)).symm := by
  ext ⟨a, b⟩ ⟨i, j, k⟩
  simp only [multiplyFirstPair, mulF, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, id, Equiv.prodAssoc_symm_apply, split_tripleNum_symm, split_pairNumbering_symm]
  simp only [pairNumbering_symm_apply]
  try dsimp only
  rw [one_symm_apply]
  ring

theorem one_kron_mulF_eq : ((1 : Matrix (Fin (Fintype.card (ω.S X))) (Fin (Fintype.card (ω.S X))) ℂ) ⊗ₖ D.mulF) =
    D.c • (((((1 : Matrix (ω.S X) (ω.S X) ℂ) ⊗ₖ ω.ω _ _ D.μ).submatrix (ω.split X X)
      (ω.split X (Fr.prod X X))) * ω.ω _ _ D.α).submatrix (PN).symm (tripleNum (ω := ω) (X := X)).symm) := by
  ext ⟨a, b⟩ ⟨i, j, k⟩
  rw [D.hα]
  have hT : ∀ t, ω.split X (Fr.prod X X) (D.eT ((tripleNum (ω := ω) (X := X)).symm (i, j, k))) = t ↔
      t = ((fibreNum ω X).symm i, (ω.split X X).symm ((fibreNum ω X).symm j, (fibreNum ω X).symm k)) := by
    intro t
    have h := D.coh.assoc ((tripleNum (ω := ω) (X := X)).symm (i, j, k))
    rw [splitAssocL_tripleNum_symm] at h
    simp only [splitAssocR, Prod.mk.injEq] at h
    constructor
    · rintro rfl; refine Prod.ext h.1 ?_; rw [← h.2]; simp
    · rintro rfl; refine Prod.ext h.1 ?_; rw [← h.2]; simp
  have hs : ∀ (f : ω.S X × ω.S (Fr.prod X X) → ℂ), ∑ x, f (ω.split X (Fr.prod X X) x) *
      (1 : Matrix (ω.S (Fr.prod X (Fr.prod X X))) (ω.S (Fr.prod X (Fr.prod X X))) ℂ) x
        (D.eT ((tripleNum (ω := ω) (X := X)).symm (i, j, k))) =
      f ((fibreNum ω X).symm i, (ω.split X X).symm ((fibreNum ω X).symm j, (fibreNum ω X).symm k)) := by
    intro f
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [(hT _).mp rfl]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, id_eq]
  erw [hs (fun p => ((1 : Matrix (ω.S X) (ω.S X) ℂ) ⊗ₖ ω.ω _ _ D.μ) (ω.split X X ((PN).symm (a, b))) p)]
  simp only [Matrix.kroneckerMap_apply, mulF, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul,
    split_pairNumbering_symm]
  simp only [pairNumbering_symm_apply]
  try dsimp only
  rw [one_symm_apply]
  ring

theorem assocF : D.mulF * multiplyFirstPair D.mulF = D.mulF * ((1 : Matrix (Fin (Fintype.card (ω.S X)))
    (Fin (Fintype.card (ω.S X))) ℂ) ⊗ₖ D.mulF) := by
  rw [multiplyFirstPair_eq, one_kron_mulF_eq]
  conv_lhs => rw [mulF, Matrix.smul_mul, Matrix.mul_smul, Matrix.submatrix_mul_equiv]
  conv_rhs => rw [mulF, Matrix.smul_mul, Matrix.mul_smul, Matrix.submatrix_mul_equiv]
  rw [D.reading_assoc]

theorem frobF : D.mulFᴴ * D.mulF = multiplyFirstPair D.mulF * ((1 : Matrix (Fin (Fintype.card (ω.S X)))
    (Fin (Fintype.card (ω.S X))) ℂ) ⊗ₖ D.mulF)ᴴ := by
  rw [multiplyFirstPair_eq, one_kron_mulF_eq]
  rw [mulF, Matrix.conjTranspose_smul, Matrix.conjTranspose_submatrix, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.submatrix_mul_equiv, Matrix.conjTranspose_smul, Matrix.conjTranspose_submatrix, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.submatrix_mul_equiv, D.reading_frob, smul_smul, smul_smul, mul_comm (star D.c)]

theorem specialF : D.mulF * D.mulFᴴ = 1 := by
  rw [mulF, Matrix.conjTranspose_smul, Matrix.conjTranspose_submatrix, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.submatrix_mul_equiv, D.reading_special, smul_smul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, one_symm_apply]
  rw [← mul_assoc, D.hc, one_mul]

/-- **The special dagger Frobenius laws in the numbered coordinates.** -/
theorem lawsF : SpecialDaggerFrobeniusMatrix D.mulF (colOf D.unitVecF) 1 :=
  ⟨D.leftUnitF, D.rightUnitF, D.assocF, D.specialF, D.frobF⟩

/-! ### The parity -/

theorem negOnePow_add (a b : ZMod 2) : (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem negOnePow_mul_self (a : ZMod 2) : (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ a.val = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

theorem parF_eq (ω : CutSignedCoords K) (X : Fr.Obj) : parF ω X = Matrix.diagonal fun i => (-1 : ℂ) ^ (ω.par X
    ((fibreNum ω X).symm i)).val := by
  rw [parF, parityOpS, Matrix.submatrix_diagonal_equiv]; rfl

theorem parF_invol (ω : CutSignedCoords K) (X : Fr.Obj) : parF ω X * parF ω X = 1 := by
  rw [parF_eq ω X, Matrix.diagonal_mul_diagonal]
  simp only [negOnePow_mul_self, Matrix.diagonal_one]

theorem parF_herm (ω : CutSignedCoords K) (X : Fr.Obj) : (parF ω X)ᴴ = parF ω X := by
  rw [parF_eq ω X, Matrix.diagonal_conjTranspose]
  congr 1; funext i; simp

theorem parF_kron (ω : CutSignedCoords K) (X : Fr.Obj) : parF ω X ⊗ₖ parF ω X =
    (parityOpS (ω.par (Fr.prod X X))).submatrix (pairNumbering ω (fibreNum ω X)).symm
      (pairNumbering ω (fibreNum ω X)).symm := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [parF_eq ω X]
  simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.submatrix_apply, parityOpS,
    (pairNumbering ω (fibreNum ω X)).symm.injective.eq_iff, Prod.mk.injEq]
  by_cases h1 : i = k <;> by_cases h2 : j = l
  · subst h1 h2; simp only [and_self, ite_true]
    rw [ω.par_split, split_pairNumbering_symm, negOnePow_add]
  · simp [h2]
  · simp [h1]
  · simp [h1]

theorem parF_mul : parF ω X * D.mulF = D.mulF * (parF ω X ⊗ₖ parF ω X) := by
  rw [parF_kron ω X, mulF, Matrix.mul_smul, Matrix.smul_mul, parF, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, ω.even _ D.mμ]

theorem omega_eta_even (x : ω.S X) :
    ω.ω I X D.η x D.i0 = (-1 : ℂ) ^ (ω.par X x).val * ω.ω I X D.η x D.i0 := by
  have h := ω.even _ D.mη
  have h1 : parityOpS (ω.par I) = 1 := by
    rw [show ω.par I = fun _ => (0 : ZMod 2) from funext D.par_I, parityOpS]; simp
  rw [h1, Matrix.mul_one] at h
  have := congrFun (congrFun h x) D.i0
  rw [parityOpS, Matrix.diagonal_mul] at this
  exact this

theorem parF_unit : parF ω X *ᵥ D.unitVecF = D.unitVecF := by
  funext i
  rw [parF_eq ω X, Matrix.mulVec_diagonal]
  simp only [unitVecF]
  rw [mul_left_comm, ← D.omega_eta_even]

/-! ### The closure of the unit -/

theorem omega_eta_norm : D.s * ∑ x, ω.ω I X D.η x D.i0 * star (ω.ω I X D.η x D.i0) = Fintype.card (ω.S X) := by
  have h1 := ω.trace _ D.mηηH
  have h2 := ω.trace _ D.mI
  rw [ω.comp _ _ D.mηH D.mη, ω.adj _ D.mη] at h1
  rw [ω.id, Matrix.trace_one] at h2
  have hn := D.norm
  rw [h1, h2] at hn
  have e : Matrix.trace (ω.ω I X D.η * (ω.ω I X D.η)ᴴ) = ∑ x, ω.ω I X D.η x D.i0 * star (ω.ω I X D.η x D.i0) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact Fintype.sum_eq_single D.i0 fun i hi => absurd (D.one_I i) hi
  rw [e] at hn
  apply mul_left_cancel₀ ω.cutTrace_ne
  rw [← hn]; ring

theorem unitF_norm : star D.unitVecF ⬝ᵥ D.unitVecF = (Fintype.card (ω.S X) : ℂ) := by
  have hs : star D.c⁻¹ * D.c⁻¹ = D.s := by
    have h := D.hc
    have hc0 := D.c_ne
    have hc1 : star D.c ≠ 0 := star_ne_zero.mpr hc0
    rw [star_inv₀]
    field_simp
    rw [← h]; ring
  rw [← D.omega_eta_norm, ← hs, Finset.mul_sum]
  simp only [dotProduct, unitVecF, Pi.star_apply, star_mul']
  rw [← Equiv.sum_comp (fibreNum ω X).symm]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-! ### The fibre algebra -/

/-- **The fibre algebra** (Lemma 15.72, Step 8): the finite `*`-superalgebra on the numbered coordinates of `X` with
the product `c · ω(μ)`, the unit `c⁻¹ · ω(η)` and the parity of `S_X`; its star is the one given by the Frobenius
identity, and its counit is a trace by the closure of the unit. -/
def fibreAlgebra : FinSuperStarAlgebra :=
  ofFrobenius D.mulF D.unitVecF (parF ω X) D.lawsF (parF_invol ω X) (parF_herm ω X) D.parF_mul D.parF_unit
    (frob_trace_of_unitNorm D.lawsF D.unitF_norm)

/-- The numbering of the coordinates of `X` by those of the fibre algebra. -/
def fibreAlgebraE : ω.S X ≃ Fin D.fibreAlgebra.N := fibreNum ω X

theorem fibreAlgebra_N : D.fibreAlgebra.N = Fintype.card (ω.S X) := rfl

/-- **The product of the fibre algebra** is `c` times the reading of `μ`. -/
theorem fibreAlgebra_m : D.fibreAlgebra.m = D.c • (ω.ω _ _ D.μ).submatrix
    D.fibreAlgebraE.symm (pairNumbering ω D.fibreAlgebraE).symm := rfl

/-- **The unit of the fibre algebra** is `c⁻¹` times the reading of `η` at the coordinate of `I`. -/
theorem fibreAlgebra_u : D.fibreAlgebra.u =
    D.c⁻¹ • fun i => ω.ω I X D.η (D.fibreAlgebraE.symm i) D.i0 := rfl

/-- **The parity of the fibre algebra** is the parity of `S_X`. -/
theorem fibreAlgebra_γ : D.fibreAlgebra.γ =
    (parityOpS (ω.par X)).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm := rfl

/-- **The fibre algebra is special**: `m mᴴ = 1`. -/
theorem fibreAlgebra_special : D.fibreAlgebra.m * D.fibreAlgebra.mᴴ = 1 := D.specialF

/-- The normalisation of the fibre algebra: `c c̄ s = 1`. -/
theorem fibreAlgebra_c : D.c * star D.c * D.s = 1 := D.hc

end SignedFrobData

end SymPlGH.Paper.Section15Steps
