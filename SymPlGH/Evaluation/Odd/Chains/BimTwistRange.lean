module

public import SymPlGH.Evaluation.Odd.Chains.BimTwisted
public import SymPlGH.Evaluation.Odd.Chains.BimEnd
public import SymPlGH.Evaluation.Odd.Chains.CutWire
public import SymPlGH.Evaluation.Odd.Chains.BimSeed

@[expose] public section

attribute [local simp] Function.swap

/-!
# Ranges, cuts, duals and seeds of twisted correspondences

See Section 44.

For a star automorphism `a` of the reference:

* `Twisted.range`, `Twisted.rangeι`: for maps `q`, `q'` of the two components with `u q = q' u`, self-adjoint and
  idempotent, the ranges in the chosen coordinates `v`, `v'` with the twisted unitary `v'^* u v`, and the inclusion;
  `Twisted.cut`: the cuts `zX`, `z'X'` by central projections with `a(z) = z'`;
* `TwistIso.dual`, `Twisted.dual`: the genuine duals with the conjugate unitary `ū`; the evaluation and the
  coevaluation are natural for twisted unitaries (`TwistIso.dualEv_comm`, `TwistIso.dualCoev_comm`), so
  `Twisted.dualEnd` is the end algebra `M Mᵛ` with both components the end algebras of the components;
* `Twisted.central`: the multiplications by central elements `z`, `a(z)` of the unit; `Twisted.seed`: the seeds
  `x ↦ x ε`, `x ↦ x ε'` of central vectors with `u ε = ε'`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K}

/-- A unitary intertwining two matrices intertwines them through its adjoint: `U A = B U` gives `A Uᴴ = Uᴴ B`. -/
theorem bim_adj_swap {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {U : Matrix β α ℂ}
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (h : U * A = B * U) :
    A * Uᴴ = Uᴴ * B := by
  calc A * Uᴴ = Uᴴ * (U * A) * Uᴴ := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
    _ = Uᴴ * B := by rw [h, Matrix.mul_assoc, Matrix.mul_assoc, hU', Matrix.mul_one]

section Rect

variable {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `famRows_mul_kron` for rectangular factors. -/
theorem bim_famRows_mul_kron (G : n → Matrix ι ι ℂ) (A B : Matrix ι κ ℂ) :
    famRows G * (A ⊗ₖ B) = famRows (fun i => Aᵀ * G i * B) := by
  ext i ⟨s, t⟩
  simp only [famRows_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

/-- `kron_mul_famCols` for rectangular factors. -/
theorem bim_kron_mul_famCols (A B : Matrix κ ι ℂ) (G : n → Matrix ι ι ℂ) :
    (A ⊗ₖ B) * famCols G = famCols (fun j => A * G j * Bᵀ) := by
  ext ⟨s, t⟩ j
  simp only [famCols_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

end Rect

namespace BimCat

namespace TwistIso

variable {X Y : BimCat F}

/-- **The twisted unitary of the genuine duals**: the entrywise conjugate `ū = (Uᴴ)ᵀ`. -/
def dual (u : TwistIso a X Y) : TwistIso a (dualObj X) (dualObj Y) where
  U := u.Uᴴᵀ
  adj_mul := by
    change (u.Uᴴᵀ)ᴴ * u.Uᴴᵀ = (1 : Matrix X.bim.ι X.bim.ι ℂ)
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, conjTranspose_conjTranspose, ← transpose_mul,
      u.adj_mul, transpose_one]
  mul_adj := by
    change u.Uᴴᵀ * (u.Uᴴᵀ)ᴴ = (1 : Matrix Y.bim.ι Y.bim.ι ℂ)
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, conjTranspose_conjTranspose, ← transpose_mul,
      u.mul_adj, transpose_one]
  left_comm k := by
    change u.Uᴴᵀ * (X.bim.right (op k))ᵀ = (Y.bim.right (op (a k)))ᵀ * u.Uᴴᵀ
    rw [← transpose_mul, ← transpose_mul, bim_adj_swap u.adj_mul u.mul_adj (u.right_comm k)]
  right_comm k := by
    change u.Uᴴᵀ * (X.bim.left k)ᵀ = (Y.bim.left (a k))ᵀ * u.Uᴴᵀ
    rw [← transpose_mul, ← transpose_mul, bim_adj_swap u.adj_mul u.mul_adj (u.left_comm k)]

/-- The coordinates of `Mᵛ ⊗ M`, read on the coordinates of the letters. -/
abbrev dualEvE (M : BimCat F) : Matrix (M.bim.ι × M.bim.ι) (Fin (bc (dualObj M) M).d) ℂ := (bc (dualObj M) M).E

/-- The coordinates of `M ⊗ Mᵛ`, read on the coordinates of the letters. -/
abbrev dualCoevE (M : BimCat F) : Matrix (M.bim.ι × M.bim.ι) (Fin (bc M (dualObj M)).d) ℂ := (bc M (dualObj M)).E

/-- The range projection of the dual evaluation embedding is `∑ l, (left (b l))ᵀ ⊗ₖ left (b l)`. -/
theorem dualEvE_range (M : BimCat F) :
    dualEvE M * (dualEvE M)ᴴ = ∑ l, (M.bim.left (F.b l))ᵀ ⊗ₖ M.bim.left (F.b l) :=
  (bc (dualObj M) M).range

/-- The range projection of the dual coevaluation embedding is `∑ l, right (b l) ⊗ₖ (right (b
    l))ᵀ`. -/
theorem dualCoevE_range (M : BimCat F) :
    dualCoevE M * (dualCoevE M)ᴴ = ∑ l, M.bim.right (op (F.b l)) ⊗ₖ (M.bim.right (op (F.b l)))ᵀ :=
  (bc M (dualObj M)).range

/-- The matrix of the evaluation of the genuine dual: `ev = ev♭ E`. -/
theorem mat_dualEv (M : BimCat F) : mat (dualEv M) = M.dualEvFlat * dualEvE M := by
  have h := SymPlGH.Decision.Spaces.Pair.BalObj.mat_eq_bflat M.evB
  rw [M.evB_flat] at h
  refine h.trans ?_
  change (1 : Matrix (Fin F.k) (Fin F.k) ℂ)ᴴ * M.dualEvFlat *
    (((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) * dualEvE M) = M.dualEvFlat * dualEvE M
  rw [conjTranspose_one, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]

/-- The matrix of the coevaluation of the genuine dual: `coev = Eᴴ coev♭`. -/
theorem mat_dualCoev (M : BimCat F) : mat (dualCoev M) = (dualCoevE M)ᴴ * M.dualCoevFlat := by
  have h := SymPlGH.Decision.Spaces.Pair.BalObj.mat_eq_bflat M.coevB
  rw [M.coevB_flat] at h
  refine h.trans ?_
  change (((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) * dualCoevE M)ᴴ *
    M.dualCoevFlat * (1 : Matrix (Fin F.k) (Fin F.k) ℂ) = (dualCoevE M)ᴴ * M.dualCoevFlat
  rw [Matrix.mul_one, one_kronecker_one, Matrix.one_mul]

/-- The flat evaluation is natural for twisted unitaries: `autMat a ev♭_X = ev♭_Y (ū ⊗ U)`. -/
theorem dualEvFlat_comm (u : TwistIso a X Y) :
    F.autMat a * X.dualEvFlat = Y.dualEvFlat * (u.Uᴴᵀ ⊗ₖ u.U) := by
  unfold dualEvFlat
  rw [mul_famRows, bim_famRows_mul_kron, transpose_transpose]
  congr 1
  funext i
  have hr : X.bim.right (op (a.symm (F.b i))) = u.Uᴴ * Y.bim.right (op (F.b i)) * u.U := by
    have h := u.right_comm (a.symm (F.b i))
    rw [StarAlgEquiv.apply_symm_apply] at h
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, u.adj_mul, Matrix.one_mul]
  rw [← hr, right_expand X (a.symm (F.b i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [RefFrobenius.autMat_apply, F.trace_comm (F.b j), ← F.tau_map a (a.symm (F.b i) * F.b j),
    map_mul a (a.symm (F.b i)) (F.b j), StarAlgEquiv.apply_symm_apply]

/-- The flat coevaluation is natural for twisted unitaries: `(U ⊗ ū) coev♭_X = coev♭_Y autMat a`. -/
theorem dualCoevFlat_comm (u : TwistIso a X Y) :
    (u.U ⊗ₖ u.Uᴴᵀ) * X.dualCoevFlat = Y.dualCoevFlat * F.autMat a := by
  unfold dualCoevFlat
  rw [bim_kron_mul_famCols, famCols_mul, transpose_transpose]
  congr 1
  funext j
  have hl : u.U * X.bim.left (F.b j) * u.Uᴴ = Y.bim.left (a (F.b j)) := by
    rw [u.left_comm, Matrix.mul_assoc, u.mul_adj, Matrix.mul_one]
  rw [hl, left_expand Y (a (F.b j))]
  rfl

/-- **The evaluation of the genuine dual is natural for twisted unitaries.** -/
theorem dualEv_comm (u : TwistIso a X Y) :
    (unit F a).U * mat (dualEv X) = mat (dualEv Y) * (u.dual.tensor u).U := by
  have key : F.autMat a * (X.dualEvFlat * dualEvE X) =
      Y.dualEvFlat * dualEvE Y * ((dualEvE Y)ᴴ * (u.Uᴴᵀ ⊗ₖ u.U) * dualEvE X) := by
    rw [← Matrix.mul_assoc (F.autMat a) X.dualEvFlat (dualEvE X), dualEvFlat_comm u]
    calc Y.dualEvFlat * (u.Uᴴᵀ ⊗ₖ u.U) * dualEvE X
        = Y.dualEvFlat * (∑ l, (Y.bim.left (F.b l))ᵀ ⊗ₖ Y.bim.left (F.b l)) * (u.Uᴴᵀ ⊗ₖ u.U) * dualEvE X := by
          rw [Y.dualEvFlat_balanced]
      _ = _ := by rw [← dualEvE_range Y]; simp only [Matrix.mul_assoc]
  rw [mat_dualEv X, mat_dualEv Y]
  exact key

/-- **The coevaluation of the genuine dual is natural for twisted unitaries.** -/
theorem dualCoev_comm (u : TwistIso a X Y) :
    (u.tensor u.dual).U * mat (dualCoev X) = mat (dualCoev Y) * (unit F a).U := by
  have key : (dualCoevE Y)ᴴ * (u.U ⊗ₖ u.Uᴴᵀ) * dualCoevE X * ((dualCoevE X)ᴴ * X.dualCoevFlat) =
      (dualCoevE Y)ᴴ * Y.dualCoevFlat * F.autMat a := by
    rw [Matrix.mul_assoc (dualCoevE Y)ᴴ Y.dualCoevFlat, ← dualCoevFlat_comm u]
    calc (dualCoevE Y)ᴴ * (u.U ⊗ₖ u.Uᴴᵀ) * dualCoevE X * ((dualCoevE X)ᴴ * X.dualCoevFlat)
        = (dualCoevE Y)ᴴ * (u.U ⊗ₖ u.Uᴴᵀ) * (dualCoevE X * (dualCoevE X)ᴴ * X.dualCoevFlat) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [dualCoevE_range X, X.dualCoevFlat_balanced, Matrix.mul_assoc]
  rw [mat_dualCoev X, mat_dualCoev Y]
  exact key

/-- **Twisted unitaries are natural for the seeds of central vectors carried to each other**: `U ε = ε'` gives
`U (x ε) = (a(x)) ε'` on the basis, `U cols(ε) = cols(ε') autMat a`. -/
theorem unitColumns_comm (u : TwistIso a X Y) {ε : Matrix X.bim.ι Unit ℂ} {ε' : Matrix Y.bim.ι Unit ℂ}
    (h : u.U * ε = ε') :
    u.U * Fine.unitColumns F X.bim ε = Fine.unitColumns F Y.bim ε' * F.autMat a := by
  ext q j
  have l : (u.U * Fine.unitColumns F X.bim ε) q j = (Y.bim.left (a (F.b j)) * ε') q () := by
    rw [← h, ← Matrix.mul_assoc, ← u.left_comm, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  have r : (Fine.unitColumns F Y.bim ε' * F.autMat a) q j = (Y.bim.left (a (F.b j)) * ε') q () := by
    rw [left_expand Y (a (F.b j)), Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [l, r]

end TwistIso

namespace Twisted

variable {X Y : Twisted F a}

/-- **The range of a projection of twisted correspondences**: the ranges of the two components in their chosen
coordinates `v`, `v'`, with the twisted unitary `v'^* u v`. -/
def range (X : Twisted F a) (q : X ⟶ X) (idem : q.fst ≫ q.fst = q.fst) (sa : adj q.fst = q.fst)
    (idem' : q.snd ≫ q.snd = q.snd) (sa' : adj q.snd = q.snd) : Twisted F a where
  fst := rangeObj q.fst idem sa
  snd := rangeObj q.snd idem' sa'
  u :=
    { U := (isoMat (mat q.snd))ᴴ * X.u.U * isoMat (mat q.fst)
      adj_mul := bim_compress_adj_mul (range_spec q.fst idem sa).2 (range_spec q.snd idem' sa').2
        (range_spec q.fst idem sa).1 q.comm.symm X.u.adj_mul
      mul_adj := bim_compress_mul_adj (range_spec q.fst idem sa).2 (range_spec q.snd idem' sa').2
        (range_spec q.snd idem' sa').1 q.comm.symm X.u.mul_adj
      left_comm := fun k => bim_compress_intertwine (range_spec q.fst idem sa).2 (range_spec q.snd idem' sa').2
        (range_spec q.fst idem sa).1 (range_spec q.snd idem' sa').1 q.comm.symm (q.fst.left_comm k)
        (X.u.left_comm k)
      right_comm := fun k => bim_compress_intertwine (range_spec q.fst idem sa).2
        (range_spec q.snd idem' sa').2 (range_spec q.fst idem sa).1 (range_spec q.snd idem' sa').1 q.comm.symm
        (q.fst.right_comm (op k)) (X.u.right_comm k) }

/-- **The inclusion of the range of a projection of twisted correspondences.** -/
def rangeι (X : Twisted F a) (q : X ⟶ X) (idem : q.fst ≫ q.fst = q.fst) (sa : adj q.fst = q.fst)
    (idem' : q.snd ≫ q.snd = q.snd) (sa' : adj q.snd = q.snd) : range X q idem sa idem' sa' ⟶ X where
  fst := BimCat.rangeι q.fst idem sa
  snd := BimCat.rangeι q.snd idem' sa'
  comm := by
    change X.u.U * isoMat (mat q.fst) =
      isoMat (mat q.snd) * ((isoMat (mat q.snd))ᴴ * X.u.U * isoMat (mat q.fst))
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (range_spec q.snd idem' sa').2, ← q.comm, Matrix.mul_assoc,
      range_q_v q.fst idem sa]

/-- The projection of a twisted correspondence by central projections `z`, `z' = a(z)` of the components. -/
def cutProj (X : Twisted F a) (z z' : K) (hz : ∀ k, z * k = k * z) (hz' : ∀ k, z' * k = k * z')
    (h : a z = z') : X ⟶ X where
  fst := BimCat.cutProj z hz X.fst
  snd := BimCat.cutProj z' hz' X.snd
  comm := by
    change X.u.U * mat (unitLeft (centralUnit z hz) X.fst) = mat (unitLeft (centralUnit z' hz') X.snd) * X.u.U
    rw [mat_unitLeft, mat_unitLeft, X.u.left_comm, h]

/-- **The cut `zX`, `z'X'` of a twisted correspondence** by central self-adjoint projections `z` and `z' = a(z)`: the
components are the cut objects of the components. -/
def cut (X : Twisted F a) (z z' : K) (hz : ∀ k, z * k = k * z) (hz' : ∀ k, z' * k = k * z') (h : a z = z')
    (hidem : z * z = z) (hidem' : z' * z' = z') (hstar : star z = z) (hstar' : star z' = z') : Twisted F a :=
  range X (cutProj X z z' hz hz' h) (cutProj_idem z hz X.fst hidem) (cutProj_sa z hz X.fst hstar)
    (cutProj_idem z' hz' X.snd hidem') (cutProj_sa z' hz' X.snd hstar')

/-- The inclusion of the cut. -/
def cutι (X : Twisted F a) (z z' : K) (hz : ∀ k, z * k = k * z) (hz' : ∀ k, z' * k = k * z') (h : a z = z')
    (hidem : z * z = z) (hidem' : z' * z' = z') (hstar : star z = z) (hstar' : star z' = z') :
    cut X z z' hz hz' h hidem hidem' hstar hstar' ⟶ X :=
  rangeι X (cutProj X z z' hz hz' h) (cutProj_idem z hz X.fst hidem) (cutProj_sa z hz X.fst hstar)
    (cutProj_idem z' hz' X.snd hidem') (cutProj_sa z' hz' X.snd hstar')

/-- **The genuine dual of a twisted correspondence.** -/
def dual (X : Twisted F a) : Twisted F a := ⟨dualObj X.fst, dualObj X.snd, X.u.dual⟩

/-- The evaluation of the genuine dual. -/
def dualEv (X : Twisted F a) : tensorObj (dual X) X ⟶ unitObj :=
  ⟨BimCat.dualEv X.fst, BimCat.dualEv X.snd, TwistIso.dualEv_comm X.u⟩

/-- The coevaluation of the genuine dual. -/
def dualCoev (X : Twisted F a) : unitObj ⟶ tensorObj X (dual X) :=
  ⟨BimCat.dualCoev X.fst, BimCat.dualCoev X.snd, TwistIso.dualCoev_comm X.u⟩

/-- **The end algebra `M Mᵛ` of a twisted correspondence** with the scale `c`: both components are the end algebras
of the components. -/
def dualEnd (X : Twisted F a) (c : ℂ) : EndAlgebra (monoidalDagger (F := F) (a := a)) where
  M := X
  Md := dual X
  ev := c⁻¹ • dualEv X
  unit := c • dualCoev X

/-- **The multiplications of the unit by central elements `z` and `z' = a(z)`.** -/
def central (z z' : K) (hz : ∀ k, z * k = k * z) (hz' : ∀ k, z' * k = k * z') (h : a z = z') :
    (unitObj : Twisted F a) ⟶ unitObj :=
  ⟨centralUnit z hz, centralUnit z' hz', by
    change F.autMat a * F.leftMat z = F.leftMat z' * F.autMat a
    rw [F.autMat_leftMat a z, h]⟩

/-- **The seeds `x ↦ x ε`, `x ↦ x ε'`** of central vectors carried to each other by the twisted unitary. -/
def seed (X : Twisted F a) (ε : Matrix X.fst.bim.ι Unit ℂ) (ε' : Matrix X.snd.bim.ι Unit ℂ)
    (central : ∀ y : Kᵐᵒᵖ, X.fst.bim.right y * ε = X.fst.bim.left (unop y) * ε)
    (central' : ∀ y : Kᵐᵒᵖ, X.snd.bim.right y * ε' = X.snd.bim.left (unop y) * ε')
    (h : X.u.U * ε = ε') : (unitObj : Twisted F a) ⟶ X :=
  ⟨seedHom X.fst ε central, seedHom X.snd ε' central', TwistIso.unitColumns_comm X.u h⟩

end Twisted

end BimCat

end SymPlGH.Evaluation.Odd.Chains
