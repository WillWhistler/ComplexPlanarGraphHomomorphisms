module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinVw
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The carrier of the labels of the points of positive rank and the pins of the wires (Lemma 15.17)

Lemma 15.17.

* `equivPermMat e`: the permutation matrix of an equivalence; it is unitary;
* `pinCarrierOf F n e`: the pins of `n` pairs read on new coordinates through `e` (the restriction of the tensor power
  of the pin carrier along the permutation of `e`); `pinCarrierOf_cross`: it is passed by the crossings with its codes
  at labels `ε` with `pinPowEquiv (e d) = ε d`; `pinCarrierOf_hom`: the permutation is natural;
at the cell:
* `pinWord_hom`: the power of `V ⊗ Vᵛ` is the carrier of the word `(V Vᵛ)^p`, through `pinWordEquiv`;
* `pinCarrierD`, `pinCarrierD_cross`, `dPinPow_hom`: the carrier of the labels of the D points (functions to the pins),
  passed by the crossings with its codes at the labels `sortedTailEquiv`, and **the wire pins of the D points are
  natural** from it into the carrier of `(V Vᵛ)^(p_D)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open scoped Kronecker

section Perm

variable {Z Z' : Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']

/-- **The permutation matrix of an equivalence** `e : Z′ ≃ Z`: the entry at `(z, z′)` is `1` if `z = e z′`. -/
def equivPermMat (e : Z' ≃ Z) : Matrix Z Z' ℂ := (1 : Matrix Z Z ℂ).submatrix id e

/-- The permutation matrix of a bijection is an isometry. -/
theorem equivPermMat_iso (e : Z' ≃ Z) : (equivPermMat e)ᴴ * equivPermMat e = 1 := by
  ext a b
  simp only [equivPermMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [Finset.sum_eq_zero fun z _ => ?_]
    · simp [h]
    · by_cases h1 : z = e a
      · subst h1
        have : ¬ e a = e b := fun h' => h (e.injective h')
        simp [this]
      · simp [h1]

/-- The permutation matrix of a bijection is a coisometry. -/
theorem equivPermMat_mul_conj (e : Z' ≃ Z) : equivPermMat e * (equivPermMat e)ᴴ = 1 := by
  ext a b
  simp only [equivPermMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm a)]
  · simp [eq_comm]
  · intro z _ hz
    have : ¬ a = e z := fun h' => hz (by rw [h', Equiv.symm_apply_apply])
    simp [this]
  · simp

/-- **A matrix between permutations is the matrix read through the equivalences.** -/
theorem equivPermMat_mul_mul {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (f : Z ≃ W) (M : Matrix Z Z' ℂ) (e : W' ≃ Z') : equivPermMat f * M * equivPermMat e = M.submatrix f.symm e := by
  ext w w'
  simp only [equivPermMat, Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
  rw [Finset.sum_eq_single (e w')]
  · rw [Finset.sum_eq_single (f.symm w)]
    · simp
    · intro z _ hz
      have : ¬ w = f z := fun h' => hz (by rw [h', Equiv.symm_apply_apply])
      simp [this]
    · simp
  · intro z _ hz
    simp [hz]
  · simp

/-- The adjoint of the permutation matrix of `e` is that of `e.symm`. -/
theorem equivPermMat_conjTranspose (e : Z' ≃ Z) : (equivPermMat e)ᴴ = equivPermMat e.symm := by
  ext a b
  simp only [equivPermMat, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
  by_cases h : b = e a
  · subst h; simp
  · have : ¬ a = e.symm b := fun h' => h (by rw [h', Equiv.apply_symm_apply])
    simp [h, this, eq_comm]

/-- The permutation matrix of the identity is the identity. -/
theorem equivPermMat_refl : equivPermMat (Equiv.refl Z) = 1 := by
  ext a b
  rfl

/-- The permutation matrix of a product of bijections is the Kronecker product of their permutation
    matrices. -/
theorem equivPermMat_prodCongr {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (e₁ : Z' ≃ Z) (e₂ : Y' ≃ Y) : equivPermMat (e₁.prodCongr e₂) = equivPermMat e₁ ⊗ₖ equivPermMat e₂ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [equivPermMat, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply, Equiv.prodCongr_apply, Prod.map,
    Matrix.one_apply, Prod.mk.injEq, ite_and]
  split_ifs <;> simp

end Perm

section PinCarrier

variable (F : CodeFamily Bool) {Z' : Type} [Fintype Z'] [DecidableEq Z'] (n : ℕ)
  (e : Z' ≃ powTy (F.X false × F.X true) n)

/-- **The pins of `n` pairs read through `e`**: the restriction of the tensor power of the pin carrier along the
permutation of `e`. -/
def pinCarrierOf : F.Carrier Z' :=
  ((pinC F).pow n).restrict (equivPermMat e) (equivPermMat_iso e) fun s a b => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, equivPermMat_mul_conj, Matrix.one_mul]

/-- **The permutation is natural** from the pins read through `e` to the pins. -/
theorem pinCarrierOf_hom : Carrier.Hom (pinCarrierOf F n e) ((pinC F).pow n) (equivPermMat e) :=
  Carrier.Hom.restrict _ _ _ _

/-- **The pins read through `e` are passed by the crossings with their codes**, at labels `ε` with
`pinPowEquiv (e d) = ε d`. -/
theorem pinCarrierOf_cross (ε : Z' ≃ F.Tup (pairSorts n)) (he : ∀ d, pinPowEquiv F n (e d) = ε d) :
    F.CrossCarrier (pinCarrierOf F n e) (pairSorts n) ε := by
  intro r x x' A C
  have hb : passageBlock ((pinCarrierOf F n e).pass r) x x' =
      (passageBlock (((pinC F).pow n).pass r) x x').submatrix e e := by
    rw [pinCarrierOf, Carrier.restrict_pass, Carrier.passageBlock_restrictPass, equivPermMat_conjTranspose,
      equivPermMat_mul_mul, Equiv.symm_symm]
  have k := pinPow_cross F n r x x' (e A) (e C)
  rw [he, he] at k
  change star (passageBlock ((pinCarrierOf F n e).pass r) x x' A C) = _
  rw [hb]
  exact k

end PinCarrier


namespace Record

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords}

open scoped Notation.YB Notation.PcY

/-- **The power of `V ⊗ Vᵛ` is the carrier of the word `(V Vᵛ)^p`**, through `pinWordEquiv`. -/
theorem pinWord_hom : ∀ p, Carrier.Hom ((Y.M.L1.tensor Y.M.Lv).pow p) (Fine.wordCar (PcY) (pinWord p))
    (equivPermMat (pinWordEquiv Y p).symm)
  | 0 => by
    show Carrier.Hom (Carrier.unitC _) (Carrier.unitC _) (equivPermMat (Equiv.refl Unit))
    rw [equivPermMat_refl]
    exact Carrier.Hom.id _
  | p + 1 => by
    show Carrier.Hom ((Y.M.L1.tensor Y.M.Lv).tensor ((Y.M.L1.tensor Y.M.Lv).pow p))
      ((Y.M.L1.tensor Y.M.Lv).tensor (Fine.wordCar (PcY) (pinWord p)))
      (equivPermMat ((Equiv.refl (Fin q × Fin q)).prodCongr (pinWordEquiv Y p)).symm)
    rw [Equiv.prodCongr_symm, equivPermMat_prodCongr, Equiv.refl_symm, equivPermMat_refl]
    exact (Carrier.Hom.id _).kron (pinWord_hom p)

/-- **The carrier of the labels of the D points**: the functions from the D points to the pins, the pins of the D
points read through `dPinEquiv`. -/
abbrev pinCarrierD : S.outer.Carrier ({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true) :=
  pinCarrierOf S.outer (Fintype.card {a // ¬ Cd.RankZero a}) (dPinEquiv (Cd := Cd)).symm

/-- **The labels of the D points are passed by the crossings with their codes**, at the labels `sortedTailEquiv`
(the premise `hQ` of `sortsLeftD_lift_sorted_rightCompress`). -/
theorem pinCarrierD_cross :
    S.outer.CrossCarrier (pinCarrierD (Cd := Cd)) (pairSorts (Fintype.card {a // ¬ Cd.RankZero a}))
      (sortedTailEquiv S.outer Cd.RankZero).symm :=
  pinCarrierOf_cross S.outer _ _ _ fun d => by simp [dPinEquiv]

/-- **The wire pins of the D points are natural** from the labels of the D points into the carrier of
`(V Vᵛ)^(p_D)` (the premise `hpin` of `sortsLeftD_lift_sorted_rightCompress`). -/
theorem dPinPow_hom : Carrier.Hom (pinCarrierD (Cd := Cd))
    (Fine.wordCar (PcY) (pinWord (Fintype.card {a // ¬ Cd.RankZero a}))) (dPinPow Y (Cd := Cd)) := by
  have h := (pinCarrierOf_hom S.outer (Fintype.card {a // ¬ Cd.RankZero a}) (dPinEquiv (Cd := Cd)).symm).comp
    ((kronPow_hom Y.M.wirePin_hom (Fintype.card {a // ¬ Cd.RankZero a})).comp
      (pinWord_hom Y (Fintype.card {a // ¬ Cd.RankZero a})))
  rw [equivPermMat_mul_mul, Equiv.symm_symm] at h
  exact h

end RNatCell

end Record

end SymPlGH.Evaluation.Odd
