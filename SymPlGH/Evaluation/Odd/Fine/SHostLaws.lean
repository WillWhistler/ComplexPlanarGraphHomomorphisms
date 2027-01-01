module

public import SymPlGH.Evaluation.Odd.Fine.SHostAssembly
public import SymPlGH.Evaluation.Odd.Structure.OuterConjCharts
public import SymPlGH.Evaluation.Odd.Structure.OuterHostAlgebra
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints
public import SymPlGH.Core.ProbeCopyBlocks
public import SymPlGH.Evaluation.Frames.CarrierCable

/-!
# The matrix laws of the S-host in the forms of the passages (Lemma 15.16)

Lemma 15.16 and Section 13.

The laws of `SHostMatrixLaws` are written with the associators of the carriers. The library states the
same laws with the successive passages (`successiveCablePassage` for the passing strand,
`successiveCarrierPassage` for the strand passed through) and with `unitCarrierPassage`:

* `successiveCablePassage_eq_assoc`, `successiveCarrierPassage_eq_assoc`,
  `unitCarrierPassage_mul_leftUnitorAdj`: the successive passages and the unit passage written with the
  associators and unitors;
* `mulForm_of_passNatural`, `throughForm_of`, `unitForm_of_passNatural`, `throughUnitForm_of`: the laws
  in the form of `SHostMatrixLaws` from the library forms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd
open scoped Kronecker

variable {X Y Z V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] [Fintype V] [DecidableEq V]

/-- The entry of `A` times the adjoint reassociation matrix at `(v, ((x, y), z))` is `A v (x, (y,
    z))`. -/
theorem mulAssocAdj_apply (A : Matrix V (X × (Y × Z)) ℂ) (v : V) (x : X) (y : Y) (z : Z) :
    (A * (Carrier.assocMat X Y Z)ᴴ) v ((x, y), z) = A v (x, (y, z)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x, (y, z))]
  · simp [Carrier.assocMat]
  · rintro ⟨x', y', z'⟩ _ h
    simp only [conjTranspose_apply, Carrier.assocMat, of_apply]
    split_ifs with hh
    · obtain ⟨rfl, rfl, rfl⟩ := hh; exact absurd rfl h
    · simp
  · simp

/-- The entry of the adjoint reassociation matrix times `B` at `((x, (y, z)), v)` is `B ((x, y), z)
    v`. -/
theorem assocAdjMul_apply (B : Matrix ((X × Y) × Z) V ℂ) (x : X) (y : Y) (z : Z) (v : V) :
    ((Carrier.assocMat X Y Z)ᴴ * B) (x, (y, z)) v = B ((x, y), z) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((x, y), z)]
  · simp [Carrier.assocMat]
  · rintro ⟨⟨x', y'⟩, z'⟩ _ h
    simp only [conjTranspose_apply, Carrier.assocMat, of_apply]
    split_ifs with hh
    · obtain ⟨rfl, rfl, rfl⟩ := hh; exact absurd rfl h
    · simp
  · simp

/-- Entries of `(1 ⊗ₖ g) * B`. -/
theorem oneKronMul_apply (g : Matrix Y Z ℂ) (B : Matrix (X × Z) V ℂ) (a : X) (i : Y) (v : V) :
    (((1 : Matrix X X ℂ) ⊗ₖ g) * B) (a, i) v = ∑ j, g i j * B (a, j) v := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [kroneckerMap_apply]
  · intro b _ hb; simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
  · simp

/-- Entries of `(g ⊗ₖ 1) * B`. -/
theorem kronOneMul_apply (g : Matrix Y Z ℂ) (B : Matrix (Z × X) V ℂ) (i : Y) (a : X) (v : V) :
    ((g ⊗ₖ (1 : Matrix X X ℂ)) * B) (i, a) v = ∑ j, g i j * B (j, a) v := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single a]
  · simp [kroneckerMap_apply]
  · intro b _ hb; simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
  · simp

/-- **The successive passage through `Y ⊗ Y` with the associators.** -/
theorem successiveCarrierPassage_eq_assoc (g : Matrix (Y × X) (X × Y) ℂ) :
    successiveCarrierPassage g g = Carrier.assocMat Y Y X * (((1 : Matrix Y Y ℂ) ⊗ₖ g) *
      ((Carrier.assocMat Y X Y)ᴴ * ((g ⊗ₖ (1 : Matrix Y Y ℂ)) * Carrier.assocMat X Y Y))) :=
  Carrier.successiveCarrierPassage_eq_assocMat g g

/-- **The successive cable passage of `X ⊗ X` through `Y` with the associators.** -/
theorem successiveCablePassage_eq_assoc (g : Matrix (Y × X) (X × Y) ℂ) :
    successiveCablePassage g g = (Carrier.assocMat Y X X)ᴴ * ((g ⊗ₖ (1 : Matrix X X ℂ)) *
      (Carrier.assocMat X Y X * (((1 : Matrix X X ℂ) ⊗ₖ g) * (Carrier.assocMat X X Y)ᴴ))) := by
  ext ⟨y, ⟨u, s⟩⟩ ⟨⟨v, t⟩, y'⟩
  rw [assocAdjMul_apply, kronOneMul_apply]
  simp only [Fintype.sum_prod_type, Carrier.assocMat_mul_apply, oneKronMul_apply]
  change (passageBlock (successiveCablePassage g g) (u, s) (v, t)) y y' = _
  rw [passageBlock_successiveCablePassage, Matrix.mul_apply]
  simp only [passageBlock, conjTranspose_apply, Carrier.assocMat, of_apply, ite_and,
    apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_irrel]

/-- **The unit passage with the unitors.** -/
theorem unitCarrierPassage_mul_leftUnitorAdj :
    unitCarrierPassage (H := Y) * (Carrier.leftUnitorMat Y)ᴴ = (Carrier.rightUnitorMat Y)ᴴ := by
  ext ⟨y, u⟩ y'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (), Finset.sum_eq_single y]
  · simp [unitCarrierPassage, Carrier.leftUnitorMat, Carrier.rightUnitorMat, Matrix.one_apply, eq_comm]
  · intro b _ hb; simp [unitCarrierPassage, Matrix.one_apply, Ne.symm hb]
  · simp
  · intro b _ hb; exact absurd (Subsingleton.elim b ()) hb
  · simp

variable {g : Matrix (Y × X) (X × Y) ℂ}

/-- The product square of the passing strand from the library form. -/
theorem mulForm_of_passNatural {μ : Matrix X (X × X) ℂ}
    (h : MatrixPassNatural (successiveCablePassage g g) g μ) :
    g * (μ ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ μ) * (Carrier.assocMat Y X X)ᴴ * (g ⊗ₖ (1 : Matrix X X ℂ)) *
        Carrier.assocMat X Y X * ((1 : Matrix X X ℂ) ⊗ₖ g) * (Carrier.assocMat X X Y)ᴴ := by
  unfold MatrixPassNatural at h
  rw [h, successiveCablePassage_eq_assoc]
  simp only [Matrix.mul_assoc]

/-- The product square of the strand passed through from the library form. -/
theorem throughForm_of {ν : Matrix Y (Y × Y) ℂ}
    (h : g * ((1 : Matrix X X ℂ) ⊗ₖ ν) = (ν ⊗ₖ (1 : Matrix X X ℂ)) * successiveCarrierPassage g g) :
    g * ((1 : Matrix X X ℂ) ⊗ₖ ν) =
      (ν ⊗ₖ (1 : Matrix X X ℂ)) * Carrier.assocMat Y Y X * ((1 : Matrix Y Y ℂ) ⊗ₖ g) *
        (Carrier.assocMat Y X Y)ᴴ * (g ⊗ₖ (1 : Matrix Y Y ℂ)) * Carrier.assocMat X Y Y := by
  rw [h, successiveCarrierPassage_eq_assoc]
  simp only [Matrix.mul_assoc]

/-- The unit flip of the passing strand from the library form. -/
theorem unitForm_of_passNatural {p : Matrix X Unit ℂ}
    (h : MatrixPassNatural unitCarrierPassage g p) :
    g * ((p ⊗ₖ (1 : Matrix Y Y ℂ)) * (Carrier.leftUnitorMat Y)ᴴ) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ p) * (Carrier.rightUnitorMat Y)ᴴ := by
  unfold MatrixPassNatural at h
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, unitCarrierPassage_mul_leftUnitorAdj]

/-- The unit square of the strand passed through, from the unit flip of the inverse. -/
theorem throughUnitForm_of {q : Matrix Y Unit ℂ} (h : MatrixPassNatural unitCarrierPassage gᴴ q)
    (hg : g * gᴴ = 1) :
    g * (((1 : Matrix X X ℂ) ⊗ₖ q) * (Carrier.rightUnitorMat X)ᴴ) =
      (q ⊗ₖ (1 : Matrix X X ℂ)) * (Carrier.leftUnitorMat X)ᴴ := by
  unfold MatrixPassNatural at h
  have e : q ⊗ₖ (1 : Matrix X X ℂ) =
      g * ((((1 : Matrix X X ℂ) ⊗ₖ q) * unitCarrierPassage (H := X) : Matrix (X × Y) (Unit × X) ℂ)) := by
    rw [← h, ← Matrix.mul_assoc, hg, Matrix.one_mul]
  rw [e, Matrix.mul_assoc, Matrix.mul_assoc, unitCarrierPassage_mul_leftUnitorAdj]

section Conj

variable {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

/-- Entrywise conjugation commutes with Kronecker products. -/
theorem kron_map_star (A : Matrix X Y ℂ) (B : Matrix U W ℂ) :
    (A ⊗ₖ B).map star = A.map star ⊗ₖ B.map star := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp [kroneckerMap_apply]

/-- The identity is fixed by entrywise conjugation. -/
theorem one_map_star : (1 : Matrix X X ℂ).map star = 1 := by
  ext a b; simp [Matrix.one_apply]

/-- The COPY matrix is fixed by entrywise conjugation. -/
theorem coordinateCopy_map_star : (coordinateCopy (C := X)).map star = coordinateCopy := by
  ext p a; simp [coordinateCopy]

/-- The all-ones column is fixed by entrywise conjugation. -/
theorem onesCol_map_star : (onesCol X).map star = onesCol X := by
  ext a u; simp [onesCol]

/-- The unit carrier passage is fixed by entrywise conjugation. -/
theorem unitCarrierPassage_map_star : (unitCarrierPassage (H := X)).map star = unitCarrierPassage := by
  ext ⟨a, u⟩ ⟨u', b⟩; simp [unitCarrierPassage, Matrix.one_apply]

/-- Entrywise conjugation commutes with successive cables. -/
theorem successiveCablePassage_map_star (l : Matrix (Y × X) (X × Y) ℂ)
    (r : Matrix (Y × U) (U × Y) ℂ) :
    (successiveCablePassage l r).map star = successiveCablePassage (l.map star) (r.map star) := by
  ext ⟨y, ⟨u, s⟩⟩ ⟨⟨v, t⟩, y'⟩
  change star ((passageBlock l u v * passageBlock r s t) y y') =
    (passageBlock (l.map star) u v * passageBlock (r.map star) s t) y y'
  simp [Matrix.mul_apply, passageBlock, star_sum, star_mul']

/-- Entrywise conjugation commutes with successive carrier passages. -/
theorem successiveCarrierPassage_map_star (l : Matrix (Y × X) (X × Y) ℂ)
    (r : Matrix (U × X) (X × U) ℂ) :
    (successiveCarrierPassage l r).map star = successiveCarrierPassage (l.map star) (r.map star) := by
  unfold successiveCarrierPassage
  rw [starMap_conjTranspose, successiveCablePassage_map_star, starMap_conjTranspose,
    starMap_conjTranspose]

/-- **A passage naturality square with real coefficients is kept by entrywise conjugation.** -/
theorem MatrixPassNatural.map_star {source : Matrix (Y × U) (U × Y) ℂ}
    {target : Matrix (Y × W) (W × Y) ℂ} {M : Matrix W U ℂ} (h : MatrixPassNatural source target M)
    (real : M.map star = M) : MatrixPassNatural (source.map star) (target.map star) M := by
  unfold MatrixPassNatural at *
  have e := congrArg (Matrix.map · star) h
  simp only [starMap_mul, kron_map_star, one_map_star, real] at e
  exact e

end Conj

/-- **The chart product as a composite of the carrier maps** (Section 15):
`(μ_X ⊗ μ_Y)(I ⊗ u ⊗ I)` with the COPY products, written with the associators. -/
theorem openedMul_copy_eq_chain (u : Matrix (X × Y) (Y × X) ℂ) :
    Structure.openedMul (coordinateCopy (C := X))ᴴ u (coordinateCopy (C := Y))ᴴ =
      ((coordinateCopy (C := X))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((1 : Matrix (X × X) (X × X) ℂ) ⊗ₖ (coordinateCopy (C := Y))ᴴ) *
        Carrier.assocMat X X (Y × Y) * ((1 : Matrix X X ℂ) ⊗ₖ (Carrier.assocMat X Y Y)ᴴ) *
        ((1 : Matrix X X ℂ) ⊗ₖ (u ⊗ₖ (1 : Matrix Y Y ℂ))) *
        ((1 : Matrix X X ℂ) ⊗ₖ Carrier.assocMat Y X Y) * (Carrier.assocMat X Y (X × Y))ᴴ := by
  ext ⟨l, y⟩ ⟨⟨l₁, y₁⟩, ⟨l₂, y₂⟩⟩
  simp only [Matrix.mul_assoc]
  rw [kronOneMul_apply, Finset.sum_eq_single (l, l), oneKronMul_apply, Finset.sum_eq_single (y, y),
    Carrier.assocMat_mul_apply, oneKronMul_apply, Finset.sum_eq_single ((l, y), y), oneKronMul_apply]
  · simp only [Fintype.sum_prod_type, kroneckerMap_apply, oneKronMul_apply, conjTranspose_apply,
      coordinateCopy, Carrier.assocMat, of_apply, Matrix.one_apply, Structure.openedMul]
    simp [ite_and, Finset.sum_ite_irrel, mul_ite, ite_mul, eq_comm]
    try simp only [apply_ite (starRingEnd ℂ), map_one, map_zero]
    by_cases h1 : l = l₁ <;> by_cases h2 : y = y₂ <;> simp [h1, h2]
  all_goals first
    | (intro h; exact absurd (Finset.mem_univ _) h)
    | (rintro ⟨⟨a, c⟩, e⟩ _ hb
       simp only [conjTranspose_apply, Carrier.assocMat, of_apply]
       split_ifs with hh
       · obtain ⟨rfl, rfl, rfl⟩ := hh; exact absurd rfl hb
       · simp)
    | (rintro ⟨a, c⟩ _ hb
       simp only [conjTranspose_apply, coordinateCopy]
       split_ifs with hh
       · exact absurd (by rw [Prod.mk.injEq] at hh; rw [hh.1, hh.2]) hb
       · simp)


/-- **The unit of ones of `X ⊗ Y` is `η ⊗ η`.** -/
theorem onesCol_prod_eq_chain :
    onesCol (X × Y) = ((1 : Matrix X X ℂ) ⊗ₖ onesCol Y) * (Carrier.rightUnitorMat X)ᴴ * onesCol X := by
  ext ⟨x, y⟩ u
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp [onesCol, Carrier.rightUnitorMat, kroneckerMap_apply]
    · intro b _ hb; simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
    · simp
  · intro b _ hb
    rw [Matrix.mul_apply, Finset.sum_eq_zero]; · simp
    intro j _
    simp only [conjTranspose_apply, Carrier.rightUnitorMat, of_apply, kroneckerMap_apply]
    simp only [Matrix.one_apply]
    split_ifs with h1 h2 <;> simp_all
  · simp


section FourCycle

open SymPlGH.Evaluation.Odd SymPlGH.TwoSorted

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
  [Nonempty S]

/-- The four-cycle matrix of the S-host is a coisometry. -/
theorem fourCycleS_coisometry : fourCycleS C F hadamard * (fourCycleS C F hadamard)ᴴ = 1 := by
  have h := congrArg (Matrix.map · star) (transitS_coisometry C F hadamard)
  simp only [starMap_mul, starMap_conjTranspose] at h
  rw [fourCycleS, h, one_map_star]

/-- **`S` is natural for the product of `D_L`** (Lemma 15.16). -/
theorem fourCycleS_mul :
    fourCycleS C F hadamard * ((coordinateCopy (C := S))ᴴ ⊗ₖ (1 : Matrix I I ℂ)) =
      ((1 : Matrix I I ℂ) ⊗ₖ (coordinateCopy (C := S))ᴴ) * (Carrier.assocMat I S S)ᴴ *
        (fourCycleS C F hadamard ⊗ₖ (1 : Matrix S S ℂ)) * Carrier.assocMat S I S *
        ((1 : Matrix S S ℂ) ⊗ₖ fourCycleS C F hadamard) * (Carrier.assocMat S S I)ᴴ := by
  apply mulForm_of_passNatural
  rw [matrixPassNatural_copyProduct_iff]
  intro k b c
  have h := congrArg (Matrix.map · star) (transitS_mul_fine C F hadamard k b c)
  simp only [starMap_mul] at h
  have blk (k b : S) : passageBlock (fourCycleS C F hadamard) k b =
      (passageBlock (transitS C F hadamard) k b).map star := rfl
  rw [blk, blk, h]
  split_ifs <;> simp

/-- **`S` is natural for the product of `A_R`** (Lemma 15.16). -/
theorem fourCycleS_through :
    fourCycleS C F hadamard * ((1 : Matrix S S ℂ) ⊗ₖ (coordinateCopy (C := I))ᴴ) =
      ((coordinateCopy (C := I))ᴴ ⊗ₖ (1 : Matrix S S ℂ)) * Carrier.assocMat I I S *
        ((1 : Matrix I I ℂ) ⊗ₖ fourCycleS C F hadamard) * (Carrier.assocMat I S I)ᴴ *
        (fourCycleS C F hadamard ⊗ₖ (1 : Matrix I I ℂ)) * Carrier.assocMat S I I := by
  apply throughForm_of
  have h := congrArg (Matrix.map · star) (transitS_mul_outer C F hadamard)
  simp only [starMap_mul, kron_map_star, one_map_star, starMap_conjTranspose,
    coordinateCopy_map_star, successiveCarrierPassage_map_star] at h
  exact h

/-- **The unit of `D_L` passes `S`** (Lemma 15.16). -/
theorem fourCycleS_unit :
    fourCycleS C F hadamard * ((onesCol S ⊗ₖ (1 : Matrix I I ℂ)) * (Carrier.leftUnitorMat I)ᴴ) =
      ((1 : Matrix I I ℂ) ⊗ₖ onesCol S) * (Carrier.rightUnitorMat I)ᴴ := by
  apply unitForm_of_passNatural
  have h := Fine.MatrixPassNatural.map_star (transitS_unitFine C F hadamard) onesCol_map_star
  rwa [unitCarrierPassage_map_star] at h

/-- **The unit of `A_R` passes through `S`** (Lemma 15.16). -/
theorem fourCycleS_unitThrough :
    fourCycleS C F hadamard * (((1 : Matrix S S ℂ) ⊗ₖ onesCol I) * (Carrier.rightUnitorMat S)ᴴ) =
      (onesCol I ⊗ₖ (1 : Matrix S S ℂ)) * (Carrier.leftUnitorMat S)ᴴ := by
  apply throughUnitForm_of _ (fourCycleS_coisometry C F hadamard)
  have h := Fine.MatrixPassNatural.map_star (transitS_unitOuter C F hadamard) onesCol_map_star
  rwa [unitCarrierPassage_map_star, starMap_conjTranspose] at h

end FourCycle

end SymPlGH.Evaluation.Odd.Fine
