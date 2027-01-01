module

public import SymPlGH.Paper.Section15CentreTowerBase
public import SymPlGH.Paper.Section15ReferenceExtension

/-!
# Letters of a reference read in numbered coordinates

A reference `(X, m, η)` read through a unitary numbering `ι : X → Fin k'` of its coordinates is the reference
`(numberedMul ι m, numberedUnit ι η)` on `Fin k'`. Its letters are the letters of the old reference read through
`ι`:

* `wireConj ι P`: a passage with its passing wire read through `ι` (each block `B` replaced by `ιᴴ B ι`); it keeps
  naturality (`MatrixPassNatural.wireConj`), the successive passage of two cables (`wireConj_successive`) and the
  unit passage (`wireConj_unitCarrierPassage`);
* `numberedPass ι c`: a passage through the reference read through `ι`, `(1 ⊗ ιᴴ) c (ι ⊗ 1)`, with adjoint
  `wireConj ι cᴴ`;
* `ReferenceLetter.numbered`: **a letter of the reference is a letter of the reference in numbered
  coordinates**, with the same coordinates, product and unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section Wire

variable {Y Y' U V : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V] (ι : Matrix Y Y' ℂ)

/-- A passage with its passing wire read through `ι`: each block `B` becomes `ιᴴ B ι`. -/
def wireConj (P : Matrix (Y × U) (U × Y) ℂ) : Matrix (Y' × U) (U × Y') ℂ :=
  fun a b => (ιᴴ * passageBlock P a.2 b.1 * ι) a.1 b.2

theorem passageBlock_wireConj (P : Matrix (Y × U) (U × Y) ℂ) (u v : U) :
    passageBlock (wireConj ι P) u v = ιᴴ * passageBlock P u v * ι := rfl

/-- **Reading the passing wire through `ι` keeps naturality.** -/
theorem MatrixPassNatural.wireConj {s : Matrix (Y × U) (U × Y) ℂ} {t : Matrix (Y × V) (V × Y) ℂ}
    {M : Matrix V U ℂ} (h : MatrixPassNatural s t M) :
    MatrixPassNatural (wireConj ι s) (wireConj ι t) M := by
  rw [matrixPassNatural_iff_block] at h ⊢
  intro v u
  simp only [passageBlock_wireConj]
  have e : ∀ (W : Type) [Fintype W] (f : W → ℂ) (B : W → Matrix Y Y ℂ),
      (∑ w, f w • (ιᴴ * B w * ι)) = ιᴴ * (∑ w, f w • B w) * ι := by
    intro W _ f B
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e, e, h v u]

/-- **Reading the wire through a coisometry `ι` commutes with the successive passage of two cables.** -/
theorem wireConj_successive {S : Type} [Fintype S] [DecidableEq S] (hι : ι * ιᴴ = 1)
    (a : Matrix (Y × U) (U × Y) ℂ) (b : Matrix (Y × S) (S × Y) ℂ) :
    wireConj ι (successiveCablePassage a b) = successiveCablePassage (wireConj ι a) (wireConj ι b) := by
  ext ⟨y, u, s⟩ ⟨⟨v, t⟩, z⟩
  change (ιᴴ * (passageBlock a u v * passageBlock b s t) * ι) y z =
    ((ιᴴ * passageBlock a u v * ι) * (ιᴴ * passageBlock b s t * ι)) y z
  have key : ιᴴ * (passageBlock a u v * passageBlock b s t) * ι =
      (ιᴴ * passageBlock a u v * ι) * (ιᴴ * passageBlock b s t * ι) := by
    calc ιᴴ * (passageBlock a u v * passageBlock b s t) * ι
        = ιᴴ * passageBlock a u v * (ι * ιᴴ) * passageBlock b s t * ι := by
          rw [hι, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [key]

/-- The wire read through `ι` is the conjugation `(ιᴴ ⊗ 1) P (1 ⊗ ι)`. -/
theorem wireConj_eq (P : Matrix (Y × U) (U × Y) ℂ) :
    wireConj ι P = (ιᴴ ⊗ₖ (1 : Matrix U U ℂ)) * P * ((1 : Matrix U U ℂ) ⊗ₖ ι) := by
  ext ⟨y', u⟩ ⟨v, z'⟩
  simp only [wireConj, passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **Reading the wire through an isometry keeps the unit passage.** -/
theorem wireConj_unitCarrierPassage (hι : ιᴴ * ι = 1) :
    wireConj ι (unitCarrierPassage (H := Y)) = unitCarrierPassage (H := Y') := by
  ext ⟨y, u⟩ ⟨v, z⟩
  change (ιᴴ * passageBlock (unitCarrierPassage (H := Y)) u v * ι) y z = _
  have e : passageBlock (unitCarrierPassage (H := Y)) u v = 1 := rfl
  rw [e, Matrix.mul_one, hι]
  rfl

end Wire

section Numbered

variable {X : Type} [Fintype X] [DecidableEq X] {k' : ℕ} {ι : Matrix X (Fin k') ℂ}
  {Y : Type} [Fintype Y] [DecidableEq Y]

variable (ι) in
/-- A passage through the reference read in the numbered coordinates `ι`: `(1 ⊗ ιᴴ) c (ι ⊗ 1)`. -/
def numberedPass (c : Matrix (Y × X) (X × Y) ℂ) : Matrix (Y × Fin k') (Fin k' × Y) ℂ :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * c * (ι ⊗ₖ (1 : Matrix Y Y ℂ))

variable (iso : ιᴴ * ι = 1) (iso' : ι * ιᴴ = 1)

variable (ι) in
theorem numberedPass_adjoint (c : Matrix (Y × X) (X × Y) ℂ) : (numberedPass ι c)ᴴ = wireConj ι cᴴ := by
  rw [wireConj_eq]
  unfold numberedPass
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

include iso iso' in
theorem numberedPass_unitary {c : Matrix (Y × X) (X × Y) ℂ} (cu : cᴴ * c = 1) :
    (numberedPass ι c)ᴴ * numberedPass ι c = 1 := by
  have hA : ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) = (1 : Matrix (Y × X) (Y × X) ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, iso', one_kronecker_one]
  have hB : (ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) = (1 : Matrix (Fin k' × Y) (Fin k' × Y) ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, iso, Matrix.one_mul,
      one_kronecker_one]
  have e : (numberedPass ι c)ᴴ * numberedPass ι c = (ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * (cᴴ *
      ((((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ)) * (c * (ι ⊗ₖ (1 : Matrix Y Y ℂ))))) := by
    unfold numberedPass
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e, hA, Matrix.one_mul, ← Matrix.mul_assoc cᴴ, cu, Matrix.one_mul, hB]

include iso iso' in
theorem numberedPass_unitary' {c : Matrix (Y × X) (X × Y) ℂ} (cu' : c * cᴴ = 1) :
    numberedPass ι c * (numberedPass ι c)ᴴ = 1 := by
  have hA : ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ)ᴴ = (1 : Matrix (Y × Fin k') (Y × Fin k') ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, iso, one_kronecker_one]
  have hB : (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * (ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ = (1 : Matrix (X × Y) (X × Y) ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, iso', Matrix.one_mul,
      one_kronecker_one]
  have e : numberedPass ι c * (numberedPass ι c)ᴴ = ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * (c *
      (((ι ⊗ₖ (1 : Matrix Y Y ℂ)) * (ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) * (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ)ᴴ))) := by
    unfold numberedPass
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e, hB, Matrix.one_mul, ← Matrix.mul_assoc c, cu', Matrix.one_mul, hA]

include iso' in
/-- The old passage goes to the numbered one along `ιᴴ`. -/
theorem numberedPass_natural (c : Matrix (Y × X) (X × Y) ℂ) : MatrixPassNatural c (numberedPass ι c) ιᴴ := by
  unfold MatrixPassNatural numberedPass
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, iso', Matrix.one_mul, one_kronecker_one, Matrix.mul_one]

include iso' in
/-- The numbered passage goes to the old one along `ι`. -/
theorem numberedPass_natural' (c : Matrix (Y × X) (X × Y) ℂ) : MatrixPassNatural (numberedPass ι c) c ι := by
  unfold MatrixPassNatural numberedPass
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, iso', Matrix.one_mul,
    one_kronecker_one, Matrix.one_mul]

variable {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}

include iso iso' in
/-- **A letter of a reference is a letter of the reference read in numbered coordinates**, with the passage
`(1 ⊗ ιᴴ) c (ι ⊗ 1)` and the same coordinates, product and unit. -/
def ReferenceLetter.numbered (ℓ : ReferenceLetter m η) : ReferenceLetter (numberedMul ι m) (numberedUnit ι η) where
  Y := ℓ.Y
  c := numberedPass ι ℓ.c
  cu := numberedPass_unitary iso iso' ℓ.cu
  cu' := numberedPass_unitary' iso iso' ℓ.cu'
  natRef := by
    have h := MatrixPassNatural.mul
      (MatrixPassNatural.kronecker (numberedPass_natural iso' ℓ.c) (numberedPass_natural iso' ℓ.c))
      (MatrixPassNatural.mul ℓ.natRef (numberedPass_natural' iso' ℓ.c))
    have e : ιᴴ ⊗ₖ ιᴴ * (mᴴ * ι) = (numberedMul ι m)ᴴ := by
      simp only [numberedMul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rwa [e] at h
  unitRef := MatrixPassNatural.mul (numberedPass_natural iso' ℓ.c) ℓ.unitRef
  μ := ℓ.μ
  v := ℓ.v
  laws := ℓ.laws
  natLetter := by
    rw [numberedPass_adjoint, ← wireConj_successive ι iso']
    exact MatrixPassNatural.wireConj ι ℓ.natLetter
  unitLetter := by
    rw [numberedPass_adjoint, ← wireConj_unitCarrierPassage ι iso]
    exact MatrixPassNatural.wireConj ι ℓ.unitLetter

theorem ReferenceLetter.numbered_c (ℓ : ReferenceLetter m η) :
    (ℓ.numbered iso iso').c = numberedPass ι ℓ.c := rfl

theorem ReferenceLetter.numbered_Y (ℓ : ReferenceLetter m η) : (ℓ.numbered iso iso').Y = ℓ.Y := rfl

end Numbered

end SymPlGH.Paper.Section15
