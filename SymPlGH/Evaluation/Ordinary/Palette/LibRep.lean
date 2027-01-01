module

public import SymPlGH.Evaluation.Ordinary.LibraryAlphabet

@[expose] public section

attribute [local simp] Function.swap

/-!
# Multiples of readings of the library alphabet

Lemma 17.7 (the coupons are diagrams of the parity calculus of `{B; w}` up to known scalars; every
coupon is an actual coupon on even words). A matrix between two words of one letter is
**represented** in an ordered tensor library
(`LibRep`) when it is a multiple of the reading of a diagram of the library alphabet. Represented
matrices are closed under composition, Kronecker product, adjoint and scalars, contain the
coherence maps and every placed matrix (`LibRep.gen`), and, in a library with the wire, the unit and
conjugation, a represented matrix may be read between any two words with the same flat ports
(`LibRep.retype`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open PlanarHom SymPlGH
open scoped Matrix Kronecker

variable {n : ℕ} (Lib : OrderedTensorLibrary (Fin n) ℂ)

/-- The reading of a diagram of the library alphabet, on the coordinates of its words. -/
def libRead {X Y : Word Unit} (d : Diagram (libAlphabet Lib).Gen X Y) :
    Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ :=
  (libAlphabet Lib).read' d

/-- **A represented matrix**: a multiple of the reading of a diagram of the library alphabet. -/
def LibRep {X Y : Word Unit} (M : Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ) :
    Prop :=
  ∃ (d : Diagram (libAlphabet Lib).Gen X Y) (c : ℂ), M = c • libRead Lib d

namespace LibRep

variable {Lib}

/-- Every reading of a library diagram is represented. -/
theorem read {X Y : Word Unit} (d : Diagram (libAlphabet Lib).Gen X Y) :
    LibRep Lib (libRead Lib d) := ⟨d, 1, (one_smul ℂ _).symm⟩

/-- A placed matrix is represented. -/
theorem gen {X Y : Word Unit}
    {M : Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ}
    (h : Nonempty (PlacedRectangular Lib (RingHom.id ℂ) (rectOf n M))) : LibRep Lib M :=
  read (Lib := Lib) (.gen ⟨M, h⟩)

/-- Represented maps are closed under scalar multiples. -/
theorem smul {X Y : Word Unit}
    {M : Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ}
    (h : LibRep Lib M) (a : ℂ) : LibRep Lib (a • M) := by
  obtain ⟨d, c, rfl⟩ := h
  exact ⟨d, a * c, by rw [smul_smul]⟩

/-- Represented maps are closed under composition. -/
theorem comp {X Y Z : Word Unit}
    {M : Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ}
    {N : Matrix (Index (fun _ : Unit => n) Z) (Index (fun _ : Unit => n) Y) ℂ}
    (hM : LibRep Lib M) (hN : LibRep Lib N) : LibRep Lib (N * M) := by
  obtain ⟨d, c, rfl⟩ := hM
  obtain ⟨e, c', rfl⟩ := hN
  refine ⟨.comp d e, c' * c, ?_⟩
  change _ = (c' * c) • (libRead Lib e * libRead Lib d)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Represented maps are closed under Kronecker products. -/
theorem kron {X Y Z W : Word Unit}
    {M : Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ}
    {N : Matrix (Index (fun _ : Unit => n) W) (Index (fun _ : Unit => n) Z) ℂ}
    (hM : LibRep Lib M) (hN : LibRep Lib N) :
    LibRep Lib (X := .tensor X Z) (Y := .tensor Y W) (M ⊗ₖ N) := by
  obtain ⟨d, c, rfl⟩ := hM
  obtain ⟨e, c', rfl⟩ := hN
  refine ⟨.tensor d e, c * c', ?_⟩
  change _ = (c * c') • (libRead Lib d ⊗ₖ libRead Lib e)
  rw [smul_kronecker, kronecker_smul, smul_smul]

/-- Represented maps are closed under adjoints. -/
theorem adj {X Y : Word Unit}
    {M : Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ}
    (hM : LibRep Lib M) : LibRep Lib Mᴴ := by
  obtain ⟨d, c, rfl⟩ := hM
  refine ⟨.adjoint d, star c, ?_⟩
  change _ = star c • (libRead Lib d)ᴴ
  rw [conjTranspose_smul]

/-- Identities are represented. -/
theorem one (X : Word Unit) : LibRep Lib (X := X) (Y := X) 1 := read (.id X)

/-- Associators are represented. -/
theorem assoc (X Y Z : Word Unit) :
    LibRep Lib (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
      (ofEquiv (Equiv.prodAssoc (Index (fun _ : Unit => n) X) (Index (fun _ : Unit => n) Y)
        (Index (fun _ : Unit => n) Z))) :=
  read (.assoc X Y Z)

/-- Left unitors are represented. -/
theorem unitL (X : Word Unit) :
    LibRep Lib (X := .tensor .empty X) (Y := X)
      (ofEquiv (Equiv.uniqueProd (Index (fun _ : Unit => n) X) Unit)) :=
  read (.unitL X)

/-- Right unitors are represented. -/
theorem unitR (X : Word Unit) :
    LibRep Lib (X := .tensor X .empty) (Y := X)
      (ofEquiv (Equiv.prodUnique (Index (fun _ : Unit => n) X) Unit)) :=
  read (.unitR X)

end LibRep

/-! ## Reading between words with the same flat ports -/

/-- A matrix read between two other words with the same numbers of flat ports. -/
def retype {X Y X' Y' : Word Unit} (hX : wlen X' = wlen X) (hY : wlen Y' = wlen Y)
    (M : Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ) :
    Matrix (Index (fun _ : Unit => n) Y') (Index (fun _ : Unit => n) X') ℂ :=
  (rectOf n M).submatrix (fun y => flat n Y' y ∘ Fin.cast hY.symm) (fun x => flat n X' x ∘ Fin.cast hX.symm)

/-- Retyping commutes with the rectangular form. -/
theorem rectOf_retype {X Y X' Y' : Word Unit} (hX : wlen X' = wlen X) (hY : wlen Y' = wlen Y)
    (M : Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ) :
    rectOf n (retype hX hY M) =
      (rectOf n M).submatrix (fun y : Fin (wlen Y') → Fin n => y ∘ Fin.cast hY.symm)
        (fun x : Fin (wlen X') → Fin n => x ∘ Fin.cast hX.symm) := by
  ext y x
  simp only [rectOf, retype, submatrix_apply, Equiv.apply_symm_apply]

/-- Retyping is homogeneous. -/
theorem retype_smul {X Y X' Y' : Word Unit} (hX : wlen X' = wlen X) (hY : wlen Y' = wlen Y)
    (c : ℂ) (M : Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ) :
    retype hX hY (c • M) = c • retype hX hY M := by
  ext y x
  rfl

/-- The library holds the wire, the unit and conjugation (the hypotheses of
`exists_placed_libRead`). -/
structure LibOK : Prop where
  pos : 0 < n
  conj : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m
  unit : (fun _ : Fin 1 → Fin n => (1 : ℂ)) ∈ Lib.values 1
  wire : (fun y : Fin 2 → Fin n => if y 1 = y 0 then (1 : ℂ) else 0) ∈ Lib.values 2

variable {Lib}

/-- **A represented matrix stays represented between words with the same flat ports.** -/
theorem LibRep.retype (ok : LibOK Lib) {X Y X' Y' : Word Unit} (hX : wlen X' = wlen X)
    (hY : wlen Y' = wlen Y)
    {M : Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ}
    (h : LibRep Lib M) : LibRep Lib (Palette.retype hX hY M) := by
  obtain ⟨d, c, rfl⟩ := h
  obtain ⟨P⟩ := exists_placed_libRead ok.pos ok.conj ok.unit ok.wire d
  have P' : PlacedRectangular Lib (RingHom.id ℂ) (rectOf n (libRead Lib d)) := P
  rw [retype_smul]
  refine LibRep.smul (LibRep.gen ⟨(P'.castArity hX.symm hY.symm).congr ?_⟩) c
  rw [rectOf_retype]

/-- A represented matrix whose flat reading is that of another represented matrix. -/
theorem LibRep.of_rectOf (ok : LibOK Lib) {X Y X' Y' : Word Unit} (hX : wlen X' = wlen X)
    (hY : wlen Y' = wlen Y)
    {M : Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ}
    {M' : Matrix (Index (fun _ : Unit => n) Y') (Index (fun _ : Unit => n) X') ℂ}
    (h : LibRep Lib M) (e : M' = Palette.retype hX hY M) : LibRep Lib M' :=
  e ▸ h.retype ok hX hY

/-- **A coordinate equivalence that keeps the flat ports is represented** (a composite of the
coherence maps). -/
theorem LibRep.ofEquiv_flat (ok : LibOK Lib) {X Y : Word Unit}
    (e : Index (fun _ : Unit => n) X ≃ Index (fun _ : Unit => n) Y) (h : wlen X = wlen Y)
    (he : ∀ x, flat n Y (e x) = flat n X x ∘ Fin.cast h.symm) :
    LibRep Lib (ofEquiv e) := by
  refine LibRep.of_rectOf ok (X := X) (Y := X) rfl h.symm (LibRep.one X) ?_
  ext y x
  simp only [ofEquiv_apply, Palette.retype, rectOf, submatrix_apply, Matrix.one_apply]
  have key : (y = e x) ↔ ((flat n X).symm (flat n Y y ∘ Fin.cast h.symm.symm) =
      (flat n X).symm (flat n X x ∘ Fin.cast (rfl : wlen X = wlen X).symm)) := by
    rw [(flat n X).symm.injective.eq_iff, ← (flat n Y).injective.eq_iff, he]
    constructor
    · intro hy
      funext i
      simp [hy, Function.comp]
    · intro hy
      funext i
      have := congrFun hy (Fin.cast h.symm i)
      simpa [Function.comp] using this
  by_cases hy : y = e x
  · have hk := key.mp hy
    rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true hk)]
  · have hy' : ¬ ((flat n X).symm (flat n Y y ∘ Fin.cast h.symm.symm) =
        (flat n X).symm (flat n X x ∘ Fin.cast (rfl : wlen X = wlen X).symm)) := fun h' => hy (key.mpr h')
    rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false hy')]

end SymPlGH.Evaluation.Ordinary.Palette
