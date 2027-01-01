module

public import SymPlGH.Problem.Spectator.SpectatorWalshClassCharts
public import SymPlGH.Problem.Masked.MaskedHadamardClassRefinement
public import SymPlGH.Evaluation.Odd.Entrance
public import SymPlGH.Evaluation.Odd.Structure.BankVectors

/-!
# The double-Hadamard factorization at a support pair (Theorem 15.9, Corollary 15.10)

The proof of Theorem 15.9: the annulus eigenvalue
`K_p t_4 = q^5 b^3 t_4`, the partial isometries `L_ab`, the support families and
the projection `Π`, the classes and the two Hadamard factors; and
Corollary 15.10 with Lemma 15.8 at the support pair.

The matrix part of Theorem 15.9 is proved (`balancedClassSupport_of_stationarity`,
`nonempty_maskedRadialRowChart`, `nonempty_maskedHadamardClassNumbering`,
`nonempty_maskedDoubleHadamardForm`), as are the actual gadgets of 3.2 (the alternating
four-star, the annulus and the radial path) at a palette whose two shore moduli agree and
whose interaction has that common period. The local palette of a cyclic datum has two
different moduli; both divide the entry period `N`. Here the gadgets are read at the palette
`R.raised N` with both moduli `N` and the same grades: its legal gadgets are legal for `R`
(`rays_raised_subset`), so finite raw type passes to it, and a conjugate edge is a bundle of
`N - 1` edges, legal at both shores (Section 6, with `h = N`).

* `ResiduePalette.raised`, `rays_raised_subset`.
* `nonempty_doubleHadamard_of_placedMask`: an actual neutral right mask `1_S` and finite rays
  at two and four left ports give the class numbering and the double Hadamard form (Theorem 15.9).
* `MaskedDoubleHadamardForm.sForm`: `SForm` of BankVectors from it, with
  `sForm_live` (unimodular `K`).
* `OddSupportPair.exists_doubleHadamardForms`: at a support pair with finite rays, the S-form
  for `H` on `S = supp w` and the T-form (the S-form of `Hᵀ`) on `T = supp Hw` (Corollary 15.10).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical Matrix BigOperators ComplexConjugate

section Raised

variable {l r : ℕ} {P : Presentation l r}

/-- The palette with both shore moduli raised to a common multiple `N`, keeping the grades. -/
def ResiduePalette.raised (R : ResiduePalette P) (N : ℕ) (positive : 0 < N)
    (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N) : ResiduePalette P where
  leftOrder := N
  rightOrder := N
  leftPositive := positive
  rightPositive := positive
  left_grade := R.left_grade
  right_grade := R.right_grade
  leftGrade_lt mark := (R.leftGrade_lt mark).trans_le (Nat.le_of_dvd positive leftDivides)
  rightGrade_lt mark := (R.rightGrade_lt mark).trans_le (Nat.le_of_dvd positive rightDivides)

private theorem raised_law {A : Type*} (grade : A → ℕ) (marks : List A) {order N : ℕ}
    (divides : order ∣ N) (small : ∀ a, grade a < order) (degree : ℕ)
    (law : (marks.map grade).sum % N = degree % N) :
    (marks.map grade).sum % order = degree % order := by
  have h := gradeLaw_of_dvd grade marks divides degree law
  have same : (fun a => grade a % order) = grade := funext fun a => Nat.mod_eq_of_lt (small a)
  rwa [same] at h

/-- Every gadget legal at the raised palette is legal at the original one. -/
theorem ResidueBoundaryGadget.rays_raised_subset (R : ResiduePalette P) (N : ℕ) (positive : 0 < N)
    (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N) {n : ℕ} (word : Fin n → Bool) :
    ResidueBoundaryGadget.rays (R.raised N positive leftDivides rightDivides) word ⊆
      ResidueBoundaryGadget.rays R word := by
  rintro ray ⟨G,live,rfl⟩
  refine ⟨⟨G.input,G.ports,G.typed,G.ordered,⟨fun v off => ?_,fun v off => ?_⟩⟩,live,rfl⟩
  · exact raised_law R.left_grade _ leftDivides R.leftGrade_lt _ (G.legal.1 v off)
  · exact raised_law R.right_grade _ rightDivides R.rightGrade_lt _ (G.legal.2 v off)

/-- Finiteness of the rays of a word passes to the raised palette. -/
theorem ResidueBoundaryGadget.finite_rays_raised (R : ResiduePalette P) (N : ℕ) (positive : 0 < N)
    (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N) {n : ℕ} {word : Fin n → Bool}
    (finite : (ResidueBoundaryGadget.rays R word).Finite) :
    (ResidueBoundaryGadget.rays (R.raised N positive leftDivides rightDivides) word).Finite :=
  finite.subset (rays_raised_subset R N positive leftDivides rightDivides word)

end Raised

section Placed

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

set_option backward.isDefEq.respectTransparency false in
/-- **(Theorem 15.9)** (Theorem 15.9) at a palette whose two moduli divide a period `N` of the
interaction. An actual neutral right mask `1_S` and finite raw type at two and four left
ports give the class numbering of `H` and its double Hadamard form. -/
theorem nonempty_doubleHadamard_of_placedMask (embed : P.field.K →+* ℂ)
    (N : ℕ) (positive : 0 < N) (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)
    (torsion : ∀ x y, embed (P.block x y) ^ N = 1)
    (hadamard : (Matrix.of fun a b => embed (P.block a b)).IsHadamard)
    (table : Fin q → P.field.K) (placed : PlacedUnaryField R true 0 (table ∘ rightUnaryIndex))
    (S : Finset (Fin q)) (live : S.Nonempty)
    (maskRead : ∀ j, embed (table j) = if j ∈ S then 1 else 0)
    (finiteTwo : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite)
    (finiteFour : (ResidueBoundaryGadget.rays R (fun _ : Fin 4 => false)).Finite) :
    ∃ C : MaskedHadamardClassNumbering (Matrix.of fun a b => embed (P.block a b)) S,
      Nonempty (MaskedDoubleHadamardForm C) := by
  let A := PlacedUnaryPalette.singletonNeutralRight table placed
  let label := PlacedUnaryPalette.singletonNeutralRightLabel table placed
  let B := A.residuePalette.raised N positive leftDivides rightDivides
  let H := Matrix.of fun a b => embed (P.block a b)
  have two : (ResidueBoundaryGadget.rays B (fun _ : Fin 2 => false)).Finite :=
    ResidueBoundaryGadget.finite_rays_raised _ _ _ _ _ (A.finite_rays_of_original finiteTwo)
  have four : (ResidueBoundaryGadget.rays B (fun _ : Fin 4 => false)).Finite :=
    ResidueBoundaryGadget.finite_rays_raised _ _ _ _ _ (A.finite_rays_of_original finiteFour)
  have stationarity := MaskedAnnulusLayer.annulus_stationarity (R := B)
    embed torsion hadamard label rfl rfl S live maskRead two four
  have radial := MaskedAnnulusLayer.finite_radialPowerRays (T := B)
    embed torsion label rfl rfl S maskRead two
  have support := balancedClassSupport_of_stationarity H hadamard S live
    (by rw [Fintype.card_fin]; exact stationarity)
  obtain ⟨row⟩ := nonempty_maskedRadialRowChart H hadamard S live radial
  obtain ⟨numbering⟩ := nonempty_maskedHadamardClassNumbering hadamard live row support
  exact ⟨numbering,nonempty_maskedDoubleHadamardForm numbering hadamard⟩

end Placed

namespace MaskedDoubleHadamardForm

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  {C : MaskedHadamardClassNumbering H S}

/-- Rows in S-form coordinates: a fine class `λ ∈ S` and a position in it. -/
def rowIndex (C : MaskedHadamardClassNumbering H S) :
    I ≃ S × Fin (Fintype.card I / S.card) :=
  C.row.trans (Equiv.prodComm _ _)

/-- The S-form factor `K_λ(r,J)`, with the row gauge `H((λ,r),j₀)` absorbed. -/
def gaugedRowFactor (F : MaskedDoubleHadamardForm C) (l : S) :
    Matrix (Fin (Fintype.card I / S.card)) (Fin (Fintype.card I / S.card)) ℂ :=
  Matrix.of fun r J => H ((rowIndex C).symm (l,r)) C.anchor.val * F.rowFactor l r J

private theorem gauge_unit (hadamard : H.IsHadamard) (a : I) :
    H a C.anchor.val * conj (H a C.anchor.val) = 1 :=
  Unitary.mul_star_self_of_mem (hadamard.apply_mem a C.anchor.val)

private theorem gaugedRowFactor_eq (F : MaskedDoubleHadamardForm C) (l : S) :
    F.gaugedRowFactor l =
      diagonal (fun r => H ((rowIndex C).symm (l,r)) C.anchor.val) * F.rowFactor l := by
  ext r J
  simp [gaugedRowFactor,diagonal_mul]

/-- Each gauged row factor of a masked double-Hadamard form is a Hadamard matrix. -/
theorem gaugedRowFactor_isHadamard (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (l : S) : (F.gaugedRowFactor l).IsHadamard := by
  let d : Fin (Fintype.card I / S.card) → ℂ := fun r => H ((rowIndex C).symm (l,r)) C.anchor.val
  have dd : diagonal d * (diagonal d)ᴴ = 1 := by
    rw [diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext r
    exact gauge_unit (C := C) hadamard _
  have dd' : (diagonal d)ᴴ * diagonal d = 1 := by
    rw [diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext r
    simp only [Pi.star_apply]
    rw [mul_comm]
    exact gauge_unit (C := C) hadamard _
  have K := F.rowHadamard l
  refine ⟨fun r J => ?_,?_,?_⟩
  · exact mul_mem (hadamard.apply_mem _ _) (K.apply_mem r J)
  · rw [gaugedRowFactor_eq,conjTranspose_mul]
    calc
      _ = diagonal d * (F.rowFactor l * (F.rowFactor l)ᴴ) * (diagonal d)ᴴ := by
        simp only [Matrix.mul_assoc]; rfl
      _ = _ := by
        rw [K.mul_conjTranspose,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,dd]
  · rw [gaugedRowFactor_eq,conjTranspose_mul]
    calc
      _ = (F.rowFactor l)ᴴ * ((diagonal d)ᴴ * diagonal d) * F.rowFactor l := by
        simp only [Matrix.mul_assoc]; rfl
      _ = _ := by rw [dd',Matrix.mul_one,K.conjTranspose_mul]

/-- **(for Lemma 13.28)** in the form: the S-form of `H` in the coordinates
`(λ,r)` (fine row class, position) and `(J,s)` (outer column class, position). -/
def sForm (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) :
    SymPlGH.Evaluation.Odd.Structure.SForm (H.submatrix (rowIndex C).symm C.column.symm) where
  K := F.gaugedRowFactor
  A := F.columnFactor
  factor l r J s := by
    have read := F.exactValue ((rowIndex C).symm (l,r)) (C.column.symm (J,s))
    have rowRead : C.row ((rowIndex C).symm (l,r)) = (r,l) := by
      simp [rowIndex]
    rw [rowRead,Equiv.apply_symm_apply] at read
    simp only [submatrix_apply,gaugedRowFactor,of_apply]
    rw [read]
    ring
  rowK l := by
    rw [(F.gaugedRowFactor_isHadamard hadamard l).mul_conjTranspose,Fintype.card_fin]
  colK l := by
    rw [(F.gaugedRowFactor_isHadamard hadamard l).conjTranspose_mul,Fintype.card_fin]
  rowA J := by
    rw [(F.columnHadamard J).mul_conjTranspose]

/-- The entries of the S-form factors `K_λ` are unimodular, hence nonzero (the `live`
hypothesis of `SForm.mulVec_classSupported_eq_zero_iff`). -/
theorem sForm_K_unit (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) (l : S)
    (r J : Fin (Fintype.card I / S.card)) : (F.sForm hadamard).K l r J ∈ unitary ℂ :=
  (F.gaugedRowFactor_isHadamard hadamard l).apply_mem r J

/-- The entries of the factors `A_J` are unimodular. -/
theorem sForm_A_unit (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (J : Fin (Fintype.card I / S.card)) (l s : S) : (F.sForm hadamard).A J l s ∈ unitary ℂ :=
  (F.columnHadamard J).apply_mem l s

end MaskedDoubleHadamardForm

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd

open SymPlGH.TwoSorted
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The complex core `H = embed(B)` of a presentation. -/
abbrev core (P : Presentation q q) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun a b => P.field.complexEmbedding (P.block a b)

/-- The S-form and T-form charts at a support pair (Corollary 15.10): a class numbering of `H`
for the mask `S` and of `Hᵀ` for the mask `T`, each with its double Hadamard form. -/
structure DoubleHadamardCharts (P : Presentation q q) (S T : Finset (Fin q)) where
  right : MaskedHadamardClassNumbering (core P) S
  rightForm : MaskedDoubleHadamardForm right
  left : MaskedHadamardClassNumbering (core P)ᵀ T
  leftForm : MaskedDoubleHadamardForm left

/-- The right support `S = supp w` of a support pair. -/
abbrev OddSupportPair.rightSupport (pair : OddSupportPair R) : Finset (Fin q) :=
  pair.right.rightSupport

/-- The left support `T = supp Hw` of a support pair, read through the shore exchange. -/
abbrev OddSupportPair.leftSupport (pair : OddSupportPair R) : Finset (Fin q) :=
  pair.left.swapShores.rightSupport

set_option backward.isDefEq.respectTransparency false in
/-- **Corollary 15.10** with Lemma 15.8 at a support pair. If both shore moduli of
the palette divide a period `N` of the Hadamard core and the palette has finite raw type at
every ordered word, the actual masks `1_S`, `1_T` give the S-form of `H` on `S` and the
T-form (the S-form of `Hᵀ`, by the exchange of the two shores) on `T`. -/
theorem OddSupportPair.exists_doubleHadamardCharts (pair : OddSupportPair R)
    (N : ℕ) (positive : 0 < N) (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)
    (torsion : ∀ x y, P.field.complexEmbedding (P.block x y) ^ N = 1)
    (hadamard : (core P).IsHadamard)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays R word).Finite) :
    Nonempty (DoubleHadamardCharts P pair.rightSupport pair.leftSupport) := by
  let embed := P.field.complexEmbedding
  have rightResources := pair.right.flatSupportResources_of_finiteRawType (finite 1 _)
  obtain ⟨rightMask⟩ := pair.right.nonempty_rightMask rightResources
  obtain ⟨C,⟨F⟩⟩ := nonempty_doubleHadamard_of_placedMask embed N positive leftDivides rightDivides
    torsion hadamard pair.right.rightMaskTable rightMask _ pair.right.rightSupport_nonempty
    (pair.right.rightMaskTable_read embed) (finite 2 _) (finite 4 _)
  have finiteSwap {n : ℕ} (word : Fin n → Bool) :
      (ResidueBoundaryGadget.rays R.transpose word).Finite :=
    ResidueBoundaryGadget.finite_rays_transpose R (fun i => !word i) word
      (fun i => (Bool.not_not (word i)).symm) (finite n _)
  let left := pair.left.swapShores
  have leftResources := left.flatSupportResources_of_finiteRawType (finiteSwap _)
  obtain ⟨leftMask⟩ := left.nonempty_rightMask leftResources
  obtain ⟨A,⟨G⟩⟩ := nonempty_doubleHadamard_of_placedMask (R := R.transpose) embed N positive
    rightDivides leftDivides (fun x y => torsion y x) hadamard.transpose left.rightMaskTable leftMask
    _ left.rightSupport_nonempty (left.rightMaskTable_read embed) (finiteSwap _) (finiteSwap _)
  exact ⟨⟨C,F,A,G⟩⟩

end SymPlGH.Evaluation.Odd
