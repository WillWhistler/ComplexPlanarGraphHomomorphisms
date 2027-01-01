module

public import SymPlGH.Even.Support.BankLawReader

/-!
# The product of two currents fixes the matched readers

Theorem 42.2 (for the first, the coisometry `R` of Section 14 has initial projection imposing
agreement of the right `Q` action on `X` and the left one on `M`. In the bases there this says
`g = π_2(h)`), Section 14 and Lemma 13.23.

The code passes a current `X` at the matched diagonal of its left atom reader: the reader at a point `y` followed by
the block of the passage at `(z, y)` is the reader itself if `z` is the atom carried to `y` and zero otherwise
(`ShoreCode.reader_pass`, from `bankCarrier_pass_matched`). The matched readers of two currents therefore form one
diagonal unit at a matched pair of atoms, which the initial projection of the product fixes
(`ShoreCode.product_match`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Even.Record Matrix NativeObject
  MarkedRectangularOperator
open SymPlGH.Record.Direct (bankAtomPerm bankAtomPerm_spec bankAtomEquiv bankCarrier_pass_matched)
open scoped Matrix Kronecker BigOperators

section Fix

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The diagonal unit of a pair of coordinates. -/
def coordUnit (a : A) : Matrix A A ℂ := Matrix.of fun u v => if u = a ∧ v = a then 1 else 0

/-- **The initial projection of the product of atoms fixes a matched pair** `(σ b, b)`. -/
theorem permutedAtomProduct_initial_fix (σ : Equiv.Perm A) (b₀ : A) :
    (permutedAtomProduct σ)ᴴ * permutedAtomProduct σ * (coordUnit (σ b₀) ⊗ₖ coordUnit b₀) =
      coordUnit (σ b₀) ⊗ₖ coordUnit b₀ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ b₀, b₀)]
  · have init : ((permutedAtomProduct σ)ᴴ * permutedAtomProduct σ) (a, b) (σ b₀, b₀) =
        if a = σ b ∧ b = b₀ then 1 else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single b₀]
      · by_cases h : a = σ b ∧ b = b₀
        · obtain ⟨rfl, rfl⟩ := h
          simp [permutedAtomProduct]
        · have hb : ¬ (a = σ b ∧ b₀ = b) := fun e => h ⟨e.1, e.2.symm⟩
          simp [permutedAtomProduct, hb, h]
      · intro o _ ho
        simp [permutedAtomProduct, ho]
      · simp
    rw [init]
    simp only [coordUnit, Matrix.kroneckerMap_apply, Matrix.of_apply]
    by_cases h : a = σ b ∧ b = b₀
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · have h' : ¬ ((a = σ b₀ ∧ a' = σ b₀) ∧ b = b₀ ∧ b' = b₀) := by
        rintro ⟨⟨ha, -⟩, hb, -⟩
        exact h ⟨by rw [ha, hb], hb⟩
      simp only [h, ite_false, zero_mul]
      by_cases h2 : a = σ b₀ ∧ a' = σ b₀
      · by_cases h3 : b = b₀ ∧ b' = b₀
        · exact absurd ⟨h2, h3⟩ h'
        · simp [h3]
      · simp [h2]
  · intro q _ hq
    obtain ⟨a'', b''⟩ := q
    have hz : (coordUnit (σ b₀) ⊗ₖ coordUnit b₀) (a'', b'') (a', b') = 0 := by
      simp only [coordUnit, Matrix.kroneckerMap_apply, Matrix.of_apply]
      by_cases h1 : a'' = σ b₀ ∧ a' = σ b₀
      · by_cases h2 : b'' = b₀ ∧ b' = b₀
        · exact absurd (Prod.ext h1.1 h2.1) hq
        · simp [h2]
      · simp [h1]
    rw [hz, mul_zero]
  · simp

end Fix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C₀ : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  {B : NativeBankShoreData C₀}

local notation "Atom" => Fin C₀.split.blockCount

/-- The shore reader is the coordinate unit at the permuted atom. -/
theorem shoreReader_eq_coordUnit (x : B.Label) (y : Atom) :
    shoreReader D B x y = coordUnit ((bankAtomPerm B x).symm y) := by
  ext u v
  simp only [embeddedOperator_diagonalReaderOf, bankAtomEquiv, Equiv.trans_apply, Equiv.refl_symm,
    Equiv.refl_apply, coordUnit, Matrix.of_apply]
  by_cases h : (u = (bankAtomPerm B x).symm y ∧ v = (bankAtomPerm B x).symm y) <;> simp only [h, ite_false]

namespace ShoreCode

variable (O : ShoreCode D B)

/-- **The code passes a current at the matched diagonal of its left atom reader** (Lemma 13.23): the reader at `y`
followed by the block at `(z, y)` is the reader if `z = σ⁻¹ y` and zero otherwise. -/
theorem reader_pass (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (x : B.Label) (y z : Atom) :
    shoreReader D B x y * passageBlock (O.pass x) z y =
      if z = (bankAtomPerm B x).symm y then shoreReader D B x y else 0 := by
  have : Nonempty Atom := ⟨B.root⟩
  set e := (bankAtomPerm B x).symm y with he
  have matched : O.pass x *ᵥ (Pi.single (y, e) 1 : Atom × Atom → ℂ) = Pi.single (e, e) 1 :=
    bankCarrier_pass_matched D O.family B.control.mirror B.control.edge B.control.left
      B.control.right B.control.conjugate B.control.compatible finite B O.probes x () (Equiv.refl Atom) B.root
      O.vacuum y
  have herm := (O.pass_magic finite x).hermitian z y
  have col (v : Atom) : passageBlock (O.pass x) z y v e = if v = e ∧ z = e then 1 else 0 := by
    have h := congrFun matched (v, z)
    rw [Matrix.mulVec_single_one] at h
    change O.pass x (v, z) (y, e) = _
    change O.pass x (v, z) (y, e) = _ at h
    rw [h]
    by_cases h1 : v = e
    · by_cases h2 : z = e
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  have hrow (v : Atom) : passageBlock (O.pass x) z y e v = if v = e ∧ z = e then 1 else 0 := by
    rw [← herm.apply e v, col]
    split_ifs <;> simp
  rw [shoreReader_eq_coordUnit]
  ext u v
  have lhs : (coordUnit e * passageBlock (O.pass x) z y) u v = if u = e then passageBlock (O.pass x) z y e v else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single e]
    · simp [coordUnit]
    · intro w _ hw
      simp [coordUnit, hw]
    · simp
  rw [lhs, hrow]
  by_cases hz : z = e <;> by_cases hu : u = e <;> by_cases hv : v = e <;> simp [hz, hu, hv, coordUnit, ← he]

/-- **The product fixes the matched readers of its factors** (Theorem 42.2, law (iii)). -/
theorem product_match (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (x m : B.Label) (y : Atom) :
    (shoreRp D B x m)ᴴ * shoreRp D B x m *
        (∑ z, (shoreReader D B x y * passageBlock (O.pass x) z y) ⊗ₖ shoreReader D B m z) =
      ∑ z, (shoreReader D B x y * passageBlock (O.pass x) z y) ⊗ₖ shoreReader D B m z := by
  simp only [O.reader_pass finite x y, ite_kron_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [shoreRp_initial, shoreReader_eq_coordUnit, shoreReader_eq_coordUnit]
  set b₀ := (bankAtomPerm B m).symm ((bankAtomPerm B x).symm y)
  have h : (bankAtomPerm B x).symm y = bankAtomPerm B m b₀ := by
    rw [Equiv.apply_symm_apply]
  rw [h]
  exact permutedAtomProduct_initial_fix (bankAtomPerm B m) b₀

variable {oppositeSide : Bool} {oppositeColour : I ↪ Fin l ⊕ Fin r}
  (probe : CheckerboardEncoderControl D.residuePalette oppositeSide oppositeColour
    D.presentation.field.complexEmbedding)
  (src : PlacedCheckerboardSource D.residuePalette side oppositeSide colour oppositeColour
    D.presentation.field.complexEmbedding)

/-- **The three laws of the transports and products of a bank shore hold** (Theorem 42.2). -/
theorem moveLaws (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite) :
    ShoreMoveLaws D B probe src O :=
  ⟨O.code_natural, O.reader_transport, O.product_match finite⟩

end ShoreCode

variable {oppositeSide : Bool} {oppositeColour : I ↪ Fin l ⊕ Fin r}

end SymPlGH.Even.Support
