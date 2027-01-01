module

public import SymPlGH.Paper.Section15StepsLiftsOnePlaceCross
public import SymPlGH.Paper.Section15StepsSymmetryCInstanceFibre
public import SymPlGH.Paper.Section15StepsBundlesProductObject

@[expose] public section

/-!
# The maps of `𝔉₀` are closed under composition and juxtaposition (Lemma 15.43)

The maps of `𝔉₀` between objects of grade zero are the compressions `ι'^* g ι` of maps `g` of `𝔉₁` between their
strings that carry the one range into the other. Composites of such maps and their juxtapositions (read through
juxtapositions `j`, `j'` of the objects) are again maps of `𝔉₀`: the composite and the juxtaposition of the maps of
`𝔉₁` carry the ranges.

* `F0Map.comp'`: **the composite of two maps of `𝔉₀` is a map of `𝔉₀`**;
* `F0Map.juxt'`: **the juxtaposition `j'^* (f ⊗ g) j` of two maps of `𝔉₀` is a map of `𝔉₀`**.

Paper: Lemma 15.43; Lemma 15.44.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section F0

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **The composite of two maps of `𝔉₀` is a map of `𝔉₀`** (Lemma 15.43). -/
theorem F0Map.comp' {X Y Z : GradeZeroRange M d sort pc FP} {f : Matrix Y.Xo X.Xo ℂ} {g : Matrix Z.Xo Y.Xo ℂ}
    (hf : F0Map X Y f) (hg : F0Map Y Z g) : F0Map X Z (g * f) := by
  obtain ⟨a, ha, hac, rfl⟩ := hf
  obtain ⟨b, hb, hbc, rfl⟩ := hg
  refine ⟨b * a, FineMap.comp ha hb, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hac, ← Matrix.mul_assoc, hbc, Matrix.mul_assoc]
  · have e : Y.incl * (Y.inclᴴ * a * X.incl) = a * X.incl := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hac, Matrix.mul_assoc, Matrix.mul_assoc X.incl, X.iso,
        Matrix.mul_one]
    rw [Matrix.mul_assoc (Z.inclᴴ * b), e, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- The range of `(ι ⊗ ι') j` for a unitary `j` is the product of the ranges. -/
theorem kron_mul_unitary_range {A A' Z Z' W : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] [Fintype W] [DecidableEq W]
    (ι : Matrix A Z ℂ) (ι' : Matrix A' Z' ℂ) (j : Matrix (Z × Z') W ℂ) (hj : j * jᴴ = 1) :
    ((ι ⊗ₖ ι') * j) * ((ι ⊗ₖ ι') * j)ᴴ = (ι * ιᴴ) ⊗ₖ (ι' * ι'ᴴ) := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc j, hj, Matrix.one_mul,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

/-- The two clauses of a map of `𝔉₀` for the juxtaposition of two maps of `𝔉₁`, with the inclusions of the
juxtapositions given as the inclusions of the factors after `j`, `j'`. -/
theorem juxt_compress_clauses {X X' Y Y' : GradeZeroRange M d sort pc FP}
    (a : Matrix (stringWire d X'.word) (stringWire d X.word) ℂ) (b : Matrix (stringWire d Y'.word) (stringWire d Y.word) ℂ)
    (hac : a * (X.incl * X.inclᴴ) = X'.incl * X'.inclᴴ * a) (hbc : b * (Y.incl * Y.inclᴴ) = Y'.incl * Y'.inclᴴ * b)
    {Z₁ Z₂ : Type} [Fintype Z₁] [DecidableEq Z₁] [Fintype Z₂] [DecidableEq Z₂]
    (incl : Matrix (stringWire d (X.word ++ Y.word)) Z₁ ℂ) (incl' : Matrix (stringWire d (X'.word ++ Y'.word)) Z₂ ℂ)
    (j : Matrix (X.Xo × Y.Xo) Z₁ ℂ) (j' : Matrix (X'.Xo × Y'.Xo) Z₂ ℂ) (hjj' : j * jᴴ = 1) (hkk' : j' * j'ᴴ = 1)
    (hI : incl = ((X.incl ⊗ₖ Y.incl) * j).submatrix (stringAppendEquiv d X.word Y.word) id)
    (hI' : incl' = ((X'.incl ⊗ₖ Y'.incl) * j').submatrix (stringAppendEquiv d X'.word Y'.word) id) :
    (a ⊗ₖ b).submatrix (stringAppendEquiv d X'.word Y'.word) (stringAppendEquiv d X.word Y.word) * (incl * inclᴴ) =
        (incl' * incl'ᴴ) * (a ⊗ₖ b).submatrix (stringAppendEquiv d X'.word Y'.word) (stringAppendEquiv d X.word Y.word) ∧
      j'ᴴ * ((X'.inclᴴ * a * X.incl) ⊗ₖ (Y'.inclᴴ * b * Y.incl)) * j =
        incl'ᴴ * (a ⊗ₖ b).submatrix (stringAppendEquiv d X'.word Y'.word) (stringAppendEquiv d X.word Y.word) * incl := by
  have hp : ∀ {A Z : Type} [Fintype A] [DecidableEq A] [Fintype Z] {W' : List FineLetter}
      (ee : stringWire d W' ≃ A) (Bm : Matrix A Z ℂ),
      (Bm.submatrix ee id) * (Bm.submatrix ee id)ᴴ = (Bm * Bmᴴ).submatrix ee ee := by
    intro A Z _ _ _ W' ee Bm
    ext a b
    simp [Matrix.mul_apply]
  subst hI hI'
  refine ⟨?_, ?_⟩
  · rw [hp, hp, kron_mul_unitary_range _ _ _ hjj', kron_mul_unitary_range _ _ _ hkk', Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hac, hbc]
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (_ ⊗ₖ _) (_ ⊗ₖ _), ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc (_ ⊗ₖ _) (_ ⊗ₖ _),
      ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_assoc]

/-- **The juxtaposition of two maps of `𝔉₀` is a map of `𝔉₀`** (Lemma 15.43): for juxtapositions `X ⊗ Y` (by `j`) and
`X' ⊗ Y'` (by `j'`), `j'^* (f ⊗ g) j` is the compression of the juxtaposition of the two maps of `𝔉₁`. -/
theorem F0Map.juxt' {X X' Y Y' XY XY' : GradeZeroRange M d sort pc FP} {f : Matrix X'.Xo X.Xo ℂ}
    {g : Matrix Y'.Xo Y.Xo ℂ} {j : Matrix (X.Xo × Y.Xo) XY.Xo ℂ} {j' : Matrix (X'.Xo × Y'.Xo) XY'.Xo ℂ}
    (hf : F0Map X X' f) (hg : F0Map Y Y' g) (hj : IsJuxt X Y XY j) (hj' : IsJuxt X' Y' XY' j') :
    F0Map XY XY' (j'ᴴ * (f ⊗ₖ g) * j) := by
  obtain ⟨a, ha, hac, rfl⟩ := hf
  obtain ⟨b, hb, hbc, rfl⟩ := hg
  obtain ⟨hjj, hjj', hw, hinc⟩ := hj
  obtain ⟨hkk, hkk', hw', hinc'⟩ := hj'
  obtain ⟨w, Xo, incl, iso, part, adm⟩ := XY
  obtain ⟨w', Xo', incl', iso', part', adm'⟩ := XY'
  simp only at hw hw' hinc hinc' hjj hjj' hkk hkk' ⊢
  subst hw hw'
  simp only [Equiv.cast_refl, Equiv.refl_trans] at hinc hinc'
  have hI : incl = ((X.incl ⊗ₖ Y.incl) * j).submatrix (stringAppendEquiv d X.word Y.word) id := by
    rw [hinc]; ext a b; simp
  have hI' : incl' = ((X'.incl ⊗ₖ Y'.incl) * j').submatrix (stringAppendEquiv d X'.word Y'.word) id := by
    rw [hinc']; ext a b; simp
  obtain ⟨h1, h2⟩ := juxt_compress_clauses a b hac hbc incl incl' j j' hjj' hkk' hI hI'
  exact ⟨_, FineMap.juxt ha hb, h1, h2⟩

/-- The reassociation `X ⊗ (Y ⊗ Z) → (X ⊗ Y) ⊗ Z` of three label spaces, as a permutation matrix. -/
def assocPerm (A B E : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] :
    Matrix (A × (B × E)) ((A × B) × E) ℂ :=
  (1 : Matrix (A × (B × E)) (A × (B × E)) ℂ).submatrix id (Equiv.prodAssoc A B E)

theorem assocPerm_unitary (A B E : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
    [DecidableEq E] : (assocPerm A B E)ᴴ * assocPerm A B E = 1 ∧ assocPerm A B E * (assocPerm A B E)ᴴ = 1 := by
  have hA : (assocPerm A B E)ᴴ = (1 : Matrix (A × (B × E)) (A × (B × E)) ℂ).submatrix (Equiv.prodAssoc A B E) id := by
    rw [assocPerm, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  rw [hA, assocPerm]
  constructor
  · show (1 : Matrix _ _ ℂ).submatrix (Equiv.prodAssoc A B E) (Equiv.refl _) *
      (1 : Matrix _ _ ℂ).submatrix (Equiv.refl _) (Equiv.prodAssoc A B E) = 1
    rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_id_id]

/-- **The juxtaposition `(X ⊗ Y) ⊗ Z` is a juxtaposition of `X` and `Y ⊗ Z`**, by the reassociation. -/
theorem isJuxt_assoc {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
    (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (X Y Z : GradeZeroRange M d sort pc FP) :
    IsJuxt X (Y.juxt xfer conj keep Z) ((X.juxt xfer conj keep Y).juxt xfer conj keep Z) (assocPerm X.Xo Y.Xo Z.Xo) := by
  obtain ⟨h1, h2⟩ := assocPerm_unitary X.Xo Y.Xo Z.Xo
  refine ⟨h1, h2, List.append_assoc X.word Y.word Z.word, ?_⟩
  ext ⟨x, y⟩ ⟨⟨p, q⟩, r⟩
  have e := stringAppendEquiv_assoc d X.word Y.word Z.word x y
  simp only [Matrix.mul_apply, assocPerm, Matrix.submatrix_apply, id, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Fintype.sum_prod_type]
  simp only [Equiv.prodAssoc_apply, Prod.mk.injEq, ite_and, Equiv.symm_trans_apply]
  change _ = ((((X.incl ⊗ₖ Y.incl).submatrix (stringAppendEquiv d X.word Y.word) id) ⊗ₖ Z.incl).submatrix
    (stringAppendEquiv d (X.word ++ Y.word) Z.word) id) (strCast d (List.append_assoc X.word Y.word Z.word).symm
      ((stringAppendEquiv d X.word (Y.word ++ Z.word)).symm (x, y))) ((p, q), r)
  rw [Matrix.submatrix_apply, e]
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id, Equiv.apply_symm_apply]
  rw [Fintype.sum_eq_single p (fun x hx => by simp [hx]), Fintype.sum_eq_single q (fun x hx => by simp [hx]),
    Fintype.sum_eq_single r (fun x hx => by simp [hx])]
  simp only [ite_true]
  ring


section Perm

variable {A B E Z : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype Z] [DecidableEq Z]

theorem mul_one_submatrix_id {Y V : Type} [Fintype Y] [DecidableEq Y] (Mx : Matrix Z Y ℂ) (e : V → Y) :
    Mx * (1 : Matrix Y Y ℂ).submatrix id e = Mx.submatrix id e := by
  ext a v
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem one_submatrix_id_mul {Y V : Type} [Fintype Y] [DecidableEq Y] (Mx : Matrix Y Z ℂ) (e : V → Y) :
    (1 : Matrix Y Y ℂ).submatrix e id * Mx = Mx.submatrix e id := by
  ext v a
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem one_submatrix_equiv_swap {Y V : Type} [DecidableEq Y] [DecidableEq V] (e : V ≃ Y) :
    (1 : Matrix Y Y ℂ).submatrix id e = (1 : Matrix V V ℂ).submatrix e.symm id := by
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.one_apply, id]
  by_cases h : a = e b
  · subst h; simp
  · have h2 : ¬ e.symm a = b := fun h' => h (by rw [← h', Equiv.apply_symm_apply])
    simp [h, h2]

theorem mul_assocPerm (Mx : Matrix Z (A × (B × E)) ℂ) :
    Mx * assocPerm A B E = Mx.submatrix id (Equiv.prodAssoc A B E) :=
  mul_one_submatrix_id Mx _

theorem assocPerm_conj_mul (Mx : Matrix (A × (B × E)) Z ℂ) :
    (assocPerm A B E)ᴴ * Mx = Mx.submatrix (Equiv.prodAssoc A B E) id := by
  rw [assocPerm, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  exact one_submatrix_id_mul Mx _

theorem assocPerm_mul (Mx : Matrix ((A × B) × E) Z ℂ) :
    assocPerm A B E * Mx = Mx.submatrix (Equiv.prodAssoc A B E).symm id := by
  rw [assocPerm, one_submatrix_equiv_swap]
  exact one_submatrix_id_mul Mx _

theorem mul_assocPerm_conj (Mx : Matrix Z ((A × B) × E) ℂ) :
    Mx * (assocPerm A B E)ᴴ = Mx.submatrix id (Equiv.prodAssoc A B E).symm := by
  rw [assocPerm, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
    ← Equiv.symm_symm (Equiv.prodAssoc A B E), ← one_submatrix_equiv_swap, Equiv.symm_symm]
  exact mul_one_submatrix_id Mx _

theorem mul_submatrix_id_right' {W Y : Type} [Fintype W] [Fintype Y] (Nx : Matrix W Z ℂ) (Mx : Matrix Z Y ℂ)
    {V : Type} (e : V → Y) : Nx * Mx.submatrix id e = (Nx * Mx).submatrix id e := by
  ext a b
  simp [Matrix.mul_apply]

end Perm

end F0

end SymPlGH.Paper.Section15Steps
