module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomLetterFibre
public import SymPlGH.Evaluation.Odd.Record.VerLetterEven

/-!
# The site coordinates of the fibre at an atom

Lemma 15.17 (for a word `T` of pieces `H_T` is a matrix superalgebra, here `End(S_T)` with
`S_T` the graded tensor product of the `S_Y`; the chart of the algebra of a piece), Lemma 15.16 (the faithful
symmetric `*`-functor `ω`).

For a unitary super fibre `ω` of the ranges of the neutral category at an atom and unitary coordinates `Wa a` of the
fibre of every letter by the matrix units of `End(S_a)`, the fibre of a word gets the coordinates `AtomWord.Wword`,
letter by letter, and a map of words the coordinate reading `AtomWord.Phi`: functorial, compatible with the adjoint
and the tensor product (the Kronecker product of site matrices), and injective. These are the coordinates of the
realization of the lists of letters by the words of pieces (`Pair.ListRealization.Phi`).

When the coordinates of each letter come from a chart of its letter algebra (`AtomWord.AtomChart`), the reading of the
product and the unit of the letter algebra are `siteMul` and `siteUnit` (`AtomWord.chart_mul_phi`,
`AtomWord.chart_unit_phi`), the parity of the fibre is the parity of the sites (`AtomWord.chart_parity_matrix`), so
the symmetry of two letters reads as the graded exchange of the sites (`AtomWord.Phi_sym`) and every arrow reads as an
even map (`AtomWord.Phi_parity`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SiteIdx WordSiteIdx SiteMatrix siteKron siteAdj siteAppendEquiv
  siteSwap siteMul siteUnit siteParity parityOp wordParity sgn)
open SymPlGH.Algebra.SuperStar (vecTensor kron_mulVec_vecTensor matCoords matCoords_single)
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open scoped Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace AtomWord

open AtomDatum

variable {D : AtomDatum laws} (ω : UnitarySuperFibre (Ranges D) (rangesDagger D))

/-! ### The reading of the maps of words -/

/-- **The reading of a map of words** in the fibre. -/
def psi {U V : List (Fin D.p)} (f : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩) :
    Matrix (Fin (ω.n (XR D V))) (Fin (ω.n (XR D U))) ℂ :=
  ω.map (lift f)

/-- The identification of the fibre of a joined word with the tensor product of the fibres. -/
def Kmat (U U' : List (Fin D.p)) : Matrix (Fin (ω.n (XR D (U ++ U')))) (Fin (ω.n (XR D U)) × Fin (ω.n (XR D U'))) ℂ :=
  ω.map (cT D U U') * ω.J (XR D U) (XR D U')

/-- The lift to the ranges is additive. -/
theorem lift_add {U V : List (Fin D.p)} (f g : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩) : lift (f + g) = lift f + lift g :=
  ((listRealization D).liftL (centralLetters (D := D)) U V).map_add f g

/-- The site coordinates `psi` are additive. -/
theorem psi_add {U V : List (Fin D.p)} (f g : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩) :
    psi ω (f + g) = psi ω f + psi ω g := by
  rw [psi, psi, psi, lift_add, map_add]

/-- The site coordinates `psi` are homogeneous. -/
theorem psi_smul {U V : List (Fin D.p)} (c : ℂ) (f : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩) :
    psi ω (c • f) = c • psi ω f := by
  rw [psi, psi, lift_smul, map_smul]

/-- The comparison matrix of the site coordinates of two concatenated words is unitary. -/
theorem Kmat_unitary (U U' : List (Fin D.p)) :
    (Kmat ω U U')ᴴ * Kmat ω U U' = 1 ∧ Kmat ω U U' * (Kmat ω U U')ᴴ = 1 :=
  (listRealization D).Kmat_unitary ω U U'

/-! ### The sites -/

variable (D) in
/-- The sites of the pieces, of the dimensions `b_a` and the parities `par`. -/
abbrev sites (par : Fin D.p → ℕ → ZMod 2) : SiteAlphabet := pieceSites (fun a => D.W.dim (D.ty a)) par

variable (D) in
/-- **The coordinates of the words of pieces by their sites**: one matrix unit per site. -/
abbrev siteCoords (par : Fin D.p → ℕ → ZMod 2) : WordCoordinates (SiteIdx (sites D par)) where
  W := WordSiteIdx (sites D par)
  nil := Equiv.refl _
  cons _ _ := Equiv.refl _

/-- The concatenation identification of the site coordinates is the site concatenation identification. -/
theorem appendEquiv_siteCoords (par : Fin D.p → ℕ → ZMod 2) : ∀ u u' : List (Fin D.p),
    (siteCoords D par).appendEquiv u u' = siteAppendEquiv (sites D par) u u'
  | [], _ => Equiv.ext fun _ => rfl
  | a :: u, u' => Equiv.ext fun x => by
    obtain ⟨y, z⟩ := x
    have ih : (siteCoords D par).appendEquiv u u' z = siteAppendEquiv (sites D par) u u' z :=
      congrArg (fun e : WordSiteIdx (sites D par) (u ++ u') ≃
        WordSiteIdx (sites D par) u × WordSiteIdx (sites D par) u' => e z) (appendEquiv_siteCoords par u u')
    show ((y, ((siteCoords D par).appendEquiv u u' z).1), ((siteCoords D par).appendEquiv u u' z).2) =
      ((y, (siteAppendEquiv (sites D par) u u' z).1), (siteAppendEquiv (sites D par) u u' z).2)
    rw [ih]

/-- The dimension of the range of the empty word is `1`. -/
theorem nn_nil : ω.n (XR D []) = 1 := ω.unit_dim

variable (par : Fin D.p → ℕ → ZMod 2)

/-- The coordinate of the empty word. -/
def Wnil : Matrix (WordSiteIdx (sites D par) []) (Fin (ω.n (XR D []))) ℂ := Matrix.of fun _ _ => 1

/-- The gauge of the empty word is unitary. -/
theorem Wnil_unitary : (Wnil ω par)ᴴ * Wnil ω par = 1 ∧ Wnil ω par * (Wnil ω par)ᴴ = 1 :=
  ListRealization.Wnil_unitary ω (siteCoords D par)

variable {par} (Wa : ∀ a : Fin D.p, Matrix (SiteIdx (sites D par) a) (Fin (ω.n (XR D [a]))) ℂ)

/-- **The coordinates of the fibre of a word**, letter by letter. -/
def Wword : ∀ U : List (Fin D.p), Matrix (WordSiteIdx (sites D par) U) (Fin (ω.n (XR D U))) ℂ
  | [] => Wnil ω par
  | a :: U => (Wa a ⊗ₖ Wword U) * (Kmat ω [a] U)ᴴ

/-- The gauge of a word agrees with the gauge of the list realization. -/
theorem Wword_eq : ∀ U : List (Fin D.p), Wword ω Wa U = (listRealization D).Wword ω (siteCoords D par) Wa U
  | [] => rfl
  | a :: U => by
    show (Wa a ⊗ₖ Wword ω Wa U) * (Kmat ω [a] U)ᴴ = _
    rw [Wword_eq U]
    rfl

/-- **The coordinate reading of a map of words** in the sites of the pieces. -/
def Phi {U V : List (Fin D.p)} (f : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩) : SiteMatrix ℂ (sites D par) U V :=
  Wword ω Wa V * psi ω f * (Wword ω Wa U)ᴴ

/-- The matrix of a map agrees with the matrix in the list realization. -/
theorem Phi_eq {U V : List (Fin D.p)} (f : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩) :
    Phi ω Wa f = (listRealization D).Phi ω (siteCoords D par) Wa f := by
  unfold Phi
  rw [Wword_eq, Wword_eq]
  rfl

/-- The coordinate reading as a linear map. -/
def PhiL (U V : List (Fin D.p)) : ((⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩) →ₗ[ℂ] SiteMatrix ℂ (sites D par) U V where
  toFun := Phi ω Wa
  map_add' f g := by
    simp only [Phi, psi_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c f := by
    simp only [Phi, psi_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The linear form of the matrix of maps evaluates to the matrix of the map. -/
theorem PhiL_apply {U V : List (Fin D.p)} (f : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩) : PhiL ω Wa U V f = Phi ω Wa f :=
  rfl

variable {Wa} (hWa : ∀ a, (Wa a)ᴴ * Wa a = 1 ∧ Wa a * (Wa a)ᴴ = 1)
include hWa

/-- The gauge of a word is unitary. -/
theorem Wword_unitary (U : List (Fin D.p)) :
    (Wword ω Wa U)ᴴ * Wword ω Wa U = 1 ∧ Wword ω Wa U * (Wword ω Wa U)ᴴ = 1 := by
  rw [Wword_eq]
  exact (listRealization D).Wword_unitary ω (siteCoords D par) hWa U

/-- The matrix of a composite is the product of the matrices in reverse order. -/
theorem Phi_comp {U V X : List (Fin D.p)} (f : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩)
    (g : (⟨V⟩ : AtomWord laws D) ⟶ ⟨X⟩) : Phi ω Wa (f ≫ g) = Phi ω Wa g * Phi ω Wa f := by
  rw [Phi_eq, Phi_eq, Phi_eq]
  exact (listRealization D).Phi_comp ω (siteCoords D par) hWa f g

/-- The matrix of an identity is the identity matrix. -/
theorem Phi_id (U : List (Fin D.p)) : Phi ω Wa (𝟙 (⟨U⟩ : AtomWord laws D)) = 1 := by
  rw [Phi_eq]
  exact (listRealization D).Phi_id ω (siteCoords D par) hWa U

/-- Maps with equal matrices are equal. -/
theorem Phi_injective {U V : List (Fin D.p)} {f g : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩}
    (h : Phi ω Wa f = Phi ω Wa g) : f = g := by
  rw [Phi_eq, Phi_eq] at h
  exact (listRealization D).Phi_injective ω (siteCoords D par) hWa h

omit hWa in
/-- The site adjoint of a complex site matrix is its conjugate transpose. -/
theorem siteAdj_eq {X Y : List (Fin D.p)} (M : SiteMatrix ℂ (sites D par) X Y) :
    siteAdj (starRingEnd ℂ) M = Mᴴ := by
  ext i j; simp [siteAdj, conjTranspose_apply]

omit hWa in
/-- The matrix of the dagger of a map is the site adjoint of its matrix. -/
theorem Phi_adjoint {U V : List (Fin D.p)} (f : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩) :
    Phi ω Wa (monoidalDagger.adjoint f) = siteAdj (starRingEnd ℂ) (Phi ω Wa f) := by
  rw [siteAdj_eq, Phi_eq, Phi_eq]
  exact (listRealization D).Phi_adjoint ω (siteCoords D par) f

omit hWa in
/-- **The coordinate reading of a tensor product is the Kronecker product of site matrices.** -/
theorem Phi_tensor {U V U' V' : List (Fin D.p)} (f : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩)
    (g : (⟨U'⟩ : AtomWord laws D) ⟶ ⟨V'⟩) :
    Phi ω Wa (U := U ++ U') (V := V ++ V') (f ⊗ₘ g) = siteKron (Phi ω Wa f) (Phi ω Wa g) := by
  have h := (listRealization D).Phi_tensor ω (siteCoords D par) (Wa := Wa) f g
  rw [appendEquiv_siteCoords, appendEquiv_siteCoords] at h
  rw [Phi_eq, Phi_eq, Phi_eq, siteKron]
  exact (congrArg ((listRealization D).Phi ω (siteCoords D par) Wa (U := U ++ U') (V := V ++ V'))
    (tens_eq f g).symm).trans h

/-! ### The symmetry of two letters -/

omit hWa in
/-- The gauge of a one-letter word is the gauge of the letter read through the unit coordinate. -/
theorem Wword_single (a : Fin D.p) :
    Wword ω Wa [a] = ofEquiv (Equiv.prodUnique (SiteIdx (sites D par) a) Unit).symm * Wa a := by
  rw [ofEquiv_mul]
  exact (Wword_eq ω Wa [a]).trans
    ((listRealization D).Wword_single ω (siteCoords D par) (Wa := Wa) rightUnitor_eqToHom a)

omit hWa in
/-- The matrix of the symmetry of two letters, before the parity correction. -/
theorem Phi_sym_aux (a c : Fin D.p) :
    Phi ω Wa (U := [a] ++ [c]) (V := [c] ++ [a]) (sym a c) =
      (Wa c ⊗ₖ Wword ω Wa [a]) * superFlipFin (ω.γ (XR D [a])) (ω.γ (XR D [c])) * (Wa a ⊗ₖ Wword ω Wa [c])ᴴ := by
  rw [Phi_eq, Wword_eq, Wword_eq]
  exact (congrArg ((listRealization D).Phi ω (siteCoords D par) Wa (U := [a] ++ [c]) (V := [c] ++ [a]))
    (cross_sym a c).symm).trans ((listRealization D).Phi_cross ω (siteCoords D par) a c)

omit ω hWa in
variable (par) in
/-- The sign of a site of a piece. -/
abbrev siteSign (a : Fin D.p) : Matrix (SiteIdx (sites D par) a) (SiteIdx (sites D par) a) ℂ :=
  diagonal fun x => sgn ℂ (siteParity (sites D par) x)

omit ω hWa in
/-- The sign combination of two letters as a diagonal site matrix. -/
theorem sign_diag (a c : Fin D.p) :
    (1 / 2 : ℂ) • (1 + siteSign par a ⊗ₖ (1 : Matrix (SiteIdx (sites D par) c) (SiteIdx (sites D par) c) ℂ) +
      (1 : Matrix (SiteIdx (sites D par) a) (SiteIdx (sites D par) a) ℂ) ⊗ₖ siteSign par c -
        siteSign par a ⊗ₖ siteSign par c) =
      diagonal fun p : SiteIdx (sites D par) a × SiteIdx (sites D par) c =>
        sgn ℂ (siteParity (sites D par) p.1 * siteParity (sites D par) p.2) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  by_cases h1 : x = x' <;> by_cases h2 : y = y'
  · subst h1 h2
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, kroneckerMap_apply,
      diagonal_apply_eq, mul_one, one_mul, smul_eq_mul]
    rw [← VWord.sgn_half]
  · simp [h2, Matrix.one_apply, diagonal_apply]
  · simp [h1, Matrix.one_apply, diagonal_apply]
  · simp [h1, h2]

/-- **The fibre reads the symmetry of two letters as the graded exchange of the sites**, when the coordinates of the
letters are unitary and carry the parity of the fibre to the parity of the sites. -/
theorem Phi_sym (hpar : ∀ a, Wa a * ω.γ (XR D [a]) * (Wa a)ᴴ = siteSign par a) (a c : Fin D.p) :
    Phi ω Wa (U := [a] ++ [c]) (V := [c] ++ [a]) (sym a c) = siteSwap (S := sites D par) a c := by
  have hγ : ∀ b, ω.γ (XR D [b]) = (Wa b)ᴴ * siteSign par b * Wa b := fun b => by
    rw [← hpar b, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (hWa b).1, Matrix.one_mul, Matrix.mul_assoc,
      (hWa b).1, Matrix.mul_one]
  rw [Phi_sym_aux, Wword_single, Wword_single, superFlipFin, hγ a, hγ c,
    VWord.conj_expand _ _ (hWa a).1 (hWa c).1]
  set A := Wa a
  set C := Wa c
  set Ea := ofEquiv (Equiv.prodUnique (SiteIdx (sites D par) a) Unit).symm
  set Ec := ofEquiv (Equiv.prodUnique (SiteIdx (sites D par) c) Unit).symm
  set M := (1 + siteSign par a ⊗ₖ (1 : Matrix (SiteIdx (sites D par) c) (SiteIdx (sites D par) c) ℂ) +
      (1 : Matrix (SiteIdx (sites D par) a) (SiteIdx (sites D par) a) ℂ) ⊗ₖ siteSign par c -
        siteSign par a ⊗ₖ siteSign par c)
  have h1 := kron_comm_ofEquiv C (Ea * A)
  have h2 : ((Ea * A) ⊗ₖ C) * (A ⊗ₖ C)ᴴ =
      Ea ⊗ₖ (1 : Matrix (SiteIdx (sites D par) c) (SiteIdx (sites D par) c) ℂ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.mul_assoc, (hWa a).2, Matrix.mul_one, (hWa c).2]
  have h3 : (A ⊗ₖ C) * (A ⊗ₖ (Ec * C))ᴴ =
      (1 : Matrix (SiteIdx (sites D par) a) (SiteIdx (sites D par) a) ℂ) ⊗ₖ Ecᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_mul, ← mul_kronecker_mul, (hWa a).2, ← Matrix.mul_assoc,
      (hWa c).2, Matrix.one_mul]
  calc (C ⊗ₖ (Ea * A)) * (ofEquiv (Equiv.prodComm (Fin (ω.n (XR D [a]))) (Fin (ω.n (XR D [c])))) *
        (1 / 2 : ℂ) • ((A ⊗ₖ C)ᴴ * M * (A ⊗ₖ C))) * (A ⊗ₖ (Ec * C))ᴴ
      = ((C ⊗ₖ (Ea * A)) * ofEquiv (Equiv.prodComm (Fin (ω.n (XR D [a]))) (Fin (ω.n (XR D [c]))))) *
          (A ⊗ₖ C)ᴴ * ((1 / 2 : ℂ) • M) * ((A ⊗ₖ C) * (A ⊗ₖ (Ec * C))ᴴ) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = ofEquiv (Equiv.prodComm (SiteIdx (sites D par) a × Unit) (SiteIdx (sites D par) c)) *
          (Ea ⊗ₖ (1 : Matrix (SiteIdx (sites D par) c) (SiteIdx (sites D par) c) ℂ)) *
          ((1 / 2 : ℂ) • M) * ((1 : Matrix (SiteIdx (sites D par) a) (SiteIdx (sites D par) a) ℂ) ⊗ₖ Ecᴴ) := by
        rw [h1, h3, Matrix.mul_assoc (ofEquiv _), h2]
    _ = siteSwap (S := sites D par) a c := by
        rw [sign_diag, ← ofEquiv_refl, ← ofEquiv_refl, ofEquiv_adj, ofEquiv_prod, ofEquiv_prod, ofEquiv_trans,
          ofEquiv_mul, mul_ofEquiv]
        ext ⟨y1, y2, u⟩ ⟨x1, x2, v⟩
        simp only [Matrix.submatrix_apply, diagonal_apply, siteSwap, Matrix.of_apply, id, Equiv.symm_trans_apply,
          Equiv.prodComm_symm, Equiv.prodComm_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
          Equiv.symm_symm, Equiv.prodUnique_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.swap, Prod.mk.injEq]
        by_cases h1 : y2 = x1 <;> by_cases h2 : y1 = x2 <;> simp [h1, h2]

/-! ### The parity -/

omit ω hWa in
/-- The parity operator of the empty word is the identity. -/
theorem parityOp_nil_sites : parityOp (𝕜 := ℂ) (S := sites D par) [] = 1 := by
  ext x y
  simp [parityOp, wordParity, sgn]

omit ω hWa in
/-- The parity operator of `a :: U` is the site sign of `a` tensored with the parity operator of `U`. -/
theorem parityOp_cons_sites (a : Fin D.p) (U : List (Fin D.p)) :
    parityOp (𝕜 := ℂ) (S := sites D par) (a :: U) = siteSign par a ⊗ₖ parityOp (𝕜 := ℂ) (S := sites D par) U := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [parityOp, siteSign, Matrix.diagonal_apply, kroneckerMap_apply, Prod.mk.injEq]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy, wordParity, SymPlGH.Algebra.Super.sgn_add]

omit hWa in
/-- **The comparison of the fibres of a concatenation is even.** -/
theorem Kmat_even (U U' : List (Fin D.p)) :
    ω.γ (XR D (U ++ U')) * Kmat ω U U' = Kmat ω U U' * (ω.γ (XR D U) ⊗ₖ ω.γ (XR D U')) := by
  unfold Kmat
  rw [← Matrix.mul_assoc, ← ω.even (cT D U U'), Matrix.mul_assoc, ω.J_even, ← Matrix.mul_assoc]

omit hWa in
/-- **The coordinates of a word carry the parity of its fibre to the parity of its sites.** -/
theorem Wword_parity (hpar : ∀ a, Wa a * ω.γ (XR D [a]) * (Wa a)ᴴ = siteSign par a) : ∀ U : List (Fin D.p),
    Wword ω Wa U * ω.γ (XR D U) * (Wword ω Wa U)ᴴ = parityOp (𝕜 := ℂ) (S := sites D par) U
  | [] => by
    have h1 : ω.γ (XR D ([] : List (Fin D.p))) = 1 := ω.unit_even
    rw [h1, Matrix.mul_one, parityOp_nil_sites]
    exact (Wnil_unitary ω par).2
  | a :: U => by
    have ih := Wword_parity hpar U
    have hK := Kmat_unitary ω [a] U
    have hE := Kmat_even ω [a] U
    have hKK : (Kmat ω [a] U)ᴴ * ω.γ (XR D ([a] ++ U)) * Kmat ω [a] U = ω.γ (XR D [a]) ⊗ₖ ω.γ (XR D U) := by
      rw [Matrix.mul_assoc, hE, ← Matrix.mul_assoc, hK.1, Matrix.one_mul]
    change (Wa a ⊗ₖ Wword ω Wa U) * (Kmat ω [a] U)ᴴ * ω.γ (XR D ([a] ++ U)) *
      ((Wa a ⊗ₖ Wword ω Wa U) * (Kmat ω [a] U)ᴴ)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc (Wa a ⊗ₖ Wword ω Wa U) * (Kmat ω [a] U)ᴴ * ω.γ (XR D ([a] ++ U)) *
          (Kmat ω [a] U * (Wa a ⊗ₖ Wword ω Wa U)ᴴ)
        = (Wa a ⊗ₖ Wword ω Wa U) * ((Kmat ω [a] U)ᴴ * ω.γ (XR D ([a] ++ U)) * Kmat ω [a] U) *
          (Wa a ⊗ₖ Wword ω Wa U)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (Wa a * ω.γ (XR D [a]) * (Wa a)ᴴ) ⊗ₖ (Wword ω Wa U * ω.γ (XR D U) * (Wword ω Wa U)ᴴ) := by
        rw [hKK, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
      _ = parityOp (𝕜 := ℂ) (S := sites D par) (a :: U) := by
        rw [hpar a, ih, parityOp_cons_sites]

/-- **The coordinate reading of every arrow is even** (for Lemma 15.16). -/
theorem Phi_parity (hpar : ∀ a, Wa a * ω.γ (XR D [a]) * (Wa a)ᴴ = siteSign par a) {U V : List (Fin D.p)}
    (f : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩) :
    Phi ω Wa f * parityOp (𝕜 := ℂ) (S := sites D par) U = parityOp (𝕜 := ℂ) (S := sites D par) V * Phi ω Wa f := by
  have hU := Wword_unitary ω hWa U
  have hV := Wword_unitary ω hWa V
  have hev : psi ω f * ω.γ (XR D U) = ω.γ (XR D V) * psi ω f := ω.even _
  rw [← Wword_parity ω hpar U, ← Wword_parity ω hpar V]
  unfold Phi
  calc Wword ω Wa V * psi ω f * (Wword ω Wa U)ᴴ * (Wword ω Wa U * ω.γ (XR D U) * (Wword ω Wa U)ᴴ)
      = Wword ω Wa V * (psi ω f * ω.γ (XR D U)) * (Wword ω Wa U)ᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Wword ω Wa U)ᴴ, hU.1, Matrix.one_mul]
    _ = Wword ω Wa V * (ω.γ (XR D V) * psi ω f) * (Wword ω Wa U)ᴴ := by rw [hev]
    _ = Wword ω Wa V * ω.γ (XR D V) * (Wword ω Wa V)ᴴ * (Wword ω Wa V * psi ω f * (Wword ω Wa U)ᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Wword ω Wa V)ᴴ, hV.1, Matrix.one_mul]

/-! ### Coordinates from charts of the letter algebras -/

omit hWa in
/-- The read multiplication of a letter is the site coordinate of its multiplication map times the
    comparison matrix of `[a]` with `[a]`. -/
theorem mRead_eq (a : Fin D.p) :
    mRead ω a = psi ω (U := [a] ++ [a]) (V := [a]) (mul a) * Kmat ω [a] [a] := by
  rw [mRead, rMul, ω.map_comp, Matrix.mul_assoc]
  rfl

omit hWa in
/-- The parity of the range of a letter in the coordinates of a chart is the site sign of the letter. -/
theorem chart_parity_matrix {a : Fin D.p} (ch : AtomChart ω a (fun i => par a i.val)) :
    ch.cᴴ * ω.γ (XR D [a]) * ch.c = siteSign par a := by
  ext y ⟨i, j⟩
  rw [VWord.entry_col (ch.cᴴ * ω.γ (XR D [a]) * ch.c) y (i, j), ← mulVec_mulVec, ← mulVec_mulVec,
    ← matCoords_single, ch.parity, mulVec_mulVec, ch.iso, one_mulVec,
    SymPlGH.Algebra.SuperStar.conj_single_eq_smul, SymPlGH.Algebra.SuperStar.matCoords_smul, matCoords_single]
  by_cases h : y = (i, j)
  · subst h
    simp only [siteSign, siteParity, diagonal_apply_eq, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [← SymPlGH.Algebra.Super.sgn_add]
    rfl
  · simp [siteSign, h]

omit Wa hWa in
/-- The coordinates of the letters from charts of their letter algebras. -/
def chartWa (ch : ∀ a, AtomChart ω a (fun i => par a i.val)) (a : Fin D.p) :
    Matrix (SiteIdx (sites D par) a) (Fin (ω.n (XR D [a]))) ℂ := (ch a).cᴴ

omit Wa hWa in
/-- The gauge of a letter given by its chart is unitary. -/
theorem chartWa_unitary (ch : ∀ a, AtomChart ω a (fun i => par a i.val)) (a : Fin D.p) :
    (chartWa ω ch a)ᴴ * chartWa ω ch a = 1 ∧ chartWa ω ch a * (chartWa ω ch a)ᴴ = 1 := by
  simp only [chartWa, conjTranspose_conjTranspose]
  exact ⟨(ch a).coiso, (ch a).iso⟩

omit Wa hWa in
/-- The gauge of a letter given by its chart carries the parity of its range to the site sign. -/
theorem chartWa_parity (ch : ∀ a, AtomChart ω a (fun i => par a i.val)) (a : Fin D.p) :
    chartWa ω ch a * ω.γ (XR D [a]) * (chartWa ω ch a)ᴴ = siteSign par a := by
  rw [chartWa, conjTranspose_conjTranspose]
  exact chart_parity_matrix ω (ch a)

omit Wa hWa in
/-- **The reading of the unit of a letter algebra is `siteUnit`.** -/
theorem chart_unit_phi (ch : ∀ a, AtomChart ω a (fun i => par a i.val)) (a : Fin D.p) :
    Phi ω (chartWa ω ch) (U := []) (V := [a]) (unit a) = siteUnit (S := sites D par) a := by
  ext y v
  rw [VWord.entry_col (Phi ω (chartWa ω ch) (U := []) (V := [a]) (unit a)) y v]
  unfold Phi
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  let i0 : Fin (ω.n (XR D [])) := ω.unitIdx
  have hs : ∀ i : Fin (ω.n (XR D [])), i = i0 := fun i => ω.eq_unitIdx i
  have h1 : (Wword ω (chartWa ω ch) [])ᴴ *ᵥ Pi.single v 1 = Pi.single i0 1 := by
    funext i
    rw [hs i]
    simp [Wword, Wnil, mulVec, dotProduct, conjTranspose_apply]
  have h2 : psi ω (U := []) (V := [a]) (unit a) *ᵥ Pi.single i0 1 = ω.unitVec (rUnit D a) := by
    rw [mulVec_single_one]
    rfl
  rw [h1, h2, ← (ch a).unit, Wword_single, ← mulVec_mulVec, chartWa,
    Matrix.mulVec_mulVec (M := (ch a).cᴴ) (N := (ch a).c), (ch a).iso, one_mulVec]
  obtain ⟨⟨p, q⟩, u⟩ := y
  rw [ofEquiv_mulVec_apply]
  by_cases hpq : p = q <;> simp [matCoords, siteUnit, Matrix.one_apply, hpq]

omit Wa hWa in
/-- **The reading of the product of a letter algebra is `siteMul`.** -/
theorem chart_mul_phi (ch : ∀ a, AtomChart ω a (fun i => par a i.val)) (a : Fin D.p) :
    Phi ω (chartWa ω ch) (U := [a] ++ [a]) (V := [a]) (mul a) = siteMul (S := sites D par) a := by
  ext y ⟨x1, x2⟩
  rw [VWord.entry_col (Phi ω (chartWa ω ch) (U := [a] ++ [a]) (V := [a]) (mul a)) y (x1, x2)]
  unfold Phi
  have hW2 : (Wword ω (chartWa ω ch) ([a] ++ [a]))ᴴ =
      Kmat ω [a] [a] * ((ch a).c ⊗ₖ (Wword ω (chartWa ω ch) [a])ᴴ) := by
    show ((chartWa ω ch a ⊗ₖ Wword ω (chartWa ω ch) [a]) * (Kmat ω [a] [a])ᴴ)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, chartWa,
      conjTranspose_conjTranspose]
  have hE : (Wword ω (chartWa ω ch) [a])ᴴ *ᵥ Pi.single x2 1 = (ch a).c *ᵥ Pi.single x2.1 1 := by
    rw [Wword_single, conjTranspose_mul, chartWa, conjTranspose_conjTranspose, ← mulVec_mulVec, ofEquiv_adj,
      Equiv.symm_symm]
    congr 1
    funext k
    obtain ⟨k1, u⟩ := x2
    simp only [ofEquiv, mulVec, dotProduct, Pi.single_apply, Matrix.of_apply]
    by_cases h : k = k1 <;> simp [h]
  rw [← mulVec_mulVec, ← mulVec_mulVec, hW2, ← mulVec_mulVec, VWord.single_prod, kron_mulVec_vecTensor, hE,
    Matrix.mulVec_mulVec (M := psi ω (U := [a] ++ [a]) (V := [a]) (mul a)) (N := Kmat ω [a] [a]),
    ← mRead_eq, ← matCoords_single, ← matCoords_single, (ch a).mul, Wword_single,
    ← mulVec_mulVec, chartWa, Matrix.mulVec_mulVec (M := (ch a).cᴴ) (N := (ch a).c), (ch a).iso, one_mulVec]
  obtain ⟨⟨p, q⟩, u⟩ := y
  obtain ⟨i, j⟩ := x1
  obtain ⟨⟨k, l⟩, v⟩ := x2
  rw [ofEquiv_mulVec_apply]
  simp only [Equiv.symm_symm, Equiv.prodUnique_apply, siteMul, Matrix.of_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [single_mul_single_same, mul_one, matCoords_single]
    by_cases hpi : i = p
    · subst hpi
      by_cases hql : l = q
      · subst hql
        simp
      · simp [Ne.symm hql]
    · simp [Ne.symm hpi]
  · rw [Matrix.single_mul_single_of_ne (h := hjk)]
    simp [hjk, matCoords]

end AtomWord

end SymPlGH.Evaluation.Odd.Record
