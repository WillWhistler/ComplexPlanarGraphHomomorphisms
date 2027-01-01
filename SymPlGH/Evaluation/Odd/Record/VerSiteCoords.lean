module

public import SymPlGH.Evaluation.Odd.Record.VerCoords

/-!
# The site coordinates of the fibre of a word of pieces

Theorem 13.32 and Lemma 15.17.

Given, for every piece `a`, unitary coordinates `Wa a` of the fibre of the letter `[a]` indexed by the matrix
units `E_{ss'}` of `End(S_a)`, the fibre of a word `U` gets the coordinates `Wword Wa U`, built letter by
letter through the identifications `Kmat`: unitary (`Wword_unitary`) and multiplicative for joined words
(`Wword_append`). The coordinate reading `Phi Wa f = Wword V · ω(f) · Wword Uᴴ` of a map of words is
functorial, carries adjoints to conjugate transposes and tensor products to the Kronecker product of site
matrices (`Phi_comp`, `Phi_id`, `Phi_adjoint`, `Phi_tensor`), and is injective (`Phi_injective`). These are the
coordinates of the realization of the lists of letters by the words of pieces in the coordinates of the words by
their sites (`VWord.siteCoords`; `Wword_eq`, `Phi_eq` with `Pair.ListRealization.Wword`,
`Pair.ListRealization.Phi`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Overlap (SiteIdx WordSiteIdx SiteMatrix siteKron siteAdj siteAppendEquiv)
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open scoped Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws} {H : CrossingLaws D} (ω : UnitarySuperFibre (Ranges H) (rangesDagger H))

/-- The sites of the pieces. -/
abbrev sites (D : VComponent laws) := pieceSites D.G.spin D.G.parity

variable (D) in
/-- **The coordinates of the words of pieces by their sites**: one matrix unit per site. -/
abbrev siteCoords : WordCoordinates (SiteIdx (sites D)) where
  W := WordSiteIdx (sites D)
  nil := Equiv.refl _
  cons _ _ := Equiv.refl _

/-- The append equivalence of site coordinates is the site append equivalence. -/
theorem appendEquiv_siteCoords : ∀ u u' : List (Fin D.G.pieces),
    (siteCoords D).appendEquiv u u' = siteAppendEquiv (sites D) u u'
  | [], _ => Equiv.ext fun _ => rfl
  | a :: u, u' => Equiv.ext fun x => by
    obtain ⟨y, z⟩ := x
    have ih : (siteCoords D).appendEquiv u u' z = siteAppendEquiv (sites D) u u' z :=
      congrArg (fun e : WordSiteIdx (sites D) (u ++ u') ≃ WordSiteIdx (sites D) u × WordSiteIdx (sites D) u' => e z)
        (appendEquiv_siteCoords u u')
    show ((y, ((siteCoords D).appendEquiv u u' z).1), ((siteCoords D).appendEquiv u u' z).2) =
      ((y, (siteAppendEquiv (sites D) u u' z).1), (siteAppendEquiv (sites D) u u' z).2)
    rw [ih]

/-- The empty word has one state. -/
theorem nn_nil : nn ω ([] : List (Fin D.G.pieces)) = 1 := ω.unit_dim

/-- The coordinate of the empty word. -/
def Wnil : Matrix (WordSiteIdx (sites D) []) (Fin (nn ω ([] : List (Fin D.G.pieces)))) ℂ :=
  Matrix.of fun _ _ => 1

/-- The empty word chart is unitary. -/
theorem Wnil_unitary :
    (Wnil ω (D := D))ᴴ * Wnil ω = 1 ∧ Wnil ω (D := D) * (Wnil ω)ᴴ = 1 :=
  ListRealization.Wnil_unitary ω (siteCoords D)

variable (Wa : ∀ a : Fin D.G.pieces, Matrix (SiteIdx (sites D) a) (Fin (nn ω [a])) ℂ)

/-- **The coordinates of the fibre of a word**, letter by letter. -/
def Wword : ∀ U : List (Fin D.G.pieces), Matrix (WordSiteIdx (sites D) U) (Fin (nn ω U)) ℂ
  | [] => Wnil ω
  | a :: U => (Wa a ⊗ₖ Wword U) * (Kmat ω [a] U)ᴴ

/-- The coordinates of the fibre of a word are those of the realization of the lists of letters. -/
theorem Wword_eq : ∀ U : List (Fin D.G.pieces),
    Wword ω Wa U = (listRealization D).Wword ω (siteCoords D) Wa U
  | [] => rfl
  | a :: U => by
    show (Wa a ⊗ₖ Wword ω Wa U) * (Kmat ω [a] U)ᴴ = _
    rw [Wword_eq U]
    rfl

variable {Wa} (hWa : ∀ a, (Wa a)ᴴ * Wa a = 1 ∧ Wa a * (Wa a)ᴴ = 1)
include hWa

/-- The word chart is unitary. -/
theorem Wword_unitary (U : List (Fin D.G.pieces)) :
    (Wword ω Wa U)ᴴ * Wword ω Wa U = 1 ∧ Wword ω Wa U * (Wword ω Wa U)ᴴ = 1 := by
  rw [Wword_eq]
  exact (listRealization D).Wword_unitary ω (siteCoords D) hWa U

omit hWa in
omit ω in
/-- The concatenation map with the empty word on the left is the left unitor. -/
theorem cT_nil_left (U : List (Fin D.G.pieces)) : cT H [] U = (λ_ (X H U)).hom :=
  (listRealization D).cT_nil_left (centralLetters H) U

omit hWa in
/-- The concatenation coordinates with the empty word on the left are a reindexing. -/
theorem Kmat_nil_left (U : List (Fin D.G.pieces)) :
    Kmat ω [] U = ofEquiv ((Equiv.prodCongr (finCongr (nn_nil ω)) (Equiv.refl _)).trans
      (Equiv.uniqueProd (Fin (nn ω U)) (Fin 1))) :=
  (listRealization D).Kmat_nil_left ω U

omit hWa in
/-- The word chart of a concatenation is the product of the word charts conjugated by the
concatenation coordinates. -/
theorem Wword_append (U U' : List (Fin D.G.pieces)) :
    Wword ω Wa (U ++ U') = (Wword ω Wa U ⊗ₖ Wword ω Wa U').submatrix (siteAppendEquiv (sites D) U U') id *
      (Kmat ω U U')ᴴ := by
  rw [Wword_eq, Wword_eq, Wword_eq, ← appendEquiv_siteCoords]
  exact (listRealization D).Wword_append ω (siteCoords D) U U'

variable (Wa) in
/-- **The coordinate reading of a map of words** in the sites of the pieces. -/
def Phi {U V : List (Fin D.G.pieces)} (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩) : SiteMatrix ℂ (sites D) U V :=
  Wword ω Wa V * psi ω f * (Wword ω Wa U)ᴴ

omit hWa in
/-- The coordinate reading is that of the realization of the lists of letters. -/
theorem Phi_eq {U V : List (Fin D.G.pieces)} (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩) :
    Phi ω Wa f = (listRealization D).Phi ω (siteCoords D) Wa f := by
  unfold Phi
  rw [Wword_eq, Wword_eq]
  rfl

variable (Wa) in
/-- The coordinate reading as a linear map. -/
def PhiL (U V : List (Fin D.G.pieces)) : ((⟨U⟩ : VWord laws D) ⟶ ⟨V⟩) →ₗ[ℂ] SiteMatrix ℂ (sites D) U V where
  toFun := Phi ω Wa
  map_add' f g := by
    simp only [Phi, ← psiL_apply, map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c f := by
    simp only [Phi, ← psiL_apply, map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The site coordinates of a composite are the product in the reverse order. -/
theorem Phi_comp {U V W : List (Fin D.G.pieces)} (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩)
    (g : (⟨V⟩ : VWord laws D) ⟶ ⟨W⟩) : Phi ω Wa (f ≫ g) = Phi ω Wa g * Phi ω Wa f := by
  rw [Phi_eq, Phi_eq, Phi_eq]
  exact (listRealization D).Phi_comp ω (siteCoords D) hWa f g

/-- The site coordinates of the identity are the identity. -/
theorem Phi_id (U : List (Fin D.G.pieces)) : Phi ω Wa (𝟙 (⟨U⟩ : VWord laws D)) = 1 := by
  rw [Phi_eq]
  exact (listRealization D).Phi_id ω (siteCoords D) hWa U

omit hWa in
/-- The complex site adjoint is the conjugate transpose. -/
theorem siteAdj_eq {X Y : List (Fin D.G.pieces)} (M : SiteMatrix ℂ (sites D) X Y) :
    siteAdj (starRingEnd ℂ) M = Mᴴ := by
  ext i j; simp [siteAdj, conjTranspose_apply]

omit hWa in
/-- The site coordinates of the adjoint are the site adjoint. -/
theorem Phi_adjoint {U V : List (Fin D.G.pieces)} (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩) :
    Phi ω Wa (monoidalDagger.adjoint f) = siteAdj (starRingEnd ℂ) (Phi ω Wa f) := by
  rw [siteAdj_eq, Phi_eq, Phi_eq]
  exact (listRealization D).Phi_adjoint ω (siteCoords D) f

/-- Morphisms are determined by their site coordinates. -/
theorem Phi_injective {U V : List (Fin D.G.pieces)} {f g : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩}
    (h : Phi ω Wa f = Phi ω Wa g) : f = g := by
  rw [Phi_eq, Phi_eq] at h
  exact (listRealization D).Phi_injective ω (siteCoords D) hWa h

omit hWa in
/-- **The coordinate reading of a tensor product is the Kronecker product of site matrices.** -/
theorem Phi_tensor {U V U' V' : List (Fin D.G.pieces)} (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩)
    (g : (⟨U'⟩ : VWord laws D) ⟶ ⟨V'⟩) :
    Phi ω Wa (U := U ++ U') (V := V ++ V') (f ⊗ₘ g) = siteKron (Phi ω Wa f) (Phi ω Wa g) := by
  have h := (listRealization D).Phi_tensor ω (siteCoords D) (Wa := Wa) f g
  rw [appendEquiv_siteCoords, appendEquiv_siteCoords] at h
  rw [Phi_eq, Phi_eq, Phi_eq, siteKron]
  exact (congrArg ((listRealization D).Phi ω (siteCoords D) Wa (U := U ++ U') (V := V ++ V'))
    (tens_eq f g).symm).trans h

end VWord

end SymPlGH.Evaluation.Odd.Record
