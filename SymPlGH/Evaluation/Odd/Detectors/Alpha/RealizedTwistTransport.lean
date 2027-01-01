module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedCoreTransport
public import SymPlGH.Evaluation.Odd.Chains.WordTwistTransport
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotTwistWords

/-!
# Maps of realized words built from maps of a second chain datum, and their twisted unitaries (Lemma 13.27)

See Section 15.

For two chain data with letters of equal readings and agreeing twisted unitaries, and an alphabet realized in the
words of the second:

* `transportMap`: a map of the words of the first chain datum carried to the words of the second along the equal
  readings, agreeing with it (`homTr_transportMap`);
* `carriedPair_of_fam`: if a map `ψ` of realized words agrees with a map `φ` of the first chain datum, and `φ` is
  carried by the twisted unitaries to `φ'`, then `ψ` is carried to the map with realization the transport of `φ'`,
  when the realizations of the two words are unitary; that map agrees with `φ'`;
* `carried_appendConj`: maps of products of words carried by the products of the twisted unitaries give carried maps
  of the concatenated words through the append isomorphisms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Record

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K}
  {L₁ L₂ : Type} {read₁ : L₁ → BimCat F} {read₂ : L₂ → BimCat F}
  {act₁ : ActualClass (ReadWords.dagger read₁ (BimCat.bimMonoidalDagger (F := F)))}
  {act₂ : ActualClass (ReadWords.dagger read₂ (BimCat.bimMonoidalDagger (F := F)))}
  (D₁ : ChainData (ReadWords.dagger read₁ (BimCat.bimMonoidalDagger (F := F))) act₁)
  (D₂ : ChainData (ReadWords.dagger read₂ (BimCat.bimMonoidalDagger (F := F))) act₂)
  (hL : ∀ b, SymPlGH.Decision.Spaces.Words.real read₁ (D₁.letter b) =
    SymPlGH.Decision.Spaces.Words.real read₂ (D₂.letter b))

/-- **A map of the words of the first chain datum carried to the words of the second** along the equal readings. -/
def transportMap {T T' : List Bool} (φ : D₁.wordObj T ⟶ D₁.wordObj T') : D₂.wordObj T ⟶ D₂.wordObj T' :=
  InducedCategory.homMk (eqToHom (wordReal_eq D₁ D₂ hL T).symm ≫ φ.hom ≫ eqToHom (wordReal_eq D₁ D₂ hL T'))

/-- A transported map agrees with the original along the word equalities. -/
theorem homTr_transportMap {T T' : List Bool} (φ : D₁.wordObj T ⟶ D₁.wordObj T') :
    HomTr (wordReal_eq D₁ D₂ hL T) (wordReal_eq D₁ D₂ hL T') φ.hom (transportMap D₁ D₂ hL φ).hom := by
  unfold HomTr transportMap
  simp

variable (uL₁ : ∀ b, BimCat.TwistIso a (SymPlGH.Decision.Spaces.Words.real read₁ (D₁.letter b))
    (SymPlGH.Decision.Spaces.Words.real read₁ (D₁.letter b)))
  (uL₂ : ∀ b, BimCat.TwistIso a (SymPlGH.Decision.Spaces.Words.real read₂ (D₂.letter b))
    (SymPlGH.Decision.Spaces.Words.real read₂ (D₂.letter b)))
  (hu : ∀ b, HEq (uL₁ b) (uL₂ b)) {L : Type} (A : Realized D₂ L)

omit hL in
/-- The realization of a word equal to a word with unitary realization is unitary. -/
theorem rincl_unitary_of_eq {U V : FreeMonoidalCategory L} (h : U = V)
    (hV : (ReadWords.dagger read₂ (BimCat.bimMonoidalDagger (F := F))).adjoint (A.rincl V) ≫ A.rincl V = 𝟙 _) :
    (ReadWords.dagger read₂ (BimCat.bimMonoidalDagger (F := F))).adjoint (A.rincl U) ≫ A.rincl U = 𝟙 _ := by
  subst h
  exact hV

omit hL in
/-- The adjoint of a coherence isomorphism is its inverse. -/
theorem adjoint_eqToHom_comp_eqToHom {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
    [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] (dg : MonoidalDagger 𝒞) {X Y : 𝒞} (e : X = Y) :
    dg.adjoint (eqToHom e) ≫ eqToHom e = 𝟙 Y := by
  subst e
  simp

omit hL in
/-- The realization of a word that is a coherence isomorphism is unitary. -/
theorem rincl_unitary_of_eqToHom {U : FreeMonoidalCategory L} (e : aread A.obj U = D₂.wordObj (A.rword U))
    (h : A.rincl U = eqToHom e) :
    (ReadWords.dagger read₂ (BimCat.bimMonoidalDagger (F := F))).adjoint (A.rincl U) ≫ A.rincl U = 𝟙 _ := by
  rw [h]
  exact adjoint_eqToHom_comp_eqToHom _ e

include hu in
/-- **Maps of realized words carried from a second chain datum** (Lemma 13.27): a map `ψ` agreeing with `φ`, `φ`
carried to `φ'`, gives `ψ` carried to the map with realization the transport of `φ'`, which agrees with `φ'`. -/
theorem carriedPair_of_fam {U V : FreeMonoidalCategory L} (ψ : aread A.obj U ⟶ aread A.obj V)
    (φ φ' : D₁.wordObj (A.rword U) ⟶ D₁.wordObj (A.rword V))
    (h : HomTr (wordReal_eq D₁ D₂ hL (A.rword U)) (wordReal_eq D₁ D₂ hL (A.rword V)) φ.hom (A.realize ψ).hom)
    (hF : (BimCat.wordTwist D₁ D₁ uL₁ (A.rword V)).U * BimCat.mat φ.hom =
      BimCat.mat φ'.hom * (BimCat.wordTwist D₁ D₁ uL₁ (A.rword U)).U)
    (hU : (ReadWords.dagger read₂ (BimCat.bimMonoidalDagger (F := F))).adjoint (A.rincl U) ≫ A.rincl U = 𝟙 _)
    (hV : (ReadWords.dagger read₂ (BimCat.bimMonoidalDagger (F := F))).adjoint (A.rincl V) ≫ A.rincl V = 𝟙 _) :
    realizeCarried D₂ uL₂ A ψ (A.mapOfRealize (transportMap D₁ D₂ hL φ')) ∧
      HomTr (wordReal_eq D₁ D₂ hL (A.rword U)) (wordReal_eq D₁ D₂ hL (A.rword V)) φ'.hom
        (A.realize (A.mapOfRealize (transportMap D₁ D₂ hL φ'))).hom := by
  have hr : A.realize (A.mapOfRealize (transportMap D₁ D₂ hL φ')) = transportMap D₁ D₂ hL φ' :=
    A.realize_mapOfRealize _ hU hV
  have h' : HomTr (wordReal_eq D₁ D₂ hL (A.rword U)) (wordReal_eq D₁ D₂ hL (A.rword V)) φ'.hom
      (A.realize (A.mapOfRealize (transportMap D₁ D₂ hL φ'))).hom := by
    rw [hr]
    exact homTr_transportMap D₁ D₂ hL φ'
  refine ⟨?_, h'⟩
  exact (BimCat.carried_iff_of_homTr (wordReal_eq D₁ D₂ hL (A.rword U)) (wordReal_eq D₁ D₂ hL (A.rword V))
    (BimCat.wordTwist_heq D₁ D₂ hL uL₁ uL₂ hu (A.rword U)) (BimCat.wordTwist_heq D₁ D₂ hL uL₁ uL₂ hu (A.rword V))
    h h').1 hF

omit hL in
/-- **Maps of products of words carried by the products of the twisted unitaries give carried maps of the
concatenated words** through the append isomorphisms. -/
theorem carried_appendConj {T₁ T₂ T₃ T₄ : List Bool}
    {l l' : D₁.wordObj T₁ ⊗ D₁.wordObj T₂ ⟶ D₁.wordObj T₃ ⊗ D₁.wordObj T₄}
    (h : ((BimCat.wordTwist D₁ D₁ uL₁ T₃).tensor (BimCat.wordTwist D₁ D₁ uL₁ T₄)).U * BimCat.mat l.hom =
      BimCat.mat l'.hom * ((BimCat.wordTwist D₁ D₁ uL₁ T₁).tensor (BimCat.wordTwist D₁ D₁ uL₁ T₂)).U) :
    (BimCat.wordTwist D₁ D₁ uL₁ (T₃ ++ T₄)).U *
        BimCat.mat ((D₁.appendIso T₁ T₂).hom ≫ l ≫ (D₁.appendIso T₃ T₄).inv).hom =
      BimCat.mat ((D₁.appendIso T₁ T₂).hom ≫ l' ≫ (D₁.appendIso T₃ T₄).inv).hom *
        (BimCat.wordTwist D₁ D₁ uL₁ (T₁ ++ T₂)).U := by
  simp only [InducedCategory.comp_hom, BimCat.mat_comp]
  exact twist_three (appendHom_twist (uL := uL₁) T₁ T₂) h (BimCat.appendInv_twist D₁ uL₁ T₃ T₄)

end SymPlGH.Evaluation.Odd.Detectors.Alpha
