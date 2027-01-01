module

public import SymPlGH.Decision.Spaces.Graded.GDisj

/-!
# Lemma 44.1: the two reductions agree

Suppose that, for every two steps of the reduction of grade words that can be applied to overlapping positions of
one word, some two complete reductions `L` and `L'` of the shortest word on which this happens, beginning with these
two steps, have `L L'^*` allowed (`OverlapTests`: the occurrences intersect and together cover the word). If
`f : X → Y` is an allowed map between mixed strings and `L` and `M` are complete reductions of `Y` and of `X`, then
`L f M^*` is allowed.

A mixed string is a presented wire followed by a grade word, and allowed maps are maps between mixed strings with
one grade word `w`; here `X = A w` and `Y = B w`. The grade words are the valid words (`Factors.Valid`), and the
identities (K5), (K6) of the layer enter through `GRules.NChecks`.

* `lemma_44_1`: the statement for complete reductions `L`, `M` ending at a given word `w'` that admits no step.
* `lemma_44_1_complete`: the statement for any two complete reductions; their final words agree.
* `lemma_44_1_of_checks`: the same, from the graded checks, which contain (K7) as a field.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.ReductionsAgree

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Spaces.Graded.SPath PObj

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d) G}

/-- **Lemma 44.1** (the two reductions agree), for complete reductions `L`, `M` of the grade word `w` ending at
the word `w'` that admits no step: if `f : A w → B w` is allowed, then `L f M^*` is allowed. -/
theorem lemma_44_1 (Rs : GRules ltr) (hN : Rs.NChecks) (hT : OverlapTests Rs) {w : List (GLetter Φ.n)}
    (hv : Φ.Valid w) (L M : SPath Φ w) (w' : List (GLetter Φ.n)) (hL : L.last = w') (hM : M.last = w')
    (hi : Φ.Irreducible w') {A B : PObj (genWordCat d G)}
    {f : A.X ⊗ (strS ltr w).V ⟶ B.X ⊗ (strS ltr w).V} (hf : (strS ltr w).Adm f) :
    (strS ltr w').Adm (A := A.tensor (M.obj Rs)) (B := B.tensor (L.obj Rs))
      ((α_ _ _ _).hom ≫ A.X ◁ d.adjoint (M.mapTo Rs hM) ≫ f ≫ B.X ◁ L.mapTo Rs hL ≫ (α_ _ _ _).inv) :=
  comp_conj Rs hN (comparison Rs hN (localConf_of_overlapTests Rs hN hT) w) hv L M w' hL hM hi hf

/-- **Lemma 44.1** (the two reductions agree), for any two complete reductions `L` and `M` of the grade word `w`:
they end at one word, and if `f : A w → B w` is allowed, then `L f M^*` is allowed. -/
theorem lemma_44_1_complete (Rs : GRules ltr) (hN : Rs.NChecks) (hT : OverlapTests Rs)
    {w : List (GLetter Φ.n)} (hv : Φ.Valid w) (L M : SPath Φ w) (hLi : Φ.Irreducible L.last)
    (hMi : Φ.Irreducible M.last) {A B : PObj (genWordCat d G)}
    {f : A.X ⊗ (strS ltr w).V ⟶ B.X ⊗ (strS ltr w).V} (hf : (strS ltr w).Adm f) :
    M.last = L.last ∧ ∀ hM : M.last = L.last,
      (strS ltr L.last).Adm (A := A.tensor (M.obj Rs)) (B := B.tensor (L.obj Rs))
        ((α_ _ _ _).hom ≫ A.X ◁ d.adjoint (M.mapTo Rs hM) ≫ f ≫ B.X ◁ L.mapTo Rs rfl ≫ (α_ _ _ _).inv) :=
  ⟨Φ.reduce_unique hv hv rfl (rtg M) (rtg L) hMi hLi,
    fun hM => lemma_44_1 Rs hN hT hv L M L.last rfl hM hLi hf⟩

/-- **Lemma 44.1** from the graded checks, whose overlap tests are the hypothesis (K7). -/
theorem lemma_44_1_of_checks (gc : GradedChecks (d := d) G) {w : List (GLetter gc.Φ.n)}
    (hv : gc.Φ.Valid w) (L M : SPath gc.Φ w) (hLi : gc.Φ.Irreducible L.last)
    (hMi : gc.Φ.Irreducible M.last) {A B : PObj (genWordCat d G)}
    {f : A.X ⊗ (strS gc.ltr w).V ⟶ B.X ⊗ (strS gc.ltr w).V} (hf : (strS gc.ltr w).Adm f) :
    M.last = L.last ∧ ∀ hM : M.last = L.last,
      (strS gc.ltr L.last).Adm (A := A.tensor (M.obj gc.Rs)) (B := B.tensor (L.obj gc.Rs))
        ((α_ _ _ _).hom ≫ A.X ◁ d.adjoint (M.mapTo gc.Rs hM) ≫ f ≫ B.X ◁ L.mapTo gc.Rs rfl ≫
          (α_ _ _ _).inv) :=
  lemma_44_1_complete gc.Rs gc.nchecks gc.overlap hv L M hLi hMi hf

end SymPlGH.Paper.ReductionsAgree
