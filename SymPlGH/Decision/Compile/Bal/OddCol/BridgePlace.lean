module

public import SymPlGH.Decision.Compile.Bal.OddCol.AllBridge
public import SymPlGH.Decision.Compile.Bal.OddCol.ExtRead

/-!
# Realized bridges placed at outer letters

Section 44 (for each `i`, bimodules `D_i` from `i` to `o` and `D'_i` from `o` to `i`, and a
bimodule isometry `a_i : e_i K → D_i D'_i`; the outer letters of a grading part have codes after those of
the shape). Bridges of bimodules whose bridges are letters of a balanced word category are bridges of that category,
each bridge the word of its letter (`Bridges.place`): the maps out of the unit carried along the identifications of
the letters keep their projections, and the supports are carried along the same identifications.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- A left support carried along an identification of bimodules. -/
theorem lact_carry {M M' : BimCat F} (h : M' = M) (e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))
    (he : (λ_ M).inv ≫ e ▷ M ≫ (λ_ M).hom = 𝟙 M) : (λ_ M').inv ≫ e ▷ M' ≫ (λ_ M').hom = 𝟙 M' := by
  subst h
  exact he

/-- A right support carried along an identification of bimodules. -/
theorem ract_carry {M M' : BimCat F} (h : M' = M) (e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))
    (he : (ρ_ M).inv ≫ M ◁ e ≫ (ρ_ M).hom = 𝟙 M) : (ρ_ M').inv ≫ M' ◁ e ≫ (ρ_ M').hom = 𝟙 M' := by
  subst h
  exact he

/-- A transport along an equality of bimodules followed by its adjoint is the identity. -/
theorem eqToHom_adj_cancel {M M' : BimCat F} (h : M = M') :
    eqToHom h ≫ (bimMonoidalDagger (F := F)).adjoint (eqToHom h) = 𝟙 M := by
  subst h
  rw [eqToHom_refl, (bimMonoidalDagger (F := F)).adjoint_id, Category.id_comp]

variable {κ Λ : Type} {R : κ → BimCat F} {D : Λ → BimCat F} (br : Bridges (bimMonoidalDagger (F := F)) R D)
  (A : ℕ → BimCat F) (cD cD' : br.I → ℕ) (hD : ∀ i, A (cD i) = br.Db i) (hD' : ∀ i, A (cD' i) = br.Db' i)

include hD hD' in
/-- The placed bridge objects are the tensor products of the outer letters at their codes. -/
theorem place_eq (i : br.I) : br.Db i ⊗ br.Db' i = A (cD i) ⊗ A (cD' i) := by rw [hD i, hD' i]

/-- The map of a placed bridge: the map of the bridge carried to the letters. -/
def placeA (i : br.I) : 𝟙_ (BimCat F) ⟶ A (cD i) ⊗ A (cD' i) :=
  br.a i ≫ eqToHom (place_eq br A cD cD' hD hD' i)

/-- The placed bridge times its adjoint is the bridge times its adjoint. -/
theorem placeA_proj (i : br.I) :
    placeA br A cD cD' hD hD' i ≫ (bimMonoidalDagger (F := F)).adjoint (placeA br A cD cD' hD hD' i) =
      br.a i ≫ (bimMonoidalDagger (F := F)).adjoint (br.a i) := by
  unfold placeA
  rw [(bimMonoidalDagger (F := F)).adjoint_comp, Category.assoc, ← Category.assoc (eqToHom _),
    eqToHom_adj_cancel, Category.id_comp]

/-- **Bridges of bimodules placed at letters of a balanced word category** (Section 44): each bridge the
word of its letter, each map the map of the bridge carried to the letters. -/
def Bridges.place {κ' Λ' : Type} (R' : κ' → BalObj A) (D' : Λ' → BalObj A) :
    Bridges (BalObj.monoidalDagger A) R' D' where
  I := br.I
  fin := br.fin
  o := br.o
  o_o := br.o_o
  Db i := ⟨.letter (cD i)⟩
  Db' i := ⟨.letter (cD' i)⟩
  a i := boHom (placeA br A cD cD' hD hD' i)
  e_orth i j hij := by
    show (placeA br A cD cD' hD hD' i ≫ (bimMonoidalDagger (F := F)).adjoint (placeA br A cD cD' hD hD' i)) ≫
      (placeA br A cD cD' hD hD' j ≫ (bimMonoidalDagger (F := F)).adjoint (placeA br A cD cD' hD hD' j)) = 0
    rw [placeA_proj, placeA_proj]
    exact br.e_orth i j hij
  e_sum := by
    show (∑ i ∈ @Finset.univ br.I br.fin, placeA br A cD cD' hD hD' i ≫
      (bimMonoidalDagger (F := F)).adjoint (placeA br A cD cD' hD hD' i)) = 𝟙 (unitObj F)
    simp only [placeA_proj]
    exact br.e_sum
  Db_left i := by
    show (λ_ (A (cD i))).inv ≫ (placeA br A cD cD' hD hD' i ≫
      (bimMonoidalDagger (F := F)).adjoint (placeA br A cD cD' hD hD' i)) ▷ A (cD i) ≫ (λ_ (A (cD i))).hom = 𝟙 _
    rw [placeA_proj]
    exact lact_carry (hD i) _ (br.Db_left i)
  Db'_right i := by
    show (ρ_ (A (cD' i))).inv ≫ A (cD' i) ◁ (placeA br A cD cD' hD hD' i ≫
      (bimMonoidalDagger (F := F)).adjoint (placeA br A cD cD' hD hD' i)) ≫ (ρ_ (A (cD' i))).hom = 𝟙 _
    rw [placeA_proj]
    exact ract_carry (hD' i) _ (br.Db'_right i)

end SymPlGH.Decision.Compile.Bal.OddCol
