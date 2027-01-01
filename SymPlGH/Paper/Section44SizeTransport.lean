module

public import SymPlGH.Decision.Compile.Bal.OddCol.NatNames
public import SymPlGH.Decision.Compile.Bal.Univ.BalSymCups

/-!
# The realized sizes of the named objects carried into the balanced data (Section 41.4, (VB2))

A named pair of objects, an object `X` of the graded data in the symmetric ranges of a unit projection and its
partner `X'` in the balanced data with outer letters, read by one word of names: the realization of the widened `X`
and the iterated balanced product `X'` have the same size (`card_natReal_npair`). The proof is the whole-word
isomorphism of the realization, strictified and carried along the realized letters.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-- **A realized word has the size of its iterated balanced product on the realized letters.** -/
theorem card_obj_real_eq {K' : Type u} [Category.{v} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
    [MonoidalPreadditive K'] [MonoidalLinear ℂ K'] {dK : MonoidalDagger K'}
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    (Gk : BimFunctor dK F) (Λ : ℕ → K') {A : ℕ → BimCat F} (vs : ∀ n, Gk.obj (Λ n) ≅ A n) (u : Word ℕ) :
    Fintype.card (Gk.obj (real Λ u)).bim.ι = Fintype.card (real (cLet id A) u).bo.bim.ι :=
  card_eq_of_iso (((Gk.toWord Λ).tau u) ≪≫ swapIso id (A₀ := fun n => Gk.obj (Λ n)) (A₁ := A) vs u)

section Carry

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  (Wc : Bool → natRanges Od) (Oc : Bool → BimCat F) (Ob' : List (natRanges Od))
  (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b)

include Wc cv in
/-- **A named object and its partner in the balanced data have the same realized size** (Section 41.4, (VB2)): the
realization of the widened object is isomorphic to the iterated balanced product of the partner. -/
theorem card_natReal_npair {X : TargetRanges (symDagger (naturalDagger Od.Xs) e.hom)}
    {X' : BalObj (gEA Od G₀ e R D z Gs gc inp Oc Ob')}
    (a : NPair (gV Od e R D Gs gc inp) (fun l => cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob')
      (gcode Od G₀ e R D z Gs gc inp l)) X X') :
    Fintype.card ((natReal Od G₀).obj (widen X)).bim.ι = Fintype.card X'.bo.bim.ι := by
  have hu : real (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob'))
      (wmap (gcode Od G₀ e R D z Gs gc inp) a.w) = widen X :=
    (real_wmap_of (natLetter_gcode Od G₀ e R D z Gs gc inp Wc Ob') a.w).trans
      ((real_widen (gV Od e R D Gs gc inp) a.w).trans (congrArg widen a.h.symm))
  have hv : X' = real (cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob')) (wmap (gcode Od G₀ e R D z Gs gc inp) a.w) :=
    a.h'.trans (real_comp_wmap a.w)
  calc Fintype.card ((natReal Od G₀).obj (widen X)).bim.ι
      = Fintype.card ((natReal Od G₀).obj (real (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob'))
          (wmap (gcode Od G₀ e R D z Gs gc inp) a.w))).bim.ι := by rw [hu]
    _ = Fintype.card (real (cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob'))
          (wmap (gcode Od G₀ e R D z Gs gc inp) a.w)).bo.bim.ι :=
        card_obj_real_eq (natReal Od G₀) _ (natLetterIso Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp Ob') cv) _
    _ = Fintype.card X'.bo.bim.ι := (congrArg (fun Y : BalObj (gEA Od G₀ e R D z Gs gc inp Oc Ob') =>
          Fintype.card Y.bo.bim.ι) hv).symm

end Carry

end SymPlGH.Decision.Compile.Bal.OddCol
