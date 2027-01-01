module

public import SymPlGH.Decision.Spaces.Pair.Letter
public import SymPlGH.Tensor.Symmetry.Generation

/-!
# The exchangeable wire `Ex = 1 ⊕ Y⁺ ⊕ Y⁻ Y⁻` of Lemma 43.6

In the ranges of central words (which satisfy the hypotheses of Theorem 13.32), each central letter `a` is the
orthogonal sum of its even part `pos a` (the range of the plus projection) and its odd part `neg a` (the range of
the parity projection). For a family of letters `lt : Γ → Λ` (in Lemma 43.6 the wires `Z_P` and their duals) put
`Y = ⊕_g lt g`; its even part is `Y⁺ = ⊕_g pos (lt g)` and its odd part `Y⁻ = ⊕_g neg (lt g)`, so
`Y⁻ Y⁻ = ⊕_{g, g'} neg (lt g) neg (lt g')`. The wire `Ex = 1 ⊕ Y⁺ ⊕ Y⁻ Y⁻` is the orthogonal sum of the pieces
`1`, `pos (lt g)` and `neg (lt g) neg (lt g')` (`pieceEx`), each of parity zero, hence with cups exchanged by the
symmetry (`exists_pieceExPair`). Realized in the self-adjoint ranges of the target and summed there, they give the
wire `Ex` and its dual `Ex^∨` (`letterEx`), central letters with the summed half-braidings (`pairLettersEx`), and
conjugate cups (`letterEx_conjugateCups`) exchanged by the half-braiding (`letterEx_exchanged`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Spaces.Pair

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {Zl : Λ → C} {d : MonoidalDagger C}

namespace PairSetup

variable (U : PairSetup d Zl)

/-- **The pieces of `Ex = 1 ⊕ Y⁺ ⊕ Y⁻ Y⁻`**: the unit, the even parts of the letters and the products of two odd
parts. -/
def pieceEx {Γ : Type} (lt : Γ → Λ) : Option (Γ ⊕ (Γ × Γ)) → CentralRanges U.Z
  | none => 𝟙_ (CentralRanges U.Z)
  | some k => U.piece lt k

/-- **The pieces of `Ex` have cups exchanged by the symmetry.** -/
theorem exists_pieceExPair {Γ : Type} (lt : Γ → Λ) (k : Option (Γ ⊕ (Γ × Γ))) :
    ∃ P : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger U.Z)) (U.pieceEx lt k),
      P.r ≫ (β_ P.dual (U.pieceEx lt k)).hom = P.s := by
  let _ : RightRigidCategory (CentralRanges U.Z) := U.rigid
  rcases k with _ | k
  · obtain ⟨P, -, hP⟩ := exists_exchanged_of_parity_zero' U.setting (SymmetricSetting.parity_unit U.setting)
    exact ⟨P, hP⟩
  · obtain ⟨P, -, hP⟩ := U.exists_piecePair lt k
    exact ⟨P, hP⟩

/-- The exchanged pairs of the pieces. -/
def pieceExPair {Γ : Type} (lt : Γ → Λ) (k : Option (Γ ⊕ (Γ × Γ))) :
    ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger U.Z)) (U.pieceEx lt k) :=
  (U.exists_pieceExPair lt k).choose

theorem pieceExPair_exchanged {Γ : Type} (lt : Γ → Λ) (k : Option (Γ ⊕ (Γ × Γ))) :
    (U.pieceExPair lt k).r ≫ (β_ (U.pieceExPair lt k).dual (U.pieceEx lt k)).hom = (U.pieceExPair lt k).s :=
  (U.exists_pieceExPair lt k).choose_spec

variable {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums d)

/-- The enumeration of the pieces of `Ex`. -/
def pieceExEquiv : Option (Γ ⊕ (Γ × Γ)) ≃ Fin (Fintype.card (Option (Γ ⊕ (Γ × Γ)))) := Fintype.equivFin _

/-- The realized pieces of `Ex`. -/
def summandEx (k : Fin (Fintype.card (Option (Γ ⊕ (Γ × Γ))))) : TargetRanges d :=
  realizeObj U.Z (U.pieceEx lt ((pieceExEquiv (Γ := Γ)).symm k))

/-- The realized pieces of `Ex^∨`. -/
def summandExBar (k : Fin (Fintype.card (Option (Γ ⊕ (Γ × Γ))))) : TargetRanges d :=
  realizeObj U.Z (U.pieceExPair lt ((pieceExEquiv (Γ := Γ)).symm k)).dual

include sums in
theorem exists_letterExSum : ∃ S : TargetRanges d,
    Nonempty (OrthDecomp (DaggerKaroubi.monoidalDagger d) S _ (U.summandEx lt)) :=
  range_has_orth_sums sums _ _

include sums in
theorem exists_letterExBarSum : ∃ S : TargetRanges d,
    Nonempty (OrthDecomp (DaggerKaroubi.monoidalDagger d) S _ (U.summandExBar lt)) :=
  range_has_orth_sums sums _ _

/-- **The wire `Ex` and its dual `Ex^∨`.** -/
def letterEx : Bool → TargetRanges d
  | true => (U.exists_letterExSum lt sums).choose
  | false => (U.exists_letterExBarSum lt sums).choose

/-- The decomposition of `Ex` into its pieces. -/
def letterExDecomp : OrthDecomp (DaggerKaroubi.monoidalDagger d) (U.letterEx lt sums true) _ (U.summandEx lt) :=
  (U.exists_letterExSum lt sums).choose_spec.some

/-- The decomposition of `Ex^∨` into its pieces. -/
def letterExBarDecomp : OrthDecomp (DaggerKaroubi.monoidalDagger d) (U.letterEx lt sums false) _
    (U.summandExBar lt) :=
  (U.exists_letterExBarSum lt sums).choose_spec.some

/-- The half-braidings of `Ex` and `Ex^∨`: the passages of the wires `Z`, summed over the pieces. -/
def letterExHb : ∀ b, HalfBraiding (DaggerKaroubi.monoidalDagger d) (U.letterEx lt sums b)
  | true => HalfBraiding.ofDecomp (U.letterExDecomp lt sums)
      (fun k => rangeHalfBraiding (U.pieceEx lt ((pieceExEquiv (Γ := Γ)).symm k)))
  | false => HalfBraiding.ofDecomp (U.letterExBarDecomp lt sums)
      (fun k => rangeHalfBraiding (U.pieceExPair lt ((pieceExEquiv (Γ := Γ)).symm k)).dual)

theorem letterExHb_symm : ∀ a b : Bool,
    (U.letterExHb lt sums a).hb (U.letterEx lt sums b) ≫ (U.letterExHb lt sums b).hb (U.letterEx lt sums a) =
      𝟙 _
  | true, true => ofDecomp_symm _ _ _ _ fun _ _ => realize_symm _ _
  | true, false => ofDecomp_symm _ _ _ _ fun _ _ => realize_symm _ _
  | false, true => ofDecomp_symm _ _ _ _ fun _ _ => realize_symm _ _
  | false, false => ofDecomp_symm _ _ _ _ fun _ _ => realize_symm _ _

/-- **`Ex` and `Ex^∨` are central letters** in the self-adjoint ranges of the target: their exchanges are
involutions and satisfy the relation of three wires. -/
def pairLettersEx : CentralLetters (U.letterEx lt sums) (DaggerKaroubi.monoidalDagger d) where
  hb b := (U.letterExHb lt sums b).hb
  natural b _ _ f := (U.letterExHb lt sums b).natural f
  tensor b Y Y' := (U.letterExHb lt sums b).tensor Y Y'
  unit b := (U.letterExHb lt sums b).unit
  unitary b Y := (U.letterExHb lt sums b).unitary Y
  unitary' b Y := (U.letterExHb lt sums b).unitary' Y
  symm a b := U.letterExHb_symm lt sums a b

/-- **The conjugate pair of `Ex`**: the direct sum of the realized exchanged pairs of the pieces. -/
def letterExPair : ConjugatePair (DaggerKaroubi.monoidalDagger d) (U.letterEx lt sums true) :=
  ConjugatePair.directSum (fun k => realizePair (U.pieceExPair lt ((pieceExEquiv (Γ := Γ)).symm k)))
    (U.letterExDecomp lt sums) (U.letterExBarDecomp lt sums)

theorem letterExPair_dual : (U.letterExPair lt sums).dual = U.letterEx lt sums false := rfl

/-- The cups of `Ex` are exchanged by the half-braiding of `Ex^∨`. -/
theorem letterExPair_exchanged :
    (U.letterExPair lt sums).r ≫ (U.letterExHb lt sums false).hb (U.letterEx lt sums true) =
      (U.letterExPair lt sums).s := by
  change ConjugatePair.sumR _ _ _ ≫ (U.letterExHb lt sums false).hb (U.letterEx lt sums true) =
    ConjugatePair.sumS _ _ _
  simp only [ConjugatePair.sumR, ConjugatePair.sumS, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tensorHom_def', Category.assoc, Category.assoc]
  change _ ≫ _ ≫ ((U.letterExBarDecomp lt sums).ι k ▷ _ ≫
    (HalfBraiding.ofDecomp (U.letterExBarDecomp lt sums) _).hb _) = _
  have hr := ofDecomp_restrict (U.letterExBarDecomp lt sums)
    (fun k => rangeHalfBraiding (U.pieceExPair lt ((pieceExEquiv (Γ := Γ)).symm k)).dual) k
    (U.letterEx lt sums true)
  have hn := (rangeHalfBraiding (U.pieceExPair lt ((pieceExEquiv (Γ := Γ)).symm k)).dual).natural
    ((U.letterExDecomp lt sums).ι k)
  have he := realize_exchanged _ (U.pieceExPair_exchanged lt ((pieceExEquiv (Γ := Γ)).symm k))
  erw [hr, ← Category.assoc (_ ◁ _), hn, ← Category.assoc, ← Category.assoc, he, Category.assoc,
    ← tensorHom_def]
  rfl

/-- **Both zigzag identities** for the cups of `Ex`. -/
theorem letterEx_conjugateCups :
    ConjugateCups (TargetRanges d) (DaggerKaroubi.monoidalDagger d) (U.letterEx lt sums)
      (U.letterExPair lt sums).r (U.letterExPair lt sums).s := by
  refine ⟨?_, ?_⟩
  · have z := (U.letterExPair lt sums).zag
    erw [reassoc_of% z]; exact (Iso.inv_hom_id_assoc _ _).trans (Iso.inv_hom_id _)
  · have z := (U.letterExPair lt sums).dualPair.zag
    erw [reassoc_of% z]; exact (Iso.inv_hom_id_assoc _ _).trans (Iso.inv_hom_id _)

/-- **The exchange carries one cup of `Ex` to the other.** -/
theorem letterEx_exchanged :
    (U.letterExPair lt sums).s ≫ (U.pairLettersEx lt sums).hb true (U.letterEx lt sums false) =
      (U.letterExPair lt sums).r := by
  have e := U.letterExPair_exchanged lt sums
  have hs := U.letterExHb_symm lt sums false true
  refine (congrArg (· ≫ (U.letterExHb lt sums true).hb (U.letterEx lt sums false)) e.symm).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg _ hs).trans (Category.comp_id _))

end PairSetup

end SymPlGH.Decision.Spaces.Pair
