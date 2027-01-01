module

public import SymPlGH.Decision.Spaces.Pair.Pieces
public import SymPlGH.Decision.Spaces.Pair.TargetSums
public import SymPlGH.Decision.Spaces.Fibres.Statement

/-!
# The symmetric letter `D` of the pair criterion

Lemma 43.6, the pair criterion: `T` is the sum of the `Z_P` and their conjugates; by Theorem 13.32 it splits
into signs multiplying on products, and `L = T⁻`, `D = 1 ⊕ T⁺ ⊕ L L`.

In the ranges of central words (which satisfy the hypotheses of Theorem 13.32), each central
letter `a` splits into its positive part `pos a` (range of the plus projection) and its
negative part `neg a` (range of the parity projection), with isometric inclusions
(`rangeOfProj`). The positive parts and the products of two negative parts carry cups
exchanged by the symmetry (`Signs`). Realized in the self-adjoint ranges of the target and
summed there, they give the letter `D` (sum of the realized positive parts of the chosen
letters and of the products of two negative parts) and its conjugate `D̄` (sum of the
realized right duals, `piecePair_dual`), with summed half-braidings (central letters,
`pairLetters`) and the direct sum of the realized exchanged pairs (`pairCups`, exchanged by
the half-braiding).
The unit summand of the text is not needed for the remainder decompositions.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Fibres

universe u v

section RangeOfProj

attribute [local instance] karoubiLinear

variable {S : Type u} [Category.{v} S] [Preadditive S] [Linear ℂ S] (D : ComplexDagger S)

/-- The range of a self-adjoint idempotent of a self-adjoint range. -/
def rangeOfProj {X : DaggerKaroubi D} (q : X ⟶ X) (hq : q ≫ q = q) (hqs : (DaggerKaroubi.dagger D).adjoint q = q) :
    DaggerKaroubi D :=
  ⟨⟨X.obj.X, q.hom.f, congrArg (fun k : X ⟶ X => k.hom.f) hq⟩,
    (congrArg (fun k : X ⟶ X => k.hom.f) hqs : D.adjoint q.hom.f = q.hom.f)⟩

/-- Its isometric inclusion. -/
def rangeOfProjι {X : DaggerKaroubi D} (q : X ⟶ X) (hq : q ≫ q = q)
    (hqs : (DaggerKaroubi.dagger D).adjoint q = q) : rangeOfProj D q hq hqs ⟶ X :=
  ObjectProperty.homMk ⟨q.hom.f, by
    change q.hom.f ≫ q.hom.f ≫ X.obj.p = q.hom.f
    rw [Karoubi.comp_p]; exact congrArg (fun k : X ⟶ X => k.hom.f) hq⟩

/-- The inclusion of the range of a self-adjoint idempotent is an isometry. -/
theorem rangeOfProjι_iso {X : DaggerKaroubi D} (q : X ⟶ X) (hq : q ≫ q = q)
    (hqs : (DaggerKaroubi.dagger D).adjoint q = q) :
    rangeOfProjι D q hq hqs ≫ (DaggerKaroubi.dagger D).adjoint (rangeOfProjι D q hq hqs) = 𝟙 _ := by
  apply ObjectProperty.hom_ext; apply Karoubi.hom_ext
  change q.hom.f ≫ D.adjoint q.hom.f = q.hom.f
  have hs : D.adjoint q.hom.f = q.hom.f := congrArg (fun k : X ⟶ X => k.hom.f) hqs
  rw [hs]
  exact congrArg (fun k : X ⟶ X => k.hom.f) hq

/-- The inclusion of the range of a self-adjoint idempotent has range projection that idempotent. -/
theorem rangeOfProjι_proj {X : DaggerKaroubi D} (q : X ⟶ X) (hq : q ≫ q = q)
    (hqs : (DaggerKaroubi.dagger D).adjoint q = q) :
    (DaggerKaroubi.dagger D).adjoint (rangeOfProjι D q hq hqs) ≫ rangeOfProjι D q hq hqs = q := by
  apply ObjectProperty.hom_ext; apply Karoubi.hom_ext
  change D.adjoint q.hom.f ≫ q.hom.f = q.hom.f
  have hs : D.adjoint q.hom.f = q.hom.f := congrArg (fun k : X ⟶ X => k.hom.f) hqs
  rw [hs]
  exact congrArg (fun k : X ⟶ X => k.hom.f) hq

end RangeOfProj

section Letter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {Zl : Λ → C} {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric

variable (d) in
/-- **The data of the central letters** of the pair criterion: half-braidings, conjugates,
faithful positive functionals, finite dimension, and scalar central endomorphisms of the
unit. -/
structure PairSetup (Zl : Λ → C) where
  Z : CentralLetters Zl d
  Q : CentralDuals Z
  rows : ∀ X : C, d.toComplexDagger.RowState X
  fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)
  ne : 𝟙 (𝟙_ C) ≠ 0
  hcu : ∀ f : 𝟙_ C ⟶ 𝟙_ C, IsCentral Z (U := .empty) (W := .empty) f → ∃ c : ℂ, f = c • 𝟙 _

namespace PairSetup

variable (U : PairSetup d Zl)

/-- The right duals of the ranges of central words. -/
@[instance_reducible]
def rigid : RightRigidCategory (CentralRanges U.Z) :=
  letI := centralRigid U.Q
  daggerKaroubiRigid (centralDagger U.Z) (centralRowState U.Z U.rows)
    (central_finiteDimensional U.fin)

/-- **The hypotheses of Theorem 13.32** on the ranges of central words. -/
def setting : SymmetricSetting (DaggerKaroubi.monoidalDagger (centralDagger U.Z)) :=
  letI := centralRigid U.Q
  rangeSetting (centralDagger U.Z) (centralRowState U.Z U.rows) (central_finiteDimensional U.fin)
    central_braiding_unitary (central_unit_scalarSimple U.ne U.hcu)

/-- The range of the identity of a central letter. -/
def letterObj (a : Λ) : CentralRanges U.Z :=
  ⟨⟨(⟨.letter a⟩ : CentralWords U.Z), 𝟙 _, Category.id_comp _⟩, (centralDagger U.Z).adjoint_id _⟩

end PairSetup

namespace PairSetup

variable (U : PairSetup d Zl)

/-- The positive part of a central letter. -/
def posObj (a : Λ) : CentralRanges U.Z :=
  letI := U.rigid
  rangeOfProj _ (U.setting.plus (U.letterObj a)) (U.setting.plus_idem _) (U.setting.plus_adjoint _)

/-- The negative part of a central letter. -/
def negObj (a : Λ) : CentralRanges U.Z :=
  letI := U.rigid
  rangeOfProj _ (U.setting.parity (U.letterObj a)) (U.setting.parity_idem _)
    (U.setting.parity_adjoint _)

/-- The positive objects have parity zero. -/
theorem parity_posObj (a : Λ) :
    letI := U.rigid
    U.setting.parity (U.posObj a) = 0 := by
  let _ : RightRigidCategory (CentralRanges U.Z) := U.rigid
  exact parity_range_plus U.setting _ (rangeOfProjι_iso _ _ _ _) (rangeOfProjι_proj _ _ _ _)

/-- The negative objects have no positive part. -/
theorem plus_negObj (a : Λ) :
    letI := U.rigid
    U.setting.plus (U.negObj a) = 0 := by
  let _ : RightRigidCategory (CentralRanges U.Z) := U.rigid
  exact plus_range_parity U.setting _ (rangeOfProjι_iso _ _ _ _) (rangeOfProjι_proj _ _ _ _)

/-- The summands of `D`: positive parts of chosen letters and products of two negative parts. -/
def piece {Γ : Type} (lt : Γ → Λ) : Γ ⊕ (Γ × Γ) → CentralRanges U.Z
  | .inl g => U.posObj (lt g)
  | .inr (g, g') => U.negObj (lt g) ⊗ U.negObj (lt g')

/-- The right duals of the summands of `D`, of a product in the reversed order. -/
def pieceDual {Γ : Type} (lt : Γ → Λ) (k : Γ ⊕ (Γ × Γ)) : CentralRanges U.Z :=
  letI := U.rigid
  match k with
  | .inl g => (U.posObj (lt g))ᘁ
  | .inr (g, g') => (U.negObj (lt g'))ᘁ ⊗ (U.negObj (lt g))ᘁ

/-- **The summands of `D` have cups exchanged by the symmetry**, with their right duals as conjugates. -/
theorem exists_piecePair {Γ : Type} (lt : Γ → Λ) (k : Γ ⊕ (Γ × Γ)) :
    ∃ P : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger U.Z)) (U.piece lt k),
      P.dual = U.pieceDual lt k ∧ P.r ≫ (β_ P.dual (U.piece lt k)).hom = P.s := by
  let _ : RightRigidCategory (CentralRanges U.Z) := U.rigid
  rcases k with g | ⟨g, g'⟩
  · exact exists_exchanged_of_parity_zero' U.setting (U.parity_posObj (lt g))
  · exact exists_exchanged_minus_tensor' U.setting (U.plus_negObj (lt g)) (U.plus_negObj (lt g'))

/-- The exchanged pairs of the summands. -/
def piecePair {Γ : Type} (lt : Γ → Λ) (k : Γ ⊕ (Γ × Γ)) :
    ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger U.Z)) (U.piece lt k) :=
  (U.exists_piecePair lt k).choose

/-- **The conjugate of a summand is its right dual.** -/
theorem piecePair_dual {Γ : Type} (lt : Γ → Λ) (k : Γ ⊕ (Γ × Γ)) :
    (U.piecePair lt k).dual = U.pieceDual lt k :=
  (U.exists_piecePair lt k).choose_spec.1

/-- The cups of every piece pair are exchanged by the braiding. -/
theorem piecePair_exchanged {Γ : Type} (lt : Γ → Λ) (k : Γ ⊕ (Γ × Γ)) :
    (U.piecePair lt k).r ≫ (β_ (U.piecePair lt k).dual (U.piece lt k)).hom = (U.piecePair lt k).s :=
  (U.exists_piecePair lt k).choose_spec.2

end PairSetup

/-- The realization of a conjugate pair of ranges of central words. -/
def realizePair {Z : CentralLetters Zl d} {X : CentralRanges Z}
    (P : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger Z)) X) :
    ConjugatePair (DaggerKaroubi.monoidalDagger d) (realizeObj Z X) where
  dual := realizeObj Z P.dual
  s := realize P.s
  r := realize P.r
  zig := congrArg realize P.zig
  zag := congrArg realize P.zag

/-- The realized half-braidings of two central ranges are inverse. -/
theorem realize_symm {Z : CentralLetters Zl d} (X Y : CentralRanges Z) :
    (rangeHalfBraiding X).hb (realizeObj Z Y) ≫ (rangeHalfBraiding Y).hb (realizeObj Z X) = 𝟙 _ := by
  rw [← realize_braiding, ← realize_braiding]
  exact (realize_comp _ _).symm.trans ((congrArg realize (SymmetricCategory.symmetry X Y)).trans
    (realize_id _))

/-- A pair whose cups are exchanged by the braiding realizes to a pair with exchanged cups. -/
theorem realize_exchanged {Z : CentralLetters Zl d} {X : CentralRanges Z}
    (P : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger Z)) X)
    (h : P.r ≫ (β_ P.dual X).hom = P.s) :
    (realizePair P).r ≫ (rangeHalfBraiding P.dual).hb (realizeObj Z X) = (realizePair P).s :=
  congrArg realize h

/-- Half-braidings of decompositions whose summands have inverse half-braidings are inverse. -/
theorem ofDecomp_symm {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K]
    [Linear ℂ K] [MonoidalPreadditive K] [MonoidalLinear ℂ K] {e : MonoidalDagger K}
    {X Y : K} {n m : ℕ} {A : Fin n → K} {B : Fin m → K} (OX : OrthDecomp e X n A)
    (OY : OrthDecomp e Y m B) (hA : ∀ j, HalfBraiding e (A j)) (hB : ∀ k, HalfBraiding e (B k))
    (s : ∀ j k, (hA j).hb (B k) ≫ (hB k).hb (A j) = 𝟙 _) :
    (HalfBraiding.ofDecomp OX hA).hb Y ≫ (HalfBraiding.ofDecomp OY hB).hb X = 𝟙 _ :=
  ofDecomp_symm_left OX hA (HalfBraiding.ofDecomp OY hB) fun j =>
    ofDecomp_symm_right OY hB (hA j) fun k => s j k

namespace PairSetup

variable (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums d)

/-- The enumeration of the summands of `D`. -/
def pieceEquiv : Γ ⊕ (Γ × Γ) ≃ Fin (Fintype.card (Γ ⊕ (Γ × Γ))) := Fintype.equivFin _

/-- The realized summands of `D`. -/
def summand (k : Fin (Fintype.card (Γ ⊕ (Γ × Γ)))) : TargetRanges d :=
  realizeObj U.Z (U.piece lt ((pieceEquiv (Γ := Γ)).symm k))

/-- The realized summands of `D̄`. -/
def summandBar (k : Fin (Fintype.card (Γ ⊕ (Γ × Γ)))) : TargetRanges d :=
  realizeObj U.Z (U.piecePair lt ((pieceEquiv (Γ := Γ)).symm k)).dual

include sums in
/-- The summands of the letter have an orthogonal decomposition of some range. -/
theorem exists_letterSum : ∃ S : TargetRanges d,
    Nonempty (OrthDecomp (DaggerKaroubi.monoidalDagger d) S _ (U.summand lt)) :=
  range_has_orth_sums sums _ _

include sums in
/-- The summands of the barred letter have an orthogonal decomposition of some range. -/
theorem exists_letterBarSum : ∃ S : TargetRanges d,
    Nonempty (OrthDecomp (DaggerKaroubi.monoidalDagger d) S _ (U.summandBar lt)) :=
  range_has_orth_sums sums _ _

/-- The letter `D` and its conjugate `D̄`. -/
def letter : Bool → TargetRanges d
  | true => (U.exists_letterSum lt sums).choose
  | false => (U.exists_letterBarSum lt sums).choose

/-- The decomposition of `D` into its summands. -/
def letterDecomp : OrthDecomp (DaggerKaroubi.monoidalDagger d) (U.letter lt sums true) _
    (U.summand lt) :=
  (U.exists_letterSum lt sums).choose_spec.some

/-- The decomposition of `D̄` into its summands. -/
def letterBarDecomp : OrthDecomp (DaggerKaroubi.monoidalDagger d) (U.letter lt sums false) _
    (U.summandBar lt) :=
  (U.exists_letterBarSum lt sums).choose_spec.some

/-- The half-braidings of `D` and `D̄`. -/
def letterHb : ∀ b, HalfBraiding (DaggerKaroubi.monoidalDagger d) (U.letter lt sums b)
  | true => HalfBraiding.ofDecomp (U.letterDecomp lt sums)
      (fun k => rangeHalfBraiding (U.piece lt ((pieceEquiv (Γ := Γ)).symm k)))
  | false => HalfBraiding.ofDecomp (U.letterBarDecomp lt sums)
      (fun k => rangeHalfBraiding (U.piecePair lt ((pieceEquiv (Γ := Γ)).symm k)).dual)

/-- The half-braidings of the two letters are inverse. -/
theorem letterHb_symm : ∀ a b : Bool,
    (U.letterHb lt sums a).hb (U.letter lt sums b) ≫ (U.letterHb lt sums b).hb (U.letter lt sums a) =
      𝟙 _
  | true, true => ofDecomp_symm _ _ _ _ fun _ _ => realize_symm _ _
  | true, false => ofDecomp_symm _ _ _ _ fun _ _ => realize_symm _ _
  | false, true => ofDecomp_symm _ _ _ _ fun _ _ => realize_symm _ _
  | false, false => ofDecomp_symm _ _ _ _ fun _ _ => realize_symm _ _

/-- **`D` and `D̄` are central letters** in the self-adjoint ranges of the target. -/
def pairLetters : CentralLetters (U.letter lt sums) (DaggerKaroubi.monoidalDagger d) where
  hb b := (U.letterHb lt sums b).hb
  natural b _ _ f := (U.letterHb lt sums b).natural f
  tensor b Y Y' := (U.letterHb lt sums b).tensor Y Y'
  unit b := (U.letterHb lt sums b).unit
  unitary b Y := (U.letterHb lt sums b).unitary Y
  unitary' b Y := (U.letterHb lt sums b).unitary' Y
  symm a b := U.letterHb_symm lt sums a b

end PairSetup

namespace PairSetup

variable (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums d)

/-- **The conjugate pair of `D`**: the direct sum of the realized exchanged pairs. -/
def letterPair : ConjugatePair (DaggerKaroubi.monoidalDagger d) (U.letter lt sums true) :=
  ConjugatePair.directSum (fun k => realizePair (U.piecePair lt ((pieceEquiv (Γ := Γ)).symm k)))
    (U.letterDecomp lt sums) (U.letterBarDecomp lt sums)

/-- The cups of `D` are exchanged by the half-braiding of `D̄`. -/
theorem letterPair_exchanged :
    (U.letterPair lt sums).r ≫ (U.letterHb lt sums false).hb (U.letter lt sums true) =
      (U.letterPair lt sums).s := by
  change ConjugatePair.sumR _ _ _ ≫ (U.letterHb lt sums false).hb (U.letter lt sums true) =
    ConjugatePair.sumS _ _ _
  simp only [ConjugatePair.sumR, ConjugatePair.sumS, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tensorHom_def', Category.assoc, Category.assoc]
  change _ ≫ _ ≫ ((U.letterBarDecomp lt sums).ι k ▷ _ ≫
    (HalfBraiding.ofDecomp (U.letterBarDecomp lt sums) _).hb _) = _
  have hr := ofDecomp_restrict (U.letterBarDecomp lt sums)
    (fun k => rangeHalfBraiding (U.piecePair lt ((pieceEquiv (Γ := Γ)).symm k)).dual) k
    (U.letter lt sums true)
  have hn := (rangeHalfBraiding (U.piecePair lt ((pieceEquiv (Γ := Γ)).symm k)).dual).natural
    ((U.letterDecomp lt sums).ι k)
  have he := realize_exchanged _ (U.piecePair_exchanged lt ((pieceEquiv (Γ := Γ)).symm k))
  erw [hr, ← Category.assoc (_ ◁ _), hn, ← Category.assoc, ← Category.assoc, he, Category.assoc,
    ← tensorHom_def]
  rfl

end PairSetup

namespace PairSetup

variable (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums d)

/-- **Both snake equations** for the cups of `D`. -/
theorem letter_conjugateCups :
    ConjugateCups (TargetRanges d) (DaggerKaroubi.monoidalDagger d) (U.letter lt sums)
      (U.letterPair lt sums).r (U.letterPair lt sums).s := by
  refine ⟨?_, ?_⟩
  · have z := (U.letterPair lt sums).zag
    erw [reassoc_of% z]; exact (Iso.inv_hom_id_assoc _ _).trans (Iso.inv_hom_id _)
  · have z := (U.letterPair lt sums).dualPair.zag
    erw [reassoc_of% z]; exact (Iso.inv_hom_id_assoc _ _).trans (Iso.inv_hom_id _)

/-- **The cups of `D` are exchanged** by the half-braiding of `D`. -/
theorem letter_exchanged :
    (U.letterPair lt sums).s ≫ (U.pairLetters lt sums).hb true (U.letter lt sums false) =
      (U.letterPair lt sums).r := by
  have e := U.letterPair_exchanged lt sums
  have hs := U.letterHb_symm lt sums false true
  refine (congrArg (· ≫ (U.letterHb lt sums true).hb (U.letter lt sums false)) e.symm).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg _ hs).trans (Category.comp_id _))

end PairSetup

end Letter

end SymPlGH.Decision.Spaces.Pair
