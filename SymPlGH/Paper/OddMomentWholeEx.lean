module

public import SymPlGH.Paper.OddMomentWholeDuals
public import SymPlGH.Paper.OddMomentWholeGlue
public import SymPlGH.Paper.OddMomentSquaresCorners

/-!
# Lemma 43.6: the corners with balanced cups, and `Ex = 1 ⊕ Y⁺ ⊕ Y⁻ Y⁻` for the whole family

Section 43. On each central unit component `c` the wires `Z_P` cut by `c` and their duals with balanced cups
(`wholeStd`, the step *Balanced cups*) are the central letters of the corner (`wholeSetup`). Summed over the
components:

* the unit of the symmetric ranges of the sum is the orthogonal sum of the units of the corners (`unitDecomp`);
* the wire `Ex` of the sum is the orthogonal sum of the unit, the even parts and the products of two odd parts
  (`wholeEx_total`): an isometry of the unit and the inclusions of the pieces, whose ranges sum to `1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres SymPlGH.IdempotentCompletion

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-! ### The corners with balanced cups -/

section Setup

variable (rows : ∀ A : C, d.toComplexDagger.RowState A) (fin : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B))
  (ranges : HasProjectionRanges d.toComplexDagger) (sums : HasOrthSums d) {Γ : Type} (Pc : Γ → C)
  (selfDual : ∀ p, ExactPairing (Pc p) (Pc p)) (hgen : GeneratedByWires d Pc)

/-- **The balanced cups of the corner of `c`** (Section 43, step *Balanced cups*): the pairs balanced for the
functional of the scalars. -/
def wholeStd (c : 𝟙_ C ⟶ 𝟙_ C) [Fact (UnitProj d c)] : StandardPairs (Corner.dagger (d := d) (o := c)) :=
  letI : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B) := fin
  letI : ∀ A B : Corner d c, FiniteDimensional ℂ (A ⟶ B) := Corner.finiteDimensional fin
  balancedStandardPairs (Corner.dagger (d := d) (o := c)) (Corner.rowState rows) corner_ranges
    (corner_has_orth_sums sums) (corner_pair rows fin (exists_pair_of_generated rows ranges sums Pc selfDual hgen))

/-- **The central letters of the corner of a central unit component `c`**: the wires `Z` cut by `c` and their duals
with balanced cups. -/
def wholeSetup {Λ : Type} {Zl : Λ → C} (Z : CentralLetters Zl d) {c : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d c)]
    (hc : CentralUnit d c) :
    PairSetup (Corner.dagger (d := d) (o := c))
      (withDuals (Zl := fun a => cmp c (rangeLetter d (Zl a))) (wholeStd rows fin ranges sums Pc selfDual hgen c)) :=
  genSetup (Corner.rowState rows) (Corner.finiteDimensional fin) (corner_unit_ne hc.ne_zero)
    (fun f hf => hc.corner_scalar f hf)
    (centralWithDuals (cmpLetters c (rangeLetters d Z)) (wholeStd rows fin ranges sums Pc selfDual hgen c))
    (withDualsDuals (cmpLetters c (rangeLetters d Z)) (wholeStd rows fin ranges sums Pc selfDual hgen c))

end Setup

/-! ### The unit as the sum of the units of the corners -/

section Unit

variable {ι : Type} [Fintype ι] {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))]

local notation "dS" => DaggerKaroubi.monoidalDagger (symDagger d (oSum o))

local notation "dK" => DaggerKaroubi.monoidalDagger d

variable (hsep : CornerSep o)

/-- The inclusion of the flattened unit of the corner of `o_κ` into the unit of the sum. -/
def unitιS (κ : ι) :
    flatS o hsep κ (𝟙_ (TargetRanges (Corner.dagger (d := d) (o := o κ)))) ⟶ 𝟙_ (TargetRanges (symDagger d (oSum o))) :=
  symUnretagM (symRange_retag hsep κ) (Y := flatS o hsep κ (𝟙_ _)) (Y' := 𝟙_ _) (flatUnitι (o κ))

/-- **The unit of the sum is the orthogonal sum of the units of the corners.** -/
def unitDecomp (hsum : oSum o = 𝟙 (𝟙_ C)) :
    OrthDecomp dS (𝟙_ (TargetRanges (symDagger d (oSum o)))) _
      (fun j => flatS o hsep (cornerEnum ι j) (𝟙_ (TargetRanges (Corner.dagger (d := d) (o := o (cornerEnum ι j)))))) where
  ι j := unitιS hsep (cornerEnum ι j)
  iso j := by
    apply symRetagM_injective (symRange_retag hsep (cornerEnum ι j))
    exact flatUnitι_π (o := o (cornerEnum ι j))
  orth j k h := by
    apply symRange_hom_ext
    apply DaggerKaroubi.underlying_injective
    change o (cornerEnum ι j) ≫ d.adjoint (o (cornerEnum ι k)) = 0
    rw [(Fact.out : UnitProj d (o (cornerEnum ι k))).sa, hsep.orth (cornerEnum_ne h)]
  total := by
    apply symRange_hom_ext
    change symUnd _ _ (∑ j, (dS).adjoint (unitιS hsep (cornerEnum ι j)) ≫ unitιS hsep (cornerEnum ι j)) = 𝟙 _
    rw [map_sum]
    change ∑ j, (dK).adjoint (unitι (d := d) (o (cornerEnum ι j))) ≫ unitι (o (cornerEnum ι j)) = 𝟙 _
    simp only [unitι_proj]
    rw [Equiv.sum_comp (cornerEnum ι) (fun κ => unitK d (o κ)), ← unitK_sum, ← oSum, hsum]
    rfl

end Unit

/-! ### `Ex = 1 ⊕ Y⁺ ⊕ Y⁻ Y⁻` -/

section Ex

variable {Λ : Type} {Zl : Λ → C} {d' : MonoidalDagger C}

/-- **The pieces of `Ex` of a pair setup sum to `1`.** -/
theorem exι_total {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
    [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dd : MonoidalDagger K} {Zk : Λ → K} (U : PairSetup dd Zk)
    {Ι : Type} [Fintype Ι] (lt : Ι → Λ) (sums : HasOrthSums dd) :
    (DaggerKaroubi.monoidalDagger dd).adjoint (U.exι lt sums none) ≫ U.exι lt sums none +
      ∑ i, (DaggerKaroubi.monoidalDagger dd).adjoint (U.exι lt sums (some (.inl i))) ≫ U.exι lt sums (some (.inl i)) +
      ∑ i, ∑ j, (DaggerKaroubi.monoidalDagger dd).adjoint (U.exι lt sums (some (.inr (i, j)))) ≫
        U.exι lt sums (some (.inr (i, j))) = 𝟙 _ := by
  have e : ∀ k, (DaggerKaroubi.monoidalDagger dd).adjoint (U.exι lt sums k) ≫ U.exι lt sums k =
      (DaggerKaroubi.monoidalDagger dd).adjoint ((U.letterExDecomp lt sums).ι (PairSetup.pieceExEquiv k)) ≫
        (U.letterExDecomp lt sums).ι (PairSetup.pieceExEquiv k) := fun k => by
    simp only [PairSetup.exι, (DaggerKaroubi.monoidalDagger dd).adjoint_comp, adjoint_eqToHom, Category.assoc]
    rw [← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp]
  have h := (U.letterExDecomp lt sums).total
  rw [← Equiv.sum_comp PairSetup.pieceExEquiv] at h
  simp only [← e, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type] at h
  rw [← h, add_assoc]

end Ex


/-! ### `Ex = 1 ⊕ Y⁺ ⊕ Y⁻ Y⁻` for the sum over the corners -/

section WholeEx

variable {ι : Type} [Fintype ι] {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))]

local notation "dS" => DaggerKaroubi.monoidalDagger (symDagger d (oSum o))

variable (hsep : CornerSep o) (sums : HasOrthSums d) {Λ : Type} {Zk : ∀ κ, Λ → Corner d (o κ)}
  (U : ∀ κ, PairSetup (Corner.dagger (d := d) (o := o κ)) (Zk κ)) {Ι : Type} [Fintype Ι] (lt : Ι → Λ)

/-- **The wire `Ex` of the sum is `1 ⊕ Y⁺ ⊕ Y⁻ Y⁻`**: an isometry `u` of the unit into `Ex`, and the inclusions of the
even parts and of the products of two odd parts, whose ranges sum to `1`. -/
theorem wholeEx_total (hsum : oSum o = 𝟙 (𝟙_ C)) :
    ∃ u : 𝟙_ (TargetRanges (symDagger d (oSum o))) ⟶ (wholeSigned hsep sums U lt).D,
      u ≫ (dS).adjoint u = 𝟙 _ ∧
      (dS).adjoint u ≫ u + ∑ i, (dS).adjoint ((wholeSigned hsep sums U lt).posD i) ≫ (wholeSigned hsep sums U lt).posD i +
        ∑ i, ∑ j, (dS).adjoint ((wholeSigned hsep sums U lt).nnD i j) ≫ (wholeSigned hsep sums U lt).nnD i j =
          𝟙 _ := by
  let b := bdMap (unitDecomp hsep hsum)
    (wDec hsep sums fun κ => realizeObj (U κ).Z ((U κ).pieceEx lt none)) (fun j => 𝟙 _)
  have hb : IsUnitary dS b := bdMap_id_unitary _ _
  let w : (wObj hsep sums fun κ => realizeObj (U κ).Z ((U κ).pieceEx lt none)) ⟶ (wholeSigned hsep sums U lt).D :=
    wMap hsep sums fun κ => (U κ).exι lt (corner_has_orth_sums sums) none
  have hw : w ≫ (dS).adjoint w = 𝟙 _ := wMap_isometry (fun κ => (U κ).exι_iso lt (corner_has_orth_sums sums) none)
  have hw' : (dS).adjoint w ≫ w =
      wMap hsep sums (fun κ => (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ))).adjoint
        ((U κ).exι lt (corner_has_orth_sums sums) none) ≫ (U κ).exι lt (corner_has_orth_sums sums) none) := by
    change (dS).adjoint (wMap hsep sums fun κ => (U κ).exι lt (corner_has_orth_sums sums) none) ≫
      wMap hsep sums (fun κ => (U κ).exι lt (corner_has_orth_sums sums) none) = _
    rw [wMap_adjoint, wMap_comp]
  refine ⟨b ≫ w, ?_, ?_⟩
  · rw [(dS).adjoint_comp, Category.assoc, ← Category.assoc w, hw, Category.id_comp]
    exact hb.1
  · have h1 : (dS).adjoint (b ≫ w) ≫ (b ≫ w) =
        wMap hsep sums (fun κ => (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ))).adjoint
          ((U κ).exι lt (corner_has_orth_sums sums) none) ≫ (U κ).exι lt (corner_has_orth_sums sums) none) := by
      calc (dS).adjoint (b ≫ w) ≫ (b ≫ w) = (dS).adjoint w ≫ ((dS).adjoint b ≫ b) ≫ w := by
            rw [(dS).adjoint_comp]; simp only [Category.assoc]
        _ = (dS).adjoint w ≫ w := by rw [hb.2, Category.id_comp]
        _ = _ := hw'
    have h2 : ∀ i, (dS).adjoint ((wholeSigned hsep sums U lt).posD i) ≫ (wholeSigned hsep sums U lt).posD i =
        wMap hsep sums (fun κ => (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ))).adjoint
          ((U κ).exι lt (corner_has_orth_sums sums) (some (.inl i))) ≫
            (U κ).exι lt (corner_has_orth_sums sums) (some (.inl i))) := fun i => by
      change (dS).adjoint (wMap hsep sums fun κ => (U κ).exι lt (corner_has_orth_sums sums) (some (.inl i))) ≫
        wMap hsep sums (fun κ => (U κ).exι lt (corner_has_orth_sums sums) (some (.inl i))) = _
      rw [wMap_adjoint, wMap_comp]
    have h3 : ∀ i j, (dS).adjoint ((wholeSigned hsep sums U lt).nnD i j) ≫ (wholeSigned hsep sums U lt).nnD i j =
        wMap hsep sums (fun κ => (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ))).adjoint
          ((U κ).exι lt (corner_has_orth_sums sums) (some (.inr (i, j)))) ≫
            (U κ).exι lt (corner_has_orth_sums sums) (some (.inr (i, j)))) := fun i j => by
      change (dS).adjoint (bdMap _ _ _) ≫ bdMap _ _ _ = _
      rw [bdMap_adjoint, bdMap_comp]
      rfl
    rw [h1]
    simp only [h2, h3]
    have hT := wMap_eq_id (hsep := hsep) (sums := sums) (fun κ => exι_total (U κ) lt (corner_has_orth_sums sums))
    rw [wMap_add, wMap_add, wMap_sum] at hT
    simp only [wMap_sum] at hT
    exact hT

end WholeEx

end SymPlGH.Paper.OddMoment
