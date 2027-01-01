module

public import SymPlGH.Paper.OddMomentWholePrinted
public import SymPlGH.Decision.Compile.Bal.CornerShape
public import SymPlGH.Literature.CompactOpeningMatrixRowState

/-!
# Lemma 43.6 for a family of maps between strings of wires

In Section 43 a wire is a finite-dimensional Hilbert space with two commuting actions of the numbering algebra, a
string is their tensor product balanced over it, and a map between strings is a linear map commuting with the two
outer actions. A family of maps between strings is therefore a category with a faithful linear functor into the
bimodules over the numbering algebra that respects composition, juxtaposition and adjoints (`BimFunctor`). Such a
family has finite-dimensional spaces of maps (`realizedFin`), the trace of matrices as a faithful positive
functional on each wire (`realizedRows`), and the number of coordinates of a wire, times that of the empty string,
bounds its vectors and is submultiplicative (`realizedSize`, `realizedSize_tensor`, `finrank_unit_le_realizedSize`).
So Lemma 43.6 holds for every such family with no hypothesis beyond those of the print (`lemma_43_6_strings`).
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
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The matrix of a map of the family. -/
def realizedRead (G : BimFunctor d F) (X Y : C) : (X ⟶ Y) →ₗ[ℂ] Matrix (G.obj Y).bim.ι (G.obj X).bim.ι ℂ :=
  (matLinear (G.obj X) (G.obj Y)).comp G.map

theorem realizedRead_injective (G : BimFunctor d F) (X Y : C) : Function.Injective (realizedRead G X Y) :=
  fun _ _ h => G.injective (mat_injective (M := G.obj X) (N := G.obj Y) h)

/-- **The maps of a family between two strings form a finite-dimensional space.** -/
theorem realizedFin (G : BimFunctor d F) (X Y : C) : FiniteDimensional ℂ (X ⟶ Y) :=
  Module.Finite.of_injective (realizedRead G X Y) (realizedRead_injective G X Y)

/-- **The trace of matrices is a faithful positive functional on each wire of the family.** -/
def realizedRows (G : BimFunctor d F) (X : C) : d.toComplexDagger.RowState X :=
  RowState.ofMatrixRead (d := d.toComplexDagger) (fun Y => (G.obj Y).bim.ι) (realizedRead G) X
    (realizedRead_injective G X)
    (fun f g => by
      change mat (G.map (f ≫ g)) = mat (G.map g) * mat (G.map f)
      rw [G.map_comp, mat_comp])
    (fun f => by
      change mat (G.map (d.adjoint f)) = (mat (G.map f))ᴴ
      rw [G.map_adjoint, mat_adj])

/-- **The size of a wire**: its number of coordinates, times that of the empty string. -/
def realizedSize (G : BimFunctor d F) (X : C) : ℕ :=
  Fintype.card (G.obj X).bim.ι * Fintype.card (G.obj (𝟙_ C)).bim.ι

theorem realizedSize_tensor (G : BimFunctor d F) (X Y : C) :
    realizedSize G (X ⊗ Y) ≤ realizedSize G X * realizedSize G Y := by
  unfold realizedSize
  have h : Fintype.card (G.obj (X ⊗ Y)).bim.ι ≤
      Fintype.card (G.obj X).bim.ι * Fintype.card (G.obj Y).bim.ι := by
    rw [← Decision.Compile.Bal.card_eq_of_iso (G.μ X Y)]
    exact Decision.Compile.Bal.card_tensor_le _ _
  set a := Fintype.card (G.obj X).bim.ι
  set b := Fintype.card (G.obj Y).bim.ι
  set c := Fintype.card (G.obj (𝟙_ C)).bim.ι
  calc Fintype.card (G.obj (X ⊗ Y)).bim.ι * c ≤ a * b * c := Nat.mul_le_mul_right _ h
    _ ≤ a * c * (b * c) := by
        rcases Nat.eq_zero_or_pos c with hc | hc
        · rw [hc]; simp
        · calc a * b * c = a * c * b := by ring
            _ ≤ a * c * (b * c) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hc)

theorem finrank_unit_le_realizedSize (G : BimFunctor d F) (X : C) :
    Module.finrank ℂ (𝟙_ C ⟶ X) ≤ realizedSize G X :=
  Decision.Compile.Bal.finrank_hom_le G (𝟙_ C) X

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal
attribute [local instance] IdempotentCompletion.symmetric

/-- **Lemma 43.6, squares reduce, for a family of maps between strings of wires** (`G`: the wires are
finite-dimensional Hilbert spaces with two actions of the numbering algebra, strings their balanced tensor products,
and the maps linear maps commuting with the outer actions, with composition, juxtaposition and adjoints those of
matrices). Let the family be closed under the ranges of its projections (`ranges`) and its orthogonal sums
(`sums`), and let it be generated, as to its wires, by finitely many wires `P` (`Pc`, `hgen`), each dual to itself
by cups of the family that satisfy the two zigzag identities (`selfDual`), any two of which can be reordered by a
unitary map. For each `P` let there be a wire `Z_P` (`Zl (lt P)`) that every wire passes by unitary maps with which
all maps of the family commute, two of the wires `Z` passing each other twice trivially (`Z`), and an isometry
`P P → Z_P P` (`hPD`). Then the conclusions of `lemma_43_6_printed` hold: on each central unit component of the
scalars, and for the whole family, with the wires `Z_P` and their duals with balanced cups, the signed alphabet of
their sum, the wire `Ex = 1 ⊕ Y⁺ ⊕ Y⁻ Y⁻` and its dual, every wire the range of a projection on a finite sum of
standard strings, and (a) to (c) with the passages of the wires `Z` and their duals. -/
theorem lemma_43_6_strings (G : BimFunctor d F) (ranges : HasProjectionRanges d.toComplexDagger)
    (sums : HasOrthSums d) {Γ : Type} [Fintype Γ] [LinearOrder Γ] (Pc : Γ → C)
    (selfDual : ∀ p, ExactPairing (Pc p) (Pc p)) (hgen : GeneratedByWires d Pc) {Λ : Type} {Zl : Λ → C}
    (Z : CentralLetters Zl d) (lt : Γ → Λ) (hPD : PairData d Pc (fun p => Zl (lt p))) :
    (∀ (c : 𝟙_ C ⟶ 𝟙_ C) [Fact (UnitProj d c)] (hc : CentralUnit d c),
      ∃ S : StandardPairs (Corner.dagger (d := d) (o := c)),
        SquaresReducePrinted
          (genSetup (Corner.rowState (realizedRows G)) (Corner.finiteDimensional (realizedFin G)) (corner_unit_ne hc.ne_zero)
            (fun f hf => hc.corner_scalar f hf)
            (centralWithDuals (cmpLetters c (rangeLetters d Z)) S)
            (withDualsDuals (cmpLetters c (rangeLetters d Z)) S))
          (Sum.map lt lt) (corner_has_orth_sums sums) (fun p => cmp c (incl d (Pc p))) Sum.inl) ∧
    ∃ (n : ℕ) (o : Fin n → (𝟙_ C ⟶ 𝟙_ C)) (ho : ∀ κ, CentralUnit d (o κ)),
      (∀ κ κ', κ ≠ κ' → o κ ≫ o κ' = 0) ∧ ∑ κ, o κ = 𝟙 (𝟙_ C) ∧
      letI : ∀ κ, Fact (UnitProj d (o κ)) := fun κ => ⟨(ho κ).proj⟩
      ∃ (hsep : CornerSep o) (hall : ∀ X : TargetRanges d, SymRange d (oSum o) X),
        let U := fun κ => wholeSetup (realizedRows G) (realizedFin G) ranges sums Pc selfDual hgen Z (ho κ)
        let Sa := wholeSigned hsep sums U (Sum.map lt lt)
        -- (a): the letters `Z_P` and their duals with balanced cups
        (∀ p, ∃ (w : liftS (incl d (Zl (lt p))) (hall _) ⟶ Sa.z (.inl p))
            (Q : ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (liftS (incl d (Zl (lt p))) (hall _)))
            (Q' : ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (Sa.z (.inl p)))
            (w' : Q.dual ⟶ Q'.dual),
          IsUnitary (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) w ∧
          IsUnitary (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) w' ∧ Q'.dual = Sa.z (.inr p) ∧
          Sph.SphericalAt (rangeRowState (𝟙_ (TargetRanges (symDagger d (oSum o))))
            (symRowState (realizedRows G) (𝟙_ (SymRanges d (oSum o))))) Q ∧
          Sph.SphericalAt (rangeRowState (𝟙_ (TargetRanges (symDagger d (oSum o))))
            (symRowState (realizedRows G) (𝟙_ (SymRanges d (oSum o))))) Q' ∧
          Q.s ≫ (w ⊗ₘ w') = Q'.s ∧ Q.r ≫ (w' ⊗ₘ w) = Q'.r) ∧
        -- (a): the even and the odd parts, and the odd wire `Y⁻`
        (∀ i, Sa.pos i = wObj hsep sums (fun κ => realizeObj (U κ).Z ((U κ).posObj (Sum.map lt lt i))) ∧
          Sa.neg i = wObj hsep sums (fun κ => realizeObj (U κ).Z ((U κ).negObj (Sum.map lt lt i))) ∧
          ∀ κ, (letI := (U κ).rigid
            (U κ).setting.parity ((U κ).posObj (Sum.map lt lt i)) = 0 ∧
              (U κ).setting.plus ((U κ).negObj (Sum.map lt lt i)) = 0)) ∧
        Sa.L = wObj hsep sums (fun κ => (U κ).Lobj (Sum.map lt lt) (corner_has_orth_sums sums)) ∧
        -- (a): `Ex = 1 ⊕ Y⁺ ⊕ Y⁻ Y⁻`
        (∃ u : 𝟙_ (TargetRanges (symDagger d (oSum o))) ⟶ Sa.D,
          u ≫ (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).adjoint u = 𝟙 _ ∧
          (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).adjoint u ≫ u +
            ∑ i, (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).adjoint (Sa.posD i) ≫ Sa.posD i +
            ∑ i, ∑ j, (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).adjoint (Sa.nnD i j) ≫ Sa.nnD i j =
              𝟙 _) ∧
        -- (b): every wire
        (∀ X : TargetRanges (symDagger d (oSum o)),
          ∃ bl : List (Block (remSigned Sa fun p => liftS (incl d (Pc p)) (hall _)) (wholeEx hsep sums U (Sum.map lt lt)) X),
            IsIsometryList (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) bl) ∧
        -- (a) to (c) with the passages of the wires `Z` and their duals
        SquaresReduceSigned (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) Sa (wholeEx hsep sums U (Sum.map lt lt))
          (wholeExLetters hsep sums U (Sum.map lt lt)) (wholeExPair hsep sums U (Sum.map lt lt)).r
          (wholeExPair hsep sums U (Sum.map lt lt)).s
          (fun p => liftS (incl d (Pc p)) (hall _)) :=
  lemma_43_6_printed (realizedRows G) (realizedFin G) ranges sums Pc selfDual hgen Z lt hPD (realizedSize G)
    (realizedSize_tensor G) (finrank_unit_le_realizedSize G)

end SymPlGH.Paper.OddMoment
