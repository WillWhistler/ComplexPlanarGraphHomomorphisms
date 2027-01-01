module

public import SymPlGH.Paper.Section44PairIsometry
public import SymPlGH.Decision.Spaces.Pair.CentralColumn

/-!
# The two odd buffers of a central word as one isometry `L ⊗ L ⟶ D`

In the pair criterion (Lemma 43.6(a)), `L` is the orthogonal sum of the realized negative
parts `Z_g⁻` of the chosen letters (`Lobj`) and `D` contains every product `Z_g⁻ Z_{g'}⁻` as the
summand `.inr (g, g')` (`pieceι`). The map
`J = Σ_{g, g'} (ι_g† ⊗ ι_{g'}†) ≫ pieceι (.inr (g, g')) : L ⊗ L ⟶ D` is an isometry
(`pairJ_isIsometry`): the inclusions of the summands of `D` are orthonormal, and the inclusions of
the summands of `L` sum to the identity.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {Zl : Λ → C} {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric

namespace PairSetup

variable (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums d)

/-- The inclusion of the summand `Z_g⁻ Z_{g'}⁻` of `D`, indexed by the summands of `L`. -/
def pairPiece (k k' : Fin (Fintype.card Γ)) :
    U.negSummand lt k ⊗ U.negSummand lt k' ⟶ U.letter lt sums true :=
  U.pieceι lt sums (.inr ((letterEquiv (Γ := Γ)).symm k, (letterEquiv (Γ := Γ)).symm k'))

theorem pieceι_orth (x y : Γ ⊕ (Γ × Γ)) (h : x ≠ y) :
    U.pieceι lt sums x ≫ (DaggerKaroubi.monoidalDagger d).adjoint (U.pieceι lt sums y) = 0 := by
  simp only [pieceι, (DaggerKaroubi.monoidalDagger d).adjoint_comp, adjoint_eqToHom,
    Category.assoc]
  rw [← Category.assoc ((U.letterDecomp lt sums).ι _), (U.letterDecomp lt sums).orth _ _ (by
    intro e; exact h ((pieceEquiv (Γ := Γ)).injective e))]
  simp

/-- **The map `J : L ⊗ L ⟶ D`.** -/
def pairJ : U.Lobj lt sums ⊗ U.Lobj lt sums ⟶ U.letter lt sums true :=
  pairIsometry (U.Ldecomp lt sums) (U.pairPiece lt sums)

/-- **`J` is an isometry.** -/
theorem pairJ_isIsometry : IsIsometry (DaggerKaroubi.monoidalDagger d) (U.pairJ lt sums) :=
  pairIsometry_isIsometry (U.Ldecomp lt sums) (U.pairPiece lt sums)
    (fun k k' => U.pieceι_iso lt sums _)
    (fun k k' j j' h => U.pieceι_orth lt sums _ _ (by
      intro e
      simp only [Sum.inr.injEq, Prod.mk.injEq] at e
      exact h (Prod.ext ((letterEquiv (Γ := Γ)).symm.injective e.1)
        ((letterEquiv (Γ := Γ)).symm.injective e.2))))

/-- The pairing of a negative part with a pending `L`, by `J`: the negative part is moved past
`real D B` by its half-braiding, injected into `L`, and the two `L`'s are mapped into `D` by `J`. -/
def pairJStep (g : Γ) (B : Word Bool) :
    U.pieceOf lt g false ⊗ (real (U.letter lt sums) B ⊗ U.Lpow lt sums true) ⟶
      real (U.letter lt sums) (.tensor B (.letter true)) ⊗ U.Lpow lt sums false :=
  (α_ _ _ _).inv ≫ (rangeHalfBraiding (U.negObj (lt g))).hb (real (U.letter lt sums) B) ▷ _ ≫
    (α_ _ _ _).hom ≫ real (U.letter lt sums) B ◁ (U.negι lt sums g ▷ U.Lobj lt sums) ≫
      real (U.letter lt sums) B ◁ U.pairJ lt sums ≫ (ρ_ _).inv

theorem pairJStep_isIsometry (g : Γ) (B : Word Bool) :
    IsIsometry (DaggerKaroubi.monoidalDagger d) (U.pairJStep lt sums g B) :=
  IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_inv _ _ _))
    (IsIsometry.comp (IsIsometry.whiskerRight ((rangeHalfBraiding (U.negObj (lt g))).unitary' _) _)
      (IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_hom _ _ _))
        (IsIsometry.comp (IsIsometry.whiskerLeft _ (IsIsometry.whiskerRight (U.negι_iso lt sums g) _))
          (IsIsometry.comp (IsIsometry.whiskerLeft _ (U.pairJ_isIsometry lt sums))
            (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_inv _))))))

/-- **The column of one step with `J`**: one map in every case. -/
def stepColumnJ (g : Γ) : (p : Bool × (Word Bool × Bool)) →
    List (Σ t : Word Bool × Bool, U.pieceOf lt g p.1 ⊗
      (real (U.letter lt sums) p.2.1 ⊗ U.Lpow lt sums p.2.2) ⟶
        real (U.letter lt sums) t.1 ⊗ U.Lpow lt sums t.2)
  | (true, (B, δ)) => [⟨(.tensor (.letter true) B, δ),
      U.pieceι lt sums (.inl g) ▷ _ ≫ (α_ _ _ _).inv⟩]
  | (false, (B, false)) => [⟨(B, true),
      _ ◁ (ρ_ _).hom ≫ (rangeHalfBraiding (U.negObj (lt g))).hb (real (U.letter lt sums) B) ≫
        real (U.letter lt sums) B ◁ U.negι lt sums g⟩]
  | (false, (B, true)) => [⟨(.tensor B (.letter true), false), U.pairJStep lt sums g B⟩]

theorem stepColumnJ_length (g : Γ) (p : Bool × (Word Bool × Bool)) :
    (U.stepColumnJ lt sums g p).length = 1 := by
  match p with
  | (true, (B, δ)) => rfl
  | (false, (B, false)) => rfl
  | (false, (B, true)) => rfl

theorem isoColumn_stepColumnJ (g : Γ) (p : Bool × (Word Bool × Bool)) :
    IsoColumn (DaggerKaroubi.monoidalDagger d) (U.stepColumnJ lt sums g p) := by
  match p with
  | (true, (B, δ)) =>
    exact IsoColumn.single _ _ (IsIsometry.comp (IsIsometry.whiskerRight (U.pieceι_iso lt sums (.inl g)) _)
      (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_inv _ _ _)))
  | (false, (B, false)) =>
    exact IsoColumn.single _ _ (IsIsometry.comp
      (IsIsometry.whiskerLeft _ (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_hom _)))
      (IsIsometry.comp ((rangeHalfBraiding (U.negObj (lt g))).unitary' _)
        (IsIsometry.whiskerLeft _ (U.negι_iso lt sums g))))
  | (false, (B, true)) => exact IsoColumn.single _ _ (U.pairJStep_isIsometry lt sums g B)

/-- **The column of a central word with `J`** into the objects `real D B ⊗ L^δ`. -/
def centralColumnJ : (zs : List Γ) →
    List (Σ t : Word Bool × Bool, listObj (U.zObj lt) zs ⟶
      real (U.letter lt sums) t.1 ⊗ U.Lpow lt sums t.2)
  | [] => [⟨(.empty, false), (λ_ _).inv⟩]
  | g :: zs => bindColumn (tensorColumn (U.letterColumn lt g) (centralColumnJ zs))
      (U.stepColumnJ lt sums g)

theorem isoColumn_centralColumnJ : ∀ zs : List Γ,
    IsoColumn (DaggerKaroubi.monoidalDagger d) (U.centralColumnJ lt sums zs)
  | [] => IsoColumn.single _ _ (IsIsometry.of_unitary (LetterPassages.isUnitary_leftUnitor_inv _))
  | g :: zs => IsoColumn.bind (IsoColumn.tensor (U.isoColumn_letterColumn lt g)
      (isoColumn_centralColumnJ zs)) (U.isoColumn_stepColumnJ lt sums g)

/-- **A central word of `m` letters has a column of exactly `2^m` maps**: the two signs at each
letter, and one map at each step. -/
theorem centralColumnJ_length : ∀ zs : List Γ, (U.centralColumnJ lt sums zs).length = 2 ^ zs.length
  | [] => rfl
  | g :: zs => by
    simp only [centralColumnJ, bindColumn, tensorColumn, List.length_flatMap, List.length_map,
      stepColumnJ_length, letterColumn, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h := centralColumnJ_length zs
    simp only [List.map_const',
      List.sum_replicate, smul_eq_mul, mul_one, List.length_map, List.length_append, h,
      List.length_cons]
    rw [pow_succ]
    ring

end PairSetup

end SymPlGH.Decision.Spaces.Pair
