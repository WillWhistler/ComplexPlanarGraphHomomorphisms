module

public import SymPlGH.Decision.Spaces.Pair.Letter
public import SymPlGH.Decision.Spaces.Pair.IsoList
public import SymPlGH.Decision.Spaces.Words.PairReduce

/-!
# Central words decompose into words in `D` with at most one `L`

Lemma 43.6, the pair criterion: any power of `T` embeds in a finite sum of positive words with at most one
extra `L`. Each emitted `Z_P` embeds into `T`, hence into `D ⊕ L`; consecutive `L`'s are paired into a summand
of `D` after moving them together, leaving at most one for the remainder, and all comparisons are isometries
(Section 44).

`L` is the orthogonal sum of the realized negative parts of the chosen letters (`Lobj`).
Each realized central letter splits into its positive and negative parts
(`letterColumn`). Reading a central word from the left, a positive part goes into a new
letter `D` in front (`pieceι`), a negative part with no pending `L` is moved past the
`D`-word by its half-braiding and becomes the pending `L`, and a negative part with a pending
`L` pairs with each summand of `L` into a summand `neg ⊗ neg` of `D` at the end
(`stepColumn`). This gives an isometric column from every central word to the objects
`real D B ⊗ L^δ` (`centralColumn`, `isoColumn_centralColumn`).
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

local notation "dK" => DaggerKaroubi.monoidalDagger d

/-- The inclusion of a summand into `D`. -/
def pieceι (x : Γ ⊕ (Γ × Γ)) : realizeObj U.Z (U.piece lt x) ⟶ U.letter lt sums true :=
  eqToHom (by simp only [summand, Equiv.symm_apply_apply]) ≫
    (U.letterDecomp lt sums).ι (pieceEquiv (Γ := Γ) x)

/-- The inclusion of every piece is an isometry. -/
theorem pieceι_iso (x : Γ ⊕ (Γ × Γ)) :
    U.pieceι lt sums x ≫ (DaggerKaroubi.monoidalDagger d).adjoint (U.pieceι lt sums x) = 𝟙 _ := by
  simp only [pieceι, (DaggerKaroubi.monoidalDagger d).adjoint_comp, adjoint_eqToHom, Category.assoc]
  rw [← Category.assoc ((U.letterDecomp lt sums).ι _), (U.letterDecomp lt sums).iso,
    Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- The enumeration of the chosen letters. -/
def letterEquiv : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin Γ

/-- The realized negative parts of the chosen letters. -/
def negSummand (k : Fin (Fintype.card Γ)) : TargetRanges d :=
  realizeObj U.Z (U.negObj (lt ((letterEquiv (Γ := Γ)).symm k)))

include sums in
/-- The negative summands have an orthogonal decomposition of some range. -/
theorem exists_L : ∃ S : TargetRanges d,
    Nonempty (OrthDecomp (DaggerKaroubi.monoidalDagger d) S _ (U.negSummand lt)) :=
  range_has_orth_sums sums _ _

/-- **The object `L`**: the sum of the realized negative parts. -/
def Lobj : TargetRanges d := (U.exists_L lt sums).choose

/-- The decomposition of `L`. -/
def Ldecomp : OrthDecomp dK (U.Lobj lt sums) _ (U.negSummand lt) :=
  (U.exists_L lt sums).choose_spec.some

/-- The inclusion of a negative part into `L`. -/
def negι (g : Γ) : realizeObj U.Z (U.negObj (lt g)) ⟶ U.Lobj lt sums :=
  eqToHom (by simp only [negSummand, Equiv.symm_apply_apply]) ≫
    (U.Ldecomp lt sums).ι (letterEquiv (Γ := Γ) g)

/-- The inclusion of every negative summand is an isometry. -/
theorem negι_iso (g : Γ) : U.negι lt sums g ≫ (DaggerKaroubi.monoidalDagger d).adjoint (U.negι lt sums g) = 𝟙 _ := by
  simp only [negι, (DaggerKaroubi.monoidalDagger d).adjoint_comp, adjoint_eqToHom, Category.assoc]
  rw [← Category.assoc ((U.Ldecomp lt sums).ι _), (U.Ldecomp lt sums).iso,
    Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- `L` to the power zero or one. -/
def Lpow : Bool → TargetRanges d
  | false => 𝟙_ _
  | true => U.Lobj lt sums

end PairSetup

namespace PairSetup

variable (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums d)

/-- The realized central letters. -/
abbrev zObj (g : Γ) : TargetRanges d := realizeObj U.Z (U.letterObj (lt g))

/-- The realized positive and negative parts of a central letter. -/
def pieceOf (g : Γ) : Bool → TargetRanges d
  | true => realizeObj U.Z (U.posObj (lt g))
  | false => realizeObj U.Z (U.negObj (lt g))

/-- The inclusion of the positive part. -/
def posInc (g : Γ) : U.pieceOf lt g true ⟶ U.zObj lt g :=
  letI := U.rigid
  realize (rangeOfProjι _ (U.setting.plus (U.letterObj (lt g))) (U.setting.plus_idem _)
    (U.setting.plus_adjoint _))

/-- The inclusion of the negative part. -/
def negInc (g : Γ) : U.pieceOf lt g false ⟶ U.zObj lt g :=
  letI := U.rigid
  realize (rangeOfProjι _ (U.setting.parity (U.letterObj (lt g))) (U.setting.parity_idem _)
    (U.setting.parity_adjoint _))

/-- The column of a central letter: its positive and negative parts. -/
def letterColumn (g : Γ) : List (Σ b : Bool, U.zObj lt g ⟶ U.pieceOf lt g b) :=
  [⟨true, (DaggerKaroubi.monoidalDagger d).adjoint (U.posInc lt g)⟩,
   ⟨false, (DaggerKaroubi.monoidalDagger d).adjoint (U.negInc lt g)⟩]

/-- The column of every letter is an isometric column. -/
theorem isoColumn_letterColumn (g : Γ) :
    IsoColumn (DaggerKaroubi.monoidalDagger d) (U.letterColumn lt g) := by
  let _ : RightRigidCategory (CentralRanges U.Z) := U.rigid
  have h1 := rangeOfProjι_proj _ (U.setting.plus (U.letterObj (lt g))) (U.setting.plus_idem _)
    (U.setting.plus_adjoint _)
  have h2 := rangeOfProjι_proj _ (U.setting.parity (U.letterObj (lt g)))
    (U.setting.parity_idem _) (U.setting.parity_adjoint _)
  have h3 := U.setting.plus_add_parity (U.letterObj (lt g))
  unfold IsoColumn letterColumn
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    (DaggerKaroubi.monoidalDagger d).adjoint_adjoint]
  have e := congrArg realize (((congrArg₂ (· + ·) h1 h2)).trans h3)
  exact e

end PairSetup

namespace PairSetup

variable (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums d)

/-- The column of one step: a part of a central letter in front of `real D B ⊗ L^δ`. -/
def stepColumn (g : Γ) : (p : Bool × (Word Bool × Bool)) →
    List (Σ t : Word Bool × Bool, U.pieceOf lt g p.1 ⊗
      (real (U.letter lt sums) p.2.1 ⊗ U.Lpow lt sums p.2.2) ⟶
        real (U.letter lt sums) t.1 ⊗ U.Lpow lt sums t.2)
  | (true, (B, δ)) => [⟨(.tensor (.letter true) B, δ),
      U.pieceι lt sums (.inl g) ▷ _ ≫ (α_ _ _ _).inv⟩]
  | (false, (B, false)) => [⟨(B, true),
      _ ◁ (ρ_ _).hom ≫ (rangeHalfBraiding (U.negObj (lt g))).hb (real (U.letter lt sums) B) ≫
        real (U.letter lt sums) B ◁ U.negι lt sums g⟩]
  | (false, (B, true)) =>
      bindColumn
        (tensorColumn (T := fun _ : Unit => U.pieceOf lt g false) [⟨(), 𝟙 _⟩]
          (tensorColumn (T := fun _ : Unit => real (U.letter lt sums) B) [⟨(), 𝟙 _⟩]
            (decompColumn (U.Ldecomp lt sums))))
        (fun q => [⟨(.tensor B (.letter true), false),
          (α_ _ _ _).inv ≫ (rangeHalfBraiding (U.negObj (lt g))).hb (real (U.letter lt sums) B) ▷ _ ≫
            (α_ _ _ _).hom ≫ real (U.letter lt sums) B ◁
              U.pieceι lt sums (.inr (g, (letterEquiv (Γ := Γ)).symm q.2.2)) ≫ (ρ_ _).inv⟩])

/-- **The column of a central word** into the objects `real D B ⊗ L^δ`. -/
def centralColumn : (zs : List Γ) →
    List (Σ t : Word Bool × Bool, listObj (U.zObj lt) zs ⟶
      real (U.letter lt sums) t.1 ⊗ U.Lpow lt sums t.2)
  | [] => [⟨(.empty, false), (λ_ _).inv⟩]
  | g :: zs => bindColumn (tensorColumn (U.letterColumn lt g) (centralColumn zs))
      (U.stepColumn lt sums g)

/-- Every step column is an isometric column. -/
theorem isoColumn_stepColumn (g : Γ) (p : Bool × (Word Bool × Bool)) :
    IsoColumn (DaggerKaroubi.monoidalDagger d) (U.stepColumn lt sums g p) := by
  match p with
  | (true, (B, δ)) =>
    exact IsoColumn.single _ _ (IsIsometry.comp (IsIsometry.whiskerRight (U.pieceι_iso lt sums (.inl g)) _)
      (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_inv _ _ _)))
  | (false, (B, false)) =>
    exact IsoColumn.single _ _ (IsIsometry.comp
      (IsIsometry.whiskerLeft _ (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_hom _)))
      (IsIsometry.comp ((rangeHalfBraiding (U.negObj (lt g))).unitary' _)
        (IsIsometry.whiskerLeft _ (U.negι_iso lt sums g))))
  | (false, (B, true)) =>
    simp only [stepColumn]
    refine IsoColumn.bind (d := DaggerKaroubi.monoidalDagger d)
      (IsoColumn.tensor (d := DaggerKaroubi.monoidalDagger d)
        (IsoColumn.single (d := DaggerKaroubi.monoidalDagger d) _ _ ?h1)
        (IsoColumn.tensor (d := DaggerKaroubi.monoidalDagger d)
          (IsoColumn.single (d := DaggerKaroubi.monoidalDagger d) _ _ ?h2)
          (IsoColumn.ofDecomp _))) fun q =>
        IsoColumn.single (d := DaggerKaroubi.monoidalDagger d) _ _ ?h3
    case h1 | h2 => rw [Category.id_comp, (DaggerKaroubi.monoidalDagger d).adjoint_id]
    case h3 =>
      exact IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_inv _ _ _))
        (IsIsometry.comp (IsIsometry.whiskerRight ((rangeHalfBraiding (U.negObj (lt g))).unitary' _) _)
          (IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_hom _ _ _))
            (IsIsometry.comp (IsIsometry.whiskerLeft _ (U.pieceι_iso lt sums _))
              (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_inv _)))))

/-- The central column of every list is an isometric column. -/
theorem isoColumn_centralColumn : ∀ zs : List Γ,
    IsoColumn (DaggerKaroubi.monoidalDagger d) (U.centralColumn lt sums zs)
  | [] => IsoColumn.single _ _ (IsIsometry.of_unitary (LetterPassages.isUnitary_leftUnitor_inv _))
  | g :: zs => IsoColumn.bind (IsoColumn.tensor (U.isoColumn_letterColumn lt g)
      (isoColumn_centralColumn zs)) (U.isoColumn_stepColumn lt sums g)

end PairSetup

end SymPlGH.Decision.Spaces.Pair
