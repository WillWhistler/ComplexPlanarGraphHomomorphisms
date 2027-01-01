module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCutGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The coherent matrix-unit gauge of type Q as gauge data of the tags

At a fixed fibre label the projectors are $P_g,L_i,R_j$, with multiplicity two on `A` at the blocks of type Q
(Lemma 17.27).

At multiplicity two the coordinates of `A` are determined by their tag, their row and column indices and their
multiplicity number, so the numbers of the coordinates of `A` are the triples of these indices (`multMUQ`). With the
tags of `A` in the gauge and the only tag of every other letter (`cutFam`) a coherent matrix-unit gauge of type Q gives
gauge data of the tags (`gaugeTagsQ`) when the tags of `A` have multiplicity twice the square of the size of the
blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Mult

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {R : RegularFibre F J₀} (σ' : Fin T.letters → ι)

open scoped Notation.LA_strands

open Classical in
/-- **The numbers of the coordinates at the cut of type Q**: on `A` the triple of its row and column indices and its
multiplicity number, whose tags have multiplicity twice the square of the size of the blocks (`hMA`), on the other
letters their numbering. -/
def multMUQ {B : ℕ} {M : Option ι → ℕ} (hMA : M LA = B * B * 2)
    (hM : ∀ y, y ≠ LA → ∀ l l', Fintype.card (R.Idx (.letter y) l l') ≤ M y)
    (rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B) (multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2) :
    ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin (M y) :=
  fun y l l' i => if h : y = LA then by
      subst h
      exact Fin.cast hMA.symm (finProdFinEquiv (finProdFinEquiv (rowA l l' i, colA l l' i), multA l l' i))
    else Fin.castLE (hM y h l l') (Fintype.equivFin _ i)

/-- At the strand letter, the type Q multiplicity index is the encoding of the row, the column and
    the multiplicity bit, cast along `hMA`. -/
theorem multMUQ_A {B : ℕ} {M : Option ι → ℕ} (hMA : M LA = B * B * 2)
    (hM : ∀ y, y ≠ LA → ∀ l l', Fintype.card (R.Idx (.letter y) l l') ≤ M y)
    (rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B) (multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2)
    (l l' : J₀) (i : R.Idx (.letter LA) l l') :
    multMUQ ρ σ' hMA hM rowA colA multA LA l l' i =
      Fin.cast hMA.symm (finProdFinEquiv (finProdFinEquiv (rowA l l' i, colA l l' i), multA l l' i)) := by
  unfold multMUQ
  exact dite_eq_left rfl

/-- The type Q multiplicity at other letters bounds their fibres. -/
theorem multMUQ_ne {B : ℕ} {M : Option ι → ℕ} (hMA : M LA = B * B * 2)
    (hM : ∀ y, y ≠ LA → ∀ l l', Fintype.card (R.Idx (.letter y) l l') ≤ M y)
    (rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B) (multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2)
    {y : Option ι} (hy : y ≠ LA) (l l' : J₀) (i : R.Idx (.letter y) l l') :
    multMUQ ρ σ' hMA hM rowA colA multA y l l' i = Fin.castLE (hM y hy l l') (Fintype.equivFin _ i) := by
  unfold multMUQ
  exact dite_eq_right hy

end Mult

section GaugeQ

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} [NeZero N] {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {d : ℕ} (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (σ' : Fin T.letters → ι)
  (LB : LetterBends ρ F σ')
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  {M : Option ι → ℕ} (grOf : ∀ y, Gy y → G) (tagged : Option ι → Prop)
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B K : ℕ}
  (ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  (ιg : Gy (someL σ' (ρ.letter .even)) → Gy (someL σ' (ρ.letter .even)))
  (blkOf : Gy (someL σ' (ρ.letter .even)) → Blk × Blk)
  (PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m) (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ)
  (V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  (famA : ∀ l m : J₀, R.Idx (.letter (someL σ' (ρ.letter .even))) l m → Gy (someL σ' (ρ.letter .even)))
  (multA : ∀ l m : J₀, R.Idx (.letter (someL σ' (ρ.letter .even))) l m → Fin 2)
  (rowA colA : ∀ l m : J₀, R.Idx (.letter (someL σ' (ρ.letter .even))) l m → Fin B)
  (blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk)
  (rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B)
  (multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K)
  (liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool)
  (πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l)
  (lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ)
  (lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ) (Mq : QMultCoords K)
  (dflt : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)

open scoped Notation.LA_strands Notation.FamM

set_option hygiene false in
local notation "GQ" => CutGaugeQ ρ P σ' LB ML MR (Tf LA) ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX
  πX lA GrA lX rX GrX Mq

/-- **The coherent matrix-unit gauge of type Q at the cut gives gauge data of the tags** (Lemma 17.27): with the tags
of `A` of multiplicity twice the square of the size of the blocks (`hMA`), the identity on the other letters (`hone`,
one tag `hsub`), at most `M` coordinates of the other letters at a pair of labels (`hM`), and the facts `hsortTagged`,
`htagGrade`, `hxShift`, `hlines` of the record, which do not involve the gauge. -/
theorem gaugeTagsQ (TF : TagFamilies R Gy Tf M grOf tagged) (hMA : M LA = B * B * 2)
    (hone : ∀ y, y ≠ LA → ∀ g a b, Tf y g a b = 1) (hsub : ∀ y, y ≠ LA → Subsingleton (Gy y))
    (hM : ∀ y, y ≠ LA → ∀ l l', Fintype.card (R.Idx (.letter y) l l') ≤ M y) (hQ : GQ)
    (hsortTagged : ∀ x, IsSortT ρ x → (∀ b, ρ.letter (.odd b) ≠ x) → tagged (someL σ' x))
    (htagGrade : ∀ x v, IsSortT ρ x → (∀ b, ρ.letter (.odd b) ≠ x) → grOf (someL σ' x) (tagIx x v) = tagTr v)
    (hxShift : ∀ b (l l' : J₀), R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l' → trXL b l l' • l = l')
    (hlines : LineDims ρ lineR P.fibre (someL σ')) :
    GaugeTags ρ tagTr lineR trXL P (FibreGauge.ofLetters R V hQ.unitary) σ' Tf grOf tagged FamM
      (multMUQ ρ σ' hMA hM rowA colA multA) tagIx := by
  classical
  refine ⟨TF, fun y g a b => ?_, fun y l l' i j hf hm => ?_, fun y l l' i => ?_, hsortTagged, htagGrade, hxShift,
    hlines⟩
  · by_cases hy : y = LA
    · subst hy
      rw [cutFam_A]
      exact hQ.diag_a g a b
    · have := hsub y hy
      rw [cutFam_ne ρ σ' famA dflt hy]
      show V y a b * Tf y g a b * (V y a b)ᴴ = _
      rw [hone y hy, Matrix.mul_one, (hQ.unitary y a b).2]
      have e : (fun i => if dflt y a b i = g then (1 : ℂ) else 0) = fun _ => 1 :=
        funext fun i => ite_eq_left (Subsingleton.elim _ _)
      rw [e, Matrix.diagonal_one]
  · by_cases hy : y = LA
    · subst hy
      rw [cutFam_A] at hf
      rw [multMUQ_A, multMUQ_A] at hm
      have e := finProdFinEquiv.injective (Fin.cast_injective _ hm)
      simp only [Prod.mk.injEq] at e
      have e' := finProdFinEquiv.injective e.1
      simp only [Prod.mk.injEq] at e'
      exact hQ.injA l l' i j hf e.2 e'.1 e'.2
    · rw [multMUQ_ne ρ σ' hMA hM rowA colA multA hy, multMUQ_ne ρ σ' hMA hM rowA colA multA hy] at hm
      exact (Fintype.equivFin _).injective (Fin.castLE_injective _ hm)
  · by_cases hy : y = LA
    · subst hy
      rw [cutFam_A]
      intro h0
      have e := congrFun (congrFun (hQ.diag_a (famA l l' i) l l') i) i
      rw [h0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, Matrix.diagonal_apply_eq, ite_eq_left rfl] at e
      exact zero_ne_one e
    · rw [hone y hy]
      intro h0
      have e := congrFun (congrFun h0 i) i
      rw [Matrix.one_apply_eq, Matrix.zero_apply] at e
      exact one_ne_zero e

end GaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
