module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTuplesGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QSlotsDescend
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The index tuples of type Q under the slots at the cut

See Lemma 17.27.

In a coherent matrix-unit gauge of type Q the index tuple of type Q of a coordinate (`cutTupM` with the code `multQ`)
on `A` off its row strand is a function of its core and its column index, and its row strand of its left label,
its tag and its row index (`qTup_A_one`, `qTup_A_zero`); on a typed `X` the row and the column strand are functions of
the label, the block and the index on their side (`qTup_X_row`, `qTup_X_col`), the multiplicity strand of the core
and the liveness (`qTup_X_mult`), and the unit strand is zero (`qTup_X_unit`).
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

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  {ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ}

open scoped Notation.LA_strands

variable {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
  {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
  {lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ} {Mq : QMultCoords K}

namespace CutGaugeQ

variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)

variable (ρ σ') (g₀ : G') (m₀ : Fin K) (rest : Fin K → Fin K) [Nonempty Blk]

open scoped Notation.PG Notation.QTup

set_option hygiene false in
local notation "CoreQ" => coreT P (FibreGauge.ofLetters R V hQ.unitary) σ'
  (mergeAX ρ σ' (fun l m c => some (famA l m c, multA l m c)) (fun _ _ _ _ => none) none)
  (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (Classical.arbitrary (Blk × Blk)))
  (mergeAX ρ σ' (fun _ _ _ => Fin.last K) (fun b l m c => (multX b l m c).castSucc) (Fin.last K))

set_option hygiene false in
local notation "ColQ" => colT P (FibreGauge.ofLetters R V hQ.unitary) σ' (mergeAX ρ σ' colA colX 0)

set_option hygiene false in
local notation "RowQ" => rowT P (FibreGauge.ofLetters R V hQ.unitary) σ' (mergeAX ρ σ' rowA rowX 0)

/-- **The second strand of a coordinate of `A` is a function of its core and its column index.** -/
theorem qTup_A_one (t t' : Fin (pdim PG (someL σ') (ρ.letter .even))) (hc : CoreQ _ t = CoreQ _ t')
    (hcol : ColQ _ t = ColQ _ t') (j : Fin (sOf ρ (ρ.letter .even))) (hj : j.val ≠ 0) :
    tupT PG (someL σ') (sOf ρ) QTup _ t j = tupT PG (someL σ') (sOf ρ) QTup _ t' j := by
  obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t
  obtain ⟨⟨⟨a, a'⟩, i'⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t'
  unfold coreT at hc
  unfold colT at hcol
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hc hcol
  simp only [mergeAX_A, Prod.mk.injEq, Option.some.injEq] at hc hcol
  obtain ⟨⟨rfl, rfl⟩, ⟨hf, -⟩, -, -⟩ := hc
  rw [tupT_tot, tupT_tot, cutTupM_even_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l l' i j hj,
    cutTupM_even_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l l' i' j hj]
  simp only [cutFam_A, cutIota_A, mergeAX_A, hf, hcol]

/-- **The first strand of a coordinate of `A` is a function of its left label, its tag and its row index.** -/
theorem qTup_A_zero (t t' : Fin (pdim PG (someL σ') (ρ.letter .even))) (hl : (CoreQ _ t).1.1 = (CoreQ _ t').1.1)
    (hf : (CoreQ _ t).2.1 = (CoreQ _ t').2.1) (hrow : RowQ _ t = RowQ _ t') (j : Fin (sOf ρ (ρ.letter .even)))
    (hj : j.val = 0) :
    tupT PG (someL σ') (sOf ρ) QTup _ t j = tupT PG (someL σ') (sOf ρ) QTup _ t' j := by
  obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t
  obtain ⟨⟨⟨a, a'⟩, i'⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t'
  unfold coreT at hl hf
  unfold rowT at hrow
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hl hf hrow
  simp only [mergeAX_A, Option.some.injEq, Prod.mk.injEq] at hl hf hrow
  subst hl
  rw [tupT_tot, tupT_tot, cutTupM_even_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l l' i j hj,
    cutTupM_even_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l a' i' j hj]
  simp only [cutFam_A, mergeAX_A, hf.1, hrow]

/-- **The unit strand of a coordinate of a typed `X` is zero.** -/
theorem qTup_X_unit (b : Bool) (t : Fin (pdim PG (someL σ') (ρ.letter (.odd b))))
    (j : Fin (sOf ρ (ρ.letter (.odd b)))) (h0 : j.val ≠ 0) (h3 : j.val ≠ 3) (hm : j.val ≠ multIdx b) :
    tupT PG (someL σ') (sOf ρ) QTup _ t j = 0 := by
  obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t
  rw [tupT_tot, cutTupM_odd_apply]
  simp [h0, h3, hm]

/-- **The row strand of a coordinate of a typed `X` is a function of its left label, its row block and its row
index.** -/
theorem qTup_X_row (hσ : Function.Injective σ') (b : Bool) (t t' : Fin (pdim PG (someL σ') (ρ.letter (.odd b))))
    (hl : (CoreQ _ t).1.1 = (CoreQ _ t').1.1) (hbk : (CoreQ _ t).2.2.1.1 = (CoreQ _ t').2.2.1.1)
    (hrow : RowQ _ t = RowQ _ t') (j : Fin (sOf ρ (ρ.letter (.odd b)))) (hj : j.val = 0) :
    tupT PG (someL σ') (sOf ρ) QTup _ t j = tupT PG (someL σ') (sOf ρ) QTup _ t' j := by
  obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t
  obtain ⟨⟨⟨a, a'⟩, i'⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t'
  unfold coreT at hl hbk
  unfold rowT at hrow
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hl hbk hrow
  simp only [mergeAX_X ρ σ' _ _ _ hσ] at hl hbk hrow
  subst hl
  rw [tupT_tot, tupT_tot, cutTupM_odd_apply, cutTupM_odd_apply]
  simp only [hj, ↓reduceIte, mergeAX_X ρ σ' _ _ _ hσ, hrow, hbk]

/-- **The column strand of a coordinate of a typed `X` is a function of its right label, its column block and its
column index.** -/
theorem qTup_X_col (hσ : Function.Injective σ') (b : Bool) (t t' : Fin (pdim PG (someL σ') (ρ.letter (.odd b))))
    (hl : (CoreQ _ t).1.2 = (CoreQ _ t').1.2) (hbk : (CoreQ _ t).2.2.1.2 = (CoreQ _ t').2.2.1.2)
    (hcol : ColQ _ t = ColQ _ t') (j : Fin (sOf ρ (ρ.letter (.odd b)))) (hj : j.val = 3) :
    tupT PG (someL σ') (sOf ρ) QTup _ t j = tupT PG (someL σ') (sOf ρ) QTup _ t' j := by
  obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t
  obtain ⟨⟨⟨a, a'⟩, i'⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t'
  unfold coreT at hl hbk
  unfold colT at hcol
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hl hbk hcol
  simp only [mergeAX_X ρ σ' _ _ _ hσ] at hl hbk hcol
  subst hl
  rw [tupT_tot, tupT_tot, cutTupM_odd_apply, cutTupM_odd_apply]
  simp only [hj, show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, mergeAX_X ρ σ' _ _ _ hσ, hcol, hbk]

set_option hygiene false in
local notation "LiveQ" => liveT P (FibreGauge.ofLetters R V hQ.unitary) σ' (mergeAX ρ σ' (fun _ _ _ => true) liveX true)

/-- **The multiplicity strand of a coordinate of a typed `X` is a function of its core and its liveness.** -/
theorem qTup_X_mult (hσ : Function.Injective σ') (b : Bool) (t t' : Fin (pdim PG (someL σ') (ρ.letter (.odd b))))
    (hc : CoreQ _ t = CoreQ _ t') (hlv : LiveQ _ t = LiveQ _ t') (j : Fin (sOf ρ (ρ.letter (.odd b))))
    (hj : j.val = multIdx b) :
    tupT PG (someL σ') (sOf ρ) QTup _ t j = tupT PG (someL σ') (sOf ρ) QTup _ t' j := by
  obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t
  obtain ⟨⟨⟨a, a'⟩, i'⟩, rfl⟩ := (totEquiv PG (someL σ') _).surjective t'
  unfold coreT at hc
  unfold liveT at hlv
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hc hlv
  simp only [mergeAX_X ρ σ' _ _ _ hσ, Prod.mk.injEq, Fin.castSucc_inj] at hc hlv
  obtain ⟨⟨rfl, rfl⟩, -, hb, hm⟩ := hc
  have h0 : multIdx b ≠ 0 := by cases b <;> decide
  have h3 : multIdx b ≠ 3 := by cases b <;> decide
  rw [tupT_tot, tupT_tot, cutTupM_odd_apply, cutTupM_odd_apply]
  simp only [hj, h0, h3, ↓reduceIte, mergeAX_X ρ σ' _ _ _ hσ, multQ_X ρ σ' m₀ rest hσ, hb, hm, hlv]

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
