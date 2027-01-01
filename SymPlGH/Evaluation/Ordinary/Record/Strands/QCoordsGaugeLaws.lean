module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTuplesGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The numbers of bits and the sectors of the bit coordinates of type Q of a gauge

See Lemma 17.27.

The bit coordinates of a coherent matrix-unit gauge of type Q (`CutGaugeQ.qCoordsQ`, the coordinates `qCoords` of the
gauge read on the gauged fibre) have two bits on `A`, the typed `X` and its dual and one bit on a line
(`qCoordsQ_μ_even`, `qCoordsQ_μ_odd`, `qCoordsQ_μ_line`). The sector of a matrix part of the typed `X` or its dual
is the sector of the multiplicity number of its representative of bit zero, and zero on the other letters
(`qSecQ`, `qSecQ_eq_zero`).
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
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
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
  (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)

variable (ρ σ')

open Classical in
/-- The number of bit values of each letter. -/
theorem qCoordsQ_μx (hσ : Function.Injective σ') (x : Fin T.letters) :
    (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx x = if qK (ρ := ρ) (σ' := σ') x then 2 else 1 := rfl

open Classical in
/-- The strand letter has two bit values. -/
theorem qCoordsQ_μ_even (hσ : Function.Injective σ') :
    (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx (ρ.letter .even) = 2 := by
  rw [qCoordsQ_μx]
  exact ite_eq_left (show qK (ρ := ρ) (σ' := σ') (ρ.letter .even) from (isQY_letter_iff hσ .even).mpr (Or.inl rfl))

open Classical in
/-- Each odd letter has two bit values. -/
theorem qCoordsQ_μ_odd (hσ : Function.Injective σ') (o : Bool) :
    (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx (ρ.letter (.odd o)) = 2 := by
  rw [qCoordsQ_μx]
  exact ite_eq_left (show qK (ρ := ρ) (σ' := σ') (ρ.letter (.odd o)) from
    (isQY_letter_iff hσ (.odd o)).mpr (by cases o <;> simp))

open Classical in
/-- Each line letter has one bit value. -/
theorem qCoordsQ_μ_line (hσ : Function.Injective σ') (r : Fin N) (b : Bool) :
    (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx (ρ.letter (.line r b)) = 1 := by
  rw [qCoordsQ_μx]
  exact ite_eq_right (fun h => by simpa using (isQY_letter_iff hσ (.line r b)).mp h)

open Classical in
/-- Every letter has one or two bit values. -/
theorem qCoordsQ_μ12 (hσ : Function.Injective σ') (x : Fin T.letters) :
    (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx x = 1 ∨ (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx x = 2 := by
  rw [qCoordsQ_μx]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The sector of a coordinate of a letter: the sector of its multiplicity number on the typed `X` and its dual, zero
on the other letters. -/
abbrev secY : ∀ y (l m : J₀), R.Idx (.letter y) l m → Fin 2 :=
  mergeAX ρ σ' (fun _ _ _ => 0) (fun b l m c => Mq.sec (multX b l m c)) 0

open Classical in
/-- **The sector of a matrix part** of the bit coordinates of the gauge: the sector of its representative of bit
zero. -/
def qSecQ (hσ : Function.Injective σ') (x : Fin T.letters) (i : Fin ((hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).dim₀ x)) :
    Fin 2 :=
  secY ρ σ' (multX := multX) (Mq := Mq) (someL σ' x)
    ((totEquiv P.fibre (someL σ') x).symm (togRep (Φ := (P.gauge (FibreGauge.ofLetters R V hQ.unitary)).fibre)
      (live := hQ.LiveKG ρ σ')
      (qK (ρ := ρ) (σ' := σ')) (hQ.togK hlA2 hlX2 hσ)
      (fun x t => bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) x t.1)
      (fun x hx t => hQ.togK_togK hlA2 hlX2 hσ x hx t) (fun x hx t => hQ.bitK_togK hlA2 hlX2 hσ x hx t)
      (fun x _ t => hQ.lab_togK hlA2 hlX2 hσ x t) x i)).1.1
    ((totEquiv P.fibre (someL σ') x).symm (togRep (Φ := (P.gauge (FibreGauge.ofLetters R V hQ.unitary)).fibre)
      (live := hQ.LiveKG ρ σ')
      (qK (ρ := ρ) (σ' := σ')) (hQ.togK hlA2 hlX2 hσ)
      (fun x t => bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) x t.1)
      (fun x hx t => hQ.togK_togK hlA2 hlX2 hσ x hx t) (fun x hx t => hQ.bitK_togK hlA2 hlX2 hσ x hx t)
      (fun x _ t => hQ.lab_togK hlA2 hlX2 hσ x t) x i)).1.2
    ((totEquiv P.fibre (someL σ') x).symm (togRep (Φ := (P.gauge (FibreGauge.ofLetters R V hQ.unitary)).fibre)
      (live := hQ.LiveKG ρ σ')
      (qK (ρ := ρ) (σ' := σ')) (hQ.togK hlA2 hlX2 hσ)
      (fun x t => bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) x t.1)
      (fun x hx t => hQ.togK_togK hlA2 hlX2 hσ x hx t) (fun x hx t => hQ.bitK_togK hlA2 hlX2 hσ x hx t)
      (fun x _ t => hQ.lab_togK hlA2 hlX2 hσ x t) x i)).2

/-- The sector vanishes at letters that are not odd. -/
theorem secY_eq_zero (hσ : Function.Injective σ') {x : Fin T.letters} (hx : ¬ QIsX ρ x) (l m : J₀)
    (c : R.Idx (.letter (someL σ' x)) l m) : secY ρ σ' (multX := multX) (Mq := Mq) (someL σ' x) l m c = 0 := by
  by_cases hA : someL σ' x = LA
  · obtain rfl : x = ρ.letter .even := hσ (Option.some.inj hA)
    simp only [secY, mergeAX_A]
  · have hT : someL σ' x ≠ letterX ρ σ' true := fun h => hx ⟨true, hσ (Option.some.inj h)⟩
    have hF : someL σ' x ≠ letterX ρ σ' false := fun h => hx ⟨false, hσ (Option.some.inj h)⟩
    simp only [secY, mergeAX, dite_eq_right hA, dite_eq_right hT, dite_eq_right hF]

open Classical in
/-- **The sector vanishes off the typed `X` and its dual** (the hypothesis `hsec0` of the bit split of the atoms). -/
theorem qSecQ_eq_zero (hσ : Function.Injective σ') (x : Fin T.letters)
    (i : Fin ((hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).dim₀ x)) (hx : ¬ QIsX ρ x) : hQ.qSecQ ρ σ' hlA2 hlX2 hσ x i = 0 :=
  secY_eq_zero ρ σ' hσ hx _ _ _

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
