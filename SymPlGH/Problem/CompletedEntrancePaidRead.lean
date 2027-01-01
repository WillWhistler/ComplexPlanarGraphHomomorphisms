module

public import SymPlGH.Problem.Entrance.EntranceVacuumPayments
public import SymPlGH.Problem.NativeSource.NativeSourceOneClosedRead
public import SymPlGH.Problem.NativeSource.NativeSourceOneEntranceMenu

/-!
# Restore the original scalar after the completed comparisons

The fired comparison is read on the same two old incidence
cuts. Its normalization uses the actual completed-owner and
vacuum payments in the coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH.NativeOwner Matrix
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind) {count : ℕ}
  (coupons : Fin count → FixedCoupon original kind)

local notation "Colour" => Fin l ⊕ Fin r
local notation "compare[" i "," j "," same "]" => NativeSourceOneRoster.comparison roster i j same
local notation "owner[" i "," j "," same "]" =>
  NativeSourceOneRoster.entranceCompletion roster coupons (Sum.inr (Subtype.mk (i,j) same))

/-- Read the fired paid graph in the original rectangular order.
The input occupies the reversed tail of the actual bent state. -/
def completedComparisonTable (i j : Slot) (same : kind i = kind j) :
    Matrix (Fin (compare[i,j,same]).1.arity → Colour) (Fin (roster.encoding i).arity → Colour) P.field.K :=
  fun y x => ((owner[i,j,same]).firedPayment.placed.table) (Fin.append y (x ∘ Fin.rev)) Fin.elim0

/-- Evaluating the same old pins cancels the completion and
vacuum choices up to their exact paid field factor. -/
theorem completedComparisonTable_crossMul (i j : Slot) (same : kind i = kind j) :
    ((compare[i,j,same]).2.scale : P.field.K) • roster.completedComparisonTable coupons i j same =
      ((owner[i,j,same]).firedPayment.scale : P.field.K) • (compare[i,j,same]).2.placed.table := by
  ext y x
  let first := roster.encoding i
  let last := (compare[i,j,same]).1
  let prior := (compare[i,j,same]).2
  let owner := owner[i,j,same]
  have paid := congrArg (fun T : Matrix (Fin (last.arity+first.arity) → Colour) (Fin 0 → Colour) P.field.K =>
      T (Fin.append y (x ∘ Fin.rev)) Fin.elim0) owner.firedPayment_table
  change (prior.scale : P.field.K) * owner.firedPayment.placed.table (Fin.append y (x ∘ Fin.rev)) Fin.elim0 =
    (owner.firedPayment.scale : P.field.K) * prior.bend.placed.table (Fin.append y (x ∘ Fin.rev)) Fin.elim0 at paid
  rw [NativePacketCut.PaidMap.bend_table] at paid
  exact paid

/-- Both encoded incidence inclusions are exactly the same
ones after the completed owner and its two vacua are fired. -/
theorem completedComparisonTable_map (i j : Slot) (same : kind i = kind j) :
    let first := roster.encoding i
    let last := (compare[i,j,same]).1
    ((roster.completedComparisonTable coupons i j same).map embed) =
      (embed ((owner[i,j,same]).firedPayment.scale : P.field.K) *
        (↑(last.encoded.cut.gauge / first.encoded.cut.gauge) : ℂ)) •
          (last.ambientInclusion * first.ambientInclusionᴴ) := by
  intro first last
  let prior := (compare[i,j,same]).2
  let owner := owner[i,j,same]
  let table := roster.completedComparisonTable coupons i j same
  have cross := roster.completedComparisonTable_crossMul coupons i j same
  have original := first.compare_table_map last
  ext y x
  have scale := (map_ne_zero embed).mpr prior.scale.ne_zero
  have paid := congrArg (fun T : Matrix (Fin last.arity → Colour) (Fin first.arity → Colour) P.field.K =>
    embed (T y x)) cross
  have read := congrArg (fun T : Matrix (Fin last.arity → Colour) (Fin first.arity → Colour) ℂ => T y x) original
  simp only [Matrix.smul_apply,smul_eq_mul,map_mul,Matrix.map_apply] at paid read ⊢
  apply mul_left_cancel₀ scale
  change embed (prior.scale : P.field.K) * embed (table y x) = _
  rw [show embed (prior.scale : P.field.K) * embed (table y x) =
    embed (owner.firedPayment.scale : P.field.K) * embed (prior.placed.table y x) from paid]
  let a := embed (prior.scale : P.field.K)
  let b := embed (owner.firedPayment.scale : P.field.K)
  let g := (↑(last.encoded.cut.gauge / first.encoded.cut.gauge) : ℂ)
  let coordinate := (last.ambientInclusion * first.ambientInclusionᴴ) y x
  rw [show embed (prior.placed.table y x) = a * g * coordinate from read]
  change b * (a*g*coordinate) = a*(b*g*coordinate)
  ring

variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  (src dst : E → V) (input output : E → Slot)
  (compatible : ∀ e, kind (input e) = kind (output e))

local notation "before[" e "]" => NativeSourceOneRoster.encoding roster (input e)
local notation "after[" e "]" => Sigma.fst (NativeSourceOneRoster.comparison roster (input e) (output e) (compatible e))
local notation "raw[" e "]" => NativeOriginalSegment.Index (original (kind (input e)))
local notation "beforePins[" e "]" => (Fin (NativeSourceOneEncoding.arity before[e]) → Colour)
local notation "afterPins[" e "]" => (Fin (NativeSourceOneEncoding.arity after[e]) → Colour)
local notation "paid[" e "]" =>
  EntranceCompletion.firedPayment (NativeSourceOneRoster.entranceCompletion roster coupons
    (Sum.inr (Subtype.mk (input e,output e) (compatible e))))

end SymPlGH.TwoSorted.NativeSourceOneRoster
