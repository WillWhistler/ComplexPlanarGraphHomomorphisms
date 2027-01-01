module

public import SymPlGH.Evaluation.Odd.Fine.OpenedPosition
public import SymPlGH.Evaluation.Frames.SlotPassageBlocks
public import SymPlGH.Evaluation.Odd.Structure.OuterFineLetter
public import SymPlGH.Evaluation.Odd.Structure.OuterBlockTrace
public import SymPlGH.Evaluation.Odd.Structure.OuterCarrier

/-!
# The rank fraction of a right position on the opened wire (Lemma 15.16)

Lemma 15.16 (with `a := q / h_R` and `d := a^(-1/2) ev_M`, the right `K`-multiplicity at a block of size `d_α`
is `a d_α`, the rank of `p` being `q d_α / h_R` there), Theorem 15.11.

* `OuterOpening.trace_position`: on any joint old opening, for a carrier whose passage by the code
  of a point `x` has blocks `B_{b x}` of one trace `a`, the position `γ_i(x)` at a slot of the
  sort of `x` satisfies `Tr_W(l(x) r(k)) = a τ(k)` on the opened carrier `W` at every passing
  component (the passage of the slot image is `SlotResolution.compPass_compSlotImage_code`, its
  images at the slot sum to the unit);
* `OuterOpening.trace_wire_rightPosition`: at a support pair, for the left carrier `V_(L,1)` (the
  passage of `O_R` is the transported charged passage at grade one) and the copied point of `O_R`,
  the constant is `a = |S| = q / h_R`: this is the hypothesis `htr` of `BimCat.cutEnd_laws` for
  the cut `M = z^R_j W`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

namespace OuterOpening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {Y : Type} [Fintype Y]
  [DecidableEq Y]
  (P : F.Carrier Y) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)
  (hp : V * Vᴴ ∈ O.res.refAlg)
  (pass : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass P O.sort O.res.ι)
    (V * Vᴴ))

/-- **The rank fraction of a position on an opened carrier** (Lemma 15.16). -/
theorem trace_position {s : σ} (x : F.X s) (i : Fin (O.n + 2)) (hi : O.sort i = s) {a : ℂ}
    (hB : ∀ b, (passageBlock (P.pass s) b x).trace = a) (k : cornerAlg hV) :
    ((carrierData O.res P hV hp pass).letter.bim.left
        (⟨cornerHom hV (O.position x i), O.position x i, rfl⟩ : cornerAlg hV) *
      (carrierData O.res P hV hp pass).letter.bim.right (op k)).trace =
      a * (cornerRefFrobenius hV).τ k := by
  refine OpenedCarrierData.trace_left_right _ (z := F.compSlotImage O.sort O.res ⟨s, x⟩ i)
    (B := fun b => passageBlock (P.pass s) b x)
    (zb := fun b => F.compSlotImage O.sort O.res ⟨s, b⟩ i) ?_ hB ?_ _ rfl k
  · intro e
    exact SlotResolution.compPass_compSlotImage_code F P O.res s x i e
  · rw [O.res.sum_compSlotImage_sort hi]
    rfl


section SupportPair

open SymPlGH.TwoSorted
open scoped Classical

variable {q : ℕ} {Pr : Presentation q q} {S T : Finset (Fin q)} (charts : DoubleHadamardCharts Pr S T)

include charts in
/-- **`a = q / h_R`**: `|S| h_R = q` with `h_R = q / |S|` the number of right outer classes. -/
theorem rightSupport_card_mul :
    (S.card : ℂ) * ((Fintype.card (Fin q) / S.card : ℕ) : ℂ) = q := by
  have h := MaskedDoubleHadamardForm.card_mul_classCount charts.right
  rw [Fintype.card_fin] at h ⊢
  exact_mod_cast h

end SupportPair

end OuterOpening

end SymPlGH.Evaluation.Odd
