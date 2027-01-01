module

public import SymPlGH.Paper.Section15DualsPrintedWire
public import SymPlGH.Paper.Section15Footnotes

/-!
# Lemma 15.38 ((7g) Strings), the duals as printed

The wires of the duals clause of Lemma 15.38 (`SideWire d false`) are read on boundaries whose terminals carry the
currents of the legs. Each is a wire with currents that the fine classes of rows pass as Lemma 15.31 requires
(`SideWire.toC`): the passage is realisable at the currents, unitary, carries `𝟙` across and respects the product, and
its mate is realisable at the reversed opposite currents and passes the cup with it.

* `SideWire.toC`: a wire of the duals clause as a wire of Lemma 15.31;
* `lemma_15_38_printed`: **Lemma 15.38**, with the duals clause as printed;
* `lemma_15_38_duals_neutral`: Lemma 15.31 applied to the wires of the duals clause.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.Section15Steps MarkedRectangularOperator
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {Sx Tx : Finset (Fin q)} {X : SupportFinePalette Hc Sx Tx}
  {CR : MaskedHadamardClassNumbering Hc Sx} {CL : MaskedHadamardClassNumbering Hcᵀ Tx} {d : FineCodeData X CR CL}
  {b : Bool}

namespace SideWire

/-- The passage of the side `b` of a wire of the duals clause, as a family over the two sides. -/
def passFamily (W : SideWire d b) : ∀ b' : Bool, Matrix (W.Tw × fineWire d b') (fineWire d b' × W.Tw) ℂ :=
  fun b' => if h : b = b' then h ▸ W.pass else 0

theorem passFamily_self (W : SideWire d b) : W.passFamily b = W.pass := by
  simp [passFamily]

/-- **A wire of the duals clause is a wire that the fine classes of the side pass as Lemma 15.31 requires**, read
on its boundary with the currents: the passage is realisable at the currents `cur`, unitary, carries `𝟙` across and
respects the product `μ`; its mate is realisable at the reversed opposite currents and passes the cup of the wire with
it. -/
def toC (W : SideWire d b) : FineSideWireC d b where
  len := W.len
  word := W.word
  cur := W.cur
  Tw := W.Tw
  chart := W.chart
  iso := W.iso
  wire := W.wire
  pass := W.passFamily
  pass_actual b' hb' := by rw [hb', W.passFamily_self]; exact W.pass_mem
  pass_unitary b' hb' := by rw [hb', W.passFamily_self]; exact ⟨W.passage.1, W.passage.2.1⟩
  pass_unit b' hb' := by rw [hb', W.passFamily_self]; exact passage_unit _ W.passage.2.2.2
  pass_mul b' hb' := by rw [hb', W.passFamily_self]; exact W.passage.2.2.1
  mate b' := SymPlGH.Paper.StepsDualYB.mate (W.passFamily b')
  mate_actual b' hb' := by rw [hb', W.passFamily_self]; exact W.mate_mem
  mate_cup b' hb' := by rw [hb', W.passFamily_self]; exact W.mate_cup

theorem toC_pass (W : SideWire d b) : W.toC.pass b = W.pass := W.passFamily_self

theorem toC_Tw (W : SideWire d b) : W.toC.Tw = W.Tw := rfl

theorem toC_cur (W : SideWire d b) : W.toC.cur = W.cur := rfl

/-- The transparent vector of a wire of the duals clause is transparent for its passage as a wire of Lemma 15.31. -/
theorem toC_transparent (W : SideWire d b) : Transparent (W.toC.pass b) W.vec := by
  rw [W.toC_pass]; exact W.vec_transparent

end SideWire

end Generic

section Rows

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

include lxfer xfer roots conj keep positive in
/-- **Lemma 15.38** ((7g) Strings), all clauses, the duals as printed: for `k = N + 1` numbers and a number `r`, the
passages `c_T` of the fine classes of rows through the strings returning to the place, with clauses (i) to (iii), the
junction at the place, the seeds and the host; and the duals: every string returning to the place, and every product
of such strings and of their duals, is a wire that the fine classes of rows pass as Lemma 15.31 requires (a wire of
Lemma 15.31, read on its boundary with its currents, whose passage is the passage `c` of the product, made letter by
letter), with the product of the seeds and of their conjugates as its transparent vector. -/
theorem lemma_15_38_printed_core (N : ℕ) (r : Fin (N + 1)) :
    -- (i) to (iii), the junction at the place, the seeds and the host
    Corner.stringPassages_statement M (N + 1) r d (Corner.transferPass M (N + 1) r) ∧
    -- the duals
    ∀ w : Corner.StringWord,
      (Corner.StringWord.wire M lxfer xfer roots conj keep positive d N r w).toC.pass false =
          (Corner.StringWord.wire M lxfer xfer roots conj keep positive d N r w).pass ∧
        Corner.StringWord.seed M lxfer xfer roots conj keep positive d N r w ≠ 0 ∧
        Transparent ((Corner.StringWord.wire M lxfer xfer roots conj keep positive d N r w).toC.pass false)
          (Corner.StringWord.seed M lxfer xfer roots conj keep positive d N r w) := by
  refine ⟨(lemma_15_38 M lxfer xfer roots conj keep positive d N r).1, fun w => ?_⟩
  obtain ⟨-, hv, hne, htr, -⟩ := Corner.duals M lxfer xfer roots conj keep positive d N r w
  exact ⟨SideWire.toC_pass _, hne, by rw [SideWire.toC_pass]; exact htr⟩

include lxfer xfer roots conj keep positive in
/-- **Lemma 15.31 at the wires of the duals clause of Lemma 15.38**: for every product `w` of strings returning to the
place and of their duals, every realisable nonzero vector `v` of its wire and every string of fine classes of rows and
their duals, (15.keeps) and (15.neutral) hold for the part of grade zero, the seed being the transparent vector. -/
theorem lemma_15_38_duals_neutral (N : ℕ) (r : Fin (N + 1)) (w : Corner.StringWord)
    (v : (Corner.StringWord.wire M lxfer xfer roots conj keep positive d N r w).Tw → ℂ)
    (real : (Matrix.of fun t (_ : Unit) => v t) ∈ M.X.palette.currentCodeMapBank Fin.elim0
      (Corner.StringWord.wire M lxfer xfer roots conj keep positive d N r w).word Fin.elim0
      (Corner.StringWord.wire M lxfer xfer roots conj keep positive d N r w).cur emptyPacketChart
      (Corner.StringWord.wire M lxfer xfer roots conj keep positive d N r w).chart)
    (hv : v ≠ 0) (L : List FineLetter) (hL : ∀ l ∈ L, l.1 = false) (Pz : GradeZeroString d L) :
    KeepsPart Pz.P (stringPass d (Corner.StringWord.wire M lxfer xfer roots conj keep positive d N r w).toC.pass L) ∧
      NeutralRelation Pz.P
        (stringPass d (Corner.StringWord.wire M lxfer xfer roots conj keep positive d N r w).toC.pass L) v := by
  obtain ⟨-, hd⟩ := lemma_15_38_printed_core M lxfer xfer roots conj keep positive d N r
  obtain ⟨-, hne, htr⟩ := hd w
  exact lemma_15_31_printedC.1 false (Corner.StringWord.wire M lxfer xfer roots conj keep positive d N r w).toC v real
    hv ⟨_, hne, htr⟩ L hL Pz

end Rows

end SymPlGH.Paper.Section15Steps
