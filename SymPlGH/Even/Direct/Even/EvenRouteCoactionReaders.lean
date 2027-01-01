module

public import SymPlGH.Even.Direct.Even.EvenRouteCoaction
public import SymPlGH.Even.Direct.Even.EvenRouteCodeInputs
public import SymPlGH.Evaluation.Odd.Fine.ScaledBank
public import SymPlGH.Evaluation.Frames.PointReader
public import SymPlGH.Even.Direct.Even.EvenCodeCoproducts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The coactions of point readers, constant readers and actions

See Lemmas 13.19 and 13.23 (the opened points) and Section 14.

Three ways in which the coaction of a reader is a member of the bank at the ports of a code placement and
a letter placement (`CoactionPorts`), from members at those ports:

* `coactionPorts_of_action`: the reader is Hermitian and its left action `e_x ⊗ y ↦ ρ_x y`
  (`leftActionMatrix`) is a member; the coaction is the adjoint of the action.
* `coactionPorts_pointReader`: the point reader of a carrier at a point `p` (`Carrier.pointReader`, the
  blocks of the passage at the output `p`), when the passage of the code through the carrier and the
  state `e_p` of the point (`codePointColumn`) are members; the coaction is the adjoint of the passage
  after the state `e_p` beside the letter.
* `coactionPorts_constReader`: the constant reader `[x = p] I` when the state `e_p` is a member; the
  coaction is `e_p` beside the identity of the letter.

`CoactionPorts`: the coaction is a member at the ports of the two placements; `CoactionPorts.mem` reads it
at their words (`PortPlacement.mem_word_in`, `PortPlacement.mem_pair_out`). `coactionMem_localExt`: a member
of the residue palette is a member of the local palette with extended coefficients.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

namespace PortPlacement

variable {I : Type} [Fintype I] [DecidableEq I]

end PortPlacement

section Generic

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The coaction of a reader is a member at the ports** of the code placement and of the letter
placement Lemma 13.19. -/
def CoactionPorts (codePl : PortPlacement R X) (L : PortPlacement R Y) (ρ : X → Matrix Y Y ℂ) : Prop :=
  SymPlGH.Evaluation.Frames.coactionMatrix ρ ∈ R.currentCodeMapBank L.shore
    (Fin.append codePl.shore L.shore) L.current (Fin.append codePl.current L.current) L.chart
    (orderedProductChart codePl.chart L.chart)

/-- **A coaction member at the ports is a member at the words.** -/
theorem CoactionPorts.mem {codePl : PortPlacement R X} {L : PortPlacement R Y} {ρ : X → Matrix Y Y ℂ}
    (h : CoactionPorts codePl L ρ) : CoactionMem codePl L ρ :=
  L.mem_word_in (codePl.mem_pair_out L h)

/-- The state of a point `p` of a code: the column `e_p`. -/
def codePointColumn (p : X) : Matrix X Unit ℂ := Matrix.of fun x _ => if x = p then 1 else 0

/-- **A state after a placed letter**: `e` after the identity of `L`, as a map from `L`. -/
theorem mem_stateRight (L : PortPlacement R Y) {b : ℕ} {w : Fin b → Bool} {t : Fin b → R.PortCurrent}
    {J : Matrix (Fin b → Fin q ⊕ Fin q) X ℂ} {e : Matrix X Unit ℂ}
    (he : e ∈ R.currentCodeMapBank (fun i : Fin 0 => i.elim0) w 0 t (emptyChart q) J) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ e).submatrix id (fun y => (y, ())) ∈
      R.currentCodeMapBank L.shore (Fin.append L.shore w) L.current (Fin.append L.current t) L.chart
        (orderedProductChart L.chart J) := by
  have h := R.currentCodeMapBank_parallel L.wire he
  have k := R.currentCodeMapBank_recastCuts (u' := L.shore) (v' := Fin.append L.shore w) (p' := L.current)
    (q' := Fin.append L.current t) (A' := L.chart) (B' := orderedProductChart L.chart J) h
    (rfl : L.n = L.n + 0) rfl
    (by rw [Fin.append_right_nil _ _ rfl]; rfl) rfl
    (by rw [Fin.append_right_nil _ _ rfl]; rfl) rfl
    (Equiv.prodPUnit Y).symm (Equiv.refl _)
    (by
      ext z y
      change L.chart _ y * 1 = L.chart z y
      rw [mul_one]
      rfl)
    (by ext; rfl)
  exact k

/-- **A state before a placed letter**: `e` before the identity of `L`, as a map from `L`. -/
theorem mem_stateLeft (L : PortPlacement R Y) {b : ℕ} {w : Fin b → Bool} {t : Fin b → R.PortCurrent}
    {J : Matrix (Fin b → Fin q ⊕ Fin q) X ℂ} {e : Matrix X Unit ℂ}
    (he : e ∈ R.currentCodeMapBank (fun i : Fin 0 => i.elim0) w 0 t (emptyChart q) J) :
    (e ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix id (fun y => ((), y)) ∈
      R.currentCodeMapBank L.shore (Fin.append w L.shore) L.current (Fin.append t L.current) L.chart
        (orderedProductChart J L.chart) := by
  have h := R.currentCodeMapBank_parallel he L.wire
  have k := R.currentCodeMapBank_recastCuts (u' := L.shore) (v' := Fin.append w L.shore) (p' := L.current)
    (q' := Fin.append t L.current) (A' := L.chart) (B' := orderedProductChart J L.chart) h
    (Nat.zero_add L.n).symm rfl
    (by rw [Fin.append_left_nil _ _ rfl]; rfl) rfl
    (by rw [Fin.append_left_nil _ _ rfl]; rfl) rfl
    (Equiv.punitProd Y).symm (Equiv.refl _)
    (by
      ext z y
      change 1 * L.chart _ y = L.chart z y
      rw [one_mul]
      refine congrArg (fun w => L.chart w y) ?_
      funext i
      show z _ = z i
      exact congrArg z (Fin.ext (by simp)))
    (by ext; rfl)
  exact k

/-- **The coaction of a constant reader** (Lemma 13.19): the reader `[x = p] I` has the coaction
`e_p` before the identity of the letter, a member when the state `e_p` is. -/
theorem coactionPorts_constReader (codePl : PortPlacement R X) (L : PortPlacement R Y) (p : X)
    (point : codePointColumn p ∈ R.currentCodeMapBank (fun i : Fin 0 => i.elim0) codePl.shore 0
      codePl.current (emptyChart q) codePl.chart) :
    CoactionPorts codePl L (fun x => if x = p then 1 else 0) := by
  unfold CoactionPorts
  have h := mem_stateLeft L point
  convert h using 1
  ext ⟨x, y'⟩ y
  by_cases hx : x = p <;> by_cases hy : y' = y <;>
    simp [SymPlGH.Evaluation.Frames.coactionMatrix, codePointColumn, Matrix.kroneckerMap_apply, hx, hy]

/-- **The coaction of a point reader** (Lemmas 13.19 and 13.23): the coaction of the blocks of the passage
of a code through a carrier at the output `p` is the adjoint of the passage after the state `e_p` beside
the letter, a member when the passage and the state are members and the bank is closed under adjoints. -/
theorem coactionPorts_pointReader (adj : R.AdjointClosed) {σ : Type} [Fintype σ] [DecidableEq σ]
    {F : CodeFamily σ} (P' : F.Carrier Y) (s : σ) (p : F.X s) (flips : F.PointFlips s p)
    (codePl : PortPlacement R (F.X s)) (L : PortPlacement R Y)
    (pass : P'.pass s ∈ R.currentCodeMapBank (Fin.append codePl.shore L.shore) (Fin.append L.shore codePl.shore)
      (Fin.append codePl.current L.current) (Fin.append L.current codePl.current)
      (orderedProductChart codePl.chart L.chart) (orderedProductChart L.chart codePl.chart))
    (point : codePointColumn p ∈ R.currentCodeMapBank (fun i : Fin 0 => i.elim0) codePl.shore 0
      codePl.current (emptyChart q) codePl.chart) :
    CoactionPorts codePl L (P'.pointReader s p flips).proj := by
  unfold CoactionPorts
  have h := R.currentCodeMapBank_series (by convert orderedProductChart_isometry L.chart codePl.chart L.iso codePl.iso)
    (mem_stateRight L point) (adj pass)
  convert h using 1
  ext ⟨j, y⟩ z
  have herm := congrFun (congrFun ((P'.magic s).hermitian p j).eq y) z
  rw [Matrix.conjTranspose_apply] at herm
  simp only [SymPlGH.Evaluation.Frames.coactionMatrix, CodeFamily.Carrier.pointReader, Matrix.of_apply,
    Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply, Matrix.one_apply, codePointColumn,
    Fintype.sum_prod_type, Matrix.conjTranspose_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [← herm]
  rfl

end Generic

section Transfer

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {Ex : ExactFieldPresentation} (period : ℕ) (lift : P.field.K →+* Ex.K)
  (keepLift : ∀ z, Ex.complexEmbedding (lift z) = P.field.complexEmbedding z)

/-- Loosening an appended current family loosens both parts. -/
theorem loosenCurrent_comp_append {a b : ℕ} (cp : Fin a → R.PortCurrent) (lp : Fin b → R.PortCurrent) :
    R.loosenCurrent period ∘ Fin.append cp lp =
      Fin.append (R.loosenCurrent period ∘ cp) (R.loosenCurrent period ∘ lp) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

include keepLift in
/-- **A coaction member of the residue palette is a member of the local palette with extended
coefficients** (Sections 14 and 15): at placements of the local palette whose currents are the loosened
currents of the residue member. -/
theorem coactionMem_localExt (codeLoc : PortPlacement (localExt R period lift) X)
    (LLoc : PortPlacement (localExt R period lift) Y) {ρ : X → Matrix Y Y ℂ}
    (cp : Fin codeLoc.n → R.PortCurrent) (lp : Fin LLoc.n → R.PortCurrent)
    (hc : codeLoc.current = R.loosenCurrent period ∘ cp) (hl : LLoc.current = R.loosenCurrent period ∘ lp)
    (h : SymPlGH.Evaluation.Frames.coactionMatrix ρ ∈ R.currentCodeMapBank LLoc.shore
      (Fin.append codeLoc.shore LLoc.shore) lp (Fin.append cp lp) LLoc.chart
      (orderedProductChart codeLoc.chart LLoc.chart)) :
    CoactionMem codeLoc LLoc ρ := by
  apply CoactionPorts.mem
  have k := ResiduePalette.currentCodeMapBank_coefficientExtend lift keepLift
    (R.currentCodeMapBank_phaseLoosened period h)
  unfold CoactionPorts
  rw [hc, hl, ← loosenCurrent_comp_append]
  exact k

end Transfer

end SymPlGH.Record.Direct
