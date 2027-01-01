module

public import SymPlGH.Hardness.Sorted.ThreadPumpAtom
public import SymPlGH.Hardness.Sorted.PumpOne
public import SymPlGH.Problem.Native.NativePhaseCycleUniform

@[expose] public section

attribute [local simp] Function.swap

/-!
# Theorems 28.6 and 29.2 at one gadget

See Lemma 29.5. The per-gadget clause
`ThreadClause` holds given the two statements about the frame of the pump
palette of a drawn threaded atom (`threadClause_of`): the chart of the
positive points of the frame (`ThreadChartHyp`) and the Cycles hypotheses of
the classes built on its tied binaries (`ThreadCyclesHyp`). Both are stated
for the palette `pumpPal a ρ T` of an atom `T` with the data of its drawing
(`AtomPremise`): the lift of the sorted edge, the widths, the labels, and
drawings of `T` and of its conjugate mirror over the standard four tables
(the core, its conjugate, the column tie, the block tie).

* The atom, the threading identities with the compression, and the drawings:
  `exists_threadedAtom`.
* The exact field of the palette with the bit edge (`exists_pumpPalette_field`)
  and the uniform half point (`half_of_bitEdge`).
* `threadedInClass_of_frame` at `pumpPal`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.ThreadClauseProof

open Channel Cycles
open PlanarHom.Boolean (Cube)
open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Structure.Rectangular
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.IsingProbes SymPlGH
open ThreadPumpAtom
open scoped ComplexConjugate Matrix

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-! ### The widths of a periodic lift -/

/-- The class widths of a periodic lift are its row and column sizes. -/
theorem widths_of_lift {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K}
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
    (D : TwinPhaseCompletionData F l r P.order P.order) (hleft : D.leftClass = P.rowClass)
    (hright : D.rightClass = P.colClass) (s : Fin 2) (c : Fin P.order) :
    Nat.card {x : crossDomains l r s // D.quotientClass x.val = c} = ![P.rowSize, P.colSize] s := by
  fin_cases s
  · have e : {i : Fin l // P.rowClass i = c} ≃ {x : crossDomains l r 0 // D.quotientClass x.val = c} :=
      (TwinPhaseCompletionData.leftDomainEquiv l r).subtypeEquiv fun i => by
        simp [TwinPhaseCompletionData.quotientClass, phasedBlockClass, hleft]
    exact (Nat.card_congr e).symm.trans ((Nat.card_eq_fintype_card).trans (P.row_card c))
  · have e : {j : Fin r // P.colClass j = c} ≃ {x : crossDomains l r 1 // D.quotientClass x.val = c} :=
      (TwinPhaseCompletionData.rightDomainEquiv l r).subtypeEquiv fun j => by
        simp [TwinPhaseCompletionData.quotientClass, phasedBlockClass, hright]
    exact (Nat.card_congr e).symm.trans ((Nat.card_eq_fintype_card).trans (P.col_card c))

/-! ### The standard tables -/

/-- The four tables of the threaded drawings: the core, its conjugate, the
column tie, the block tie. -/
def stdTables {q k e a : ℕ} {lab : Fin q ≃ Lab k e × Fin a} {ρ : Fin e → ℝ} (K : Matrix (Fin q) (Fin q) ℂ)
    (Rc : RatioCube lab ρ K) : Fin 4 → Matrix (Fin q) (Fin q) ℂ :=
  ![K, fun i j => conj (K i j), fun i j => if Rc.cls i = Rc.cls j then 1 else 0, Pump.blockTie lab]

/-- Their charges. -/
def stdCharge : Fin 4 → ℤ := ![1, -1, 0, 0]

/-- The conjugate partners of the standard kinds. -/
def stdMirror : Fin 4 → Fin 4 := ![1, 0, 2, 3]

/-! ### The hypotheses on the frame -/

/-- **The data of a drawn threaded atom** over the palette field `F`: the
twin-phase lift of a sorted edge over `F₀` (embedded in `F`), nonzero `κ`,
the widths of the classes, nonhardness of the sorted edge, a ratio cube of
its core, the labels, the cube colours, the block, and drawings of `T` and of
its conjugate mirror over the standard tables. -/
def AtomPremise {e : ℕ} (F : ExactFieldPresentation) (a : ℕ) (ρ : Fin e → ℝ) (T : Cycles.Tensor e) :
    Prop :=
  ∃ (F₀ : ExactFieldPresentation) (old : F₀.K →+* F.K) (l r q : ℕ) (B : Fin l → Fin r → F₀.K)
    (D : TwinPhaseCompletionData F₀ l r q q) (κ : F₀.K) (w : Fin 2 → ℕ) (k : ℕ)
    (lab : Fin q ≃ Lab k e × Fin a)
    (Rc : RatioCube lab ρ (Matrix.of fun i j => F₀.complexEmbedding (D.core i j)))
    (d : ℕ) (cube : Fin d ≃ Cube e) (blk : Fin k) (S : D.PaidQuotientPump 0) (i₀ : Fin q),
    (∀ t, 0 < ρ t ∧ ρ t < 1) ∧
    (Matrix.of fun i j => F₀.complexEmbedding (D.core i j)).IsHadamard ∧
    RatioDiagonal (cubeR lab ρ) (Matrix.of fun i j => F₀.complexEmbedding (D.core i j)) ∧
    (∀ i j, D.core i j ^ D.period = 1) ∧ 0 < S.real_table i₀ i₀ ∧
    S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ ∧
    (∀ z, F.complexEmbedding (old z) = F₀.complexEmbedding z) ∧ κ ≠ 0 ∧
    (∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) * D.rightPhase y)) ∧
    (∀ s c, Nat.card {x : crossDomains l r s // D.quotientClass x.val = c} = w s) ∧
    (∀ s, w s ≠ 0) ∧ ¬ IsTuringHard (EdgeProblem.sorted F₀ B).member.2 ∧
    AtomDrawn D w lab (fun _ => ()) () (stdTables _ Rc) stdCharge stdSides cube blk T ∧
    AtomDrawn D w lab (fun _ => ()) () (stdTables _ Rc) stdCharge stdSides cube blk (Cycles.mirrorT T)

/-- **The chart of the frame** of the pump palette of a drawn atom, over a
conjugation-closed palette field with the uniform half point. -/
def ThreadChartHyp : Prop :=
  ∀ {e : ℕ} (F : ExactFieldPresentation) (a : ℕ) (ρ : Fin e → ℝ) (T : Cycles.Tensor e),
    (∀ z ∈ coeffField F, conj z ∈ coeffField F) →
    (∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pumpPal a ρ T n → ∀ l : List (Cube e),
      l.length = n → f l ∈ coeffField F) →
    uniformHalfIsingKernel F.K e ∈ matrixAllOnesComponent (frameZero F (pumpPal a ρ T)) frameZero_ones →
    AtomPremise F a ρ T →
    ∀ Q : CubeMatrix e ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈ matrixAllOnesComponent (frameZero F (pumpPal a ρ T)) frameZero_ones →
      ∃ (σ : Fin e → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
        ∀ x y, (Q x y : ℝ) = c * PlanarHom.Boolean.tensor σ x y

/-- **The Cycles hypotheses** of the classes on the tied binaries of the frame
of the pump palette of a drawn atom on a cube with at least one bit. -/
def ThreadCyclesHyp : Prop :=
  ∀ {e : ℕ} (F : ExactFieldPresentation) (a : ℕ) (ρ : Fin e → ℝ) (T : Cycles.Tensor e)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pumpPal a ρ T n → ∀ l : List (Cube e),
      l.length = n → f l ∈ coeffField F),
    0 < e → AtomPremise F a ρ T →
    ∀ (m : ℕ) (grp : Fin e → Fin m) (frame : TiedBinaryFrame grp F.K)
      (hframe : frame.matrices = frameZero F (pumpPal a ρ T)),
      FourLegCycles (PlaneClass.ofFrame F (pumpPal a ρ T) hS hpal frame hframe)

/-- **Thread and Lemma 29.5 at one gadget** (19.3, Lemma 29.5), given the chart
and the Cycles hypotheses of the frame of the pump palette. -/
theorem threadClause_of (chart : ThreadChartHyp) (hcycles : ThreadCyclesHyp) : ThreadClause := by
  intro l r F B P D κ hκ hper hcoup hleft hright scaled gauge notHard k e a lab ρ blk he hρ halgρ Rc hfix
    S i₀ hpos hcube t ht G hG hnz
  obtain ⟨-, -, had, tors⟩ := liftCore_laws P D hleft hright gauge
  have hK : (Matrix.of fun i j => F.complexEmbedding (D.core i j)).IsHadamard := by
    have e : (Matrix.of fun i j => F.complexEmbedding (D.core i j / ((1 : F.Kˣ) : F.K))) =
        Matrix.of fun i j => F.complexEmbedding (D.core i j) := by
      ext i j; simp
    rw [← e]; exact had
  have htors : ∀ i j, D.core i j ^ D.period = 1 := by
    intro i j; have := tors i j; rw [hper]; simpa using this
  have hk : 0 < k := Fin.pos blk
  have ha : 0 < a := Fin.pos (lab ⟨0, P.order_pos⟩).2
  let w : Fin 2 → ℕ := ![P.rowSize, P.colSize]
  have hw0 : w 0 ≠ 0 := P.rowSize_pos.ne'
  have hw1 : w 1 ≠ 0 := P.colSize_pos.ne'
  have hwid := widths_of_lift P D hleft hright
  obtain ⟨T, C, hC, hnzT, halgT, hI, hdr, hdrm⟩ := exists_threadedAtom F B P D hκ hper hleft scaled
    lab ρ blk hρ Rc ht G hG hnz w hw0 hw1 hwid (stdTables _ Rc) id rfl rfl rfl rfl stdCharge rfl rfl
    rfl rfl (fun _ => ()) () (fun _ => rfl) (Fintype.equivFin (Cube e)).symm stdMirror
    (fun j => by
      fin_cases j <;> funext i i' <;>
        simp [stdTables, stdMirror, Pump.conjTable, Pump.blockTie])
    (fun j => by fin_cases j <;> rfl) stdSides (fun _ => rfl) (fun j => by fin_cases j <;> rfl)
  obtain ⟨F', old, hold, hS, hpal, Dm, hDm⟩ := exists_pumpPalette_field F a ρ T halgT halgρ
  have premise : AtomPremise F' a ρ T :=
    ⟨F, old, l, r, P.order, B, D, κ, w, k, lab, Rc, _, _, blk, S, i₀, hρ, hK, hfix, htors, hpos, hcube,
      hold, hκ, scaled, hwid,
      fun s => by fin_cases s; exacts [hw0, hw1], notHard, hdr, hdrm⟩
  have half := half_of_bitEdge F' (pumpPal a ρ T) (bitEdge_mem_pumpPal a ρ T) ha.ne' hρ Dm hDm
  have hlog : ∀ i, Thread.logWeight ρ i ≠ 0 := by
    intro i
    simp only [Thread.logWeight, ne_eq, neg_eq_zero]
    exact (Real.log_neg (hρ i).1 (hρ i).2).ne
  exact threadedInClass_of_frame F' (pumpPal a ρ T) hS hpal half (chart F' a ρ T hS hpal half premise)
    (hcycles F' a ρ T hS hpal he premise) (threaded_mem_pumpPal a ρ T) hnzT hlog hC hI

end SymPlGH.Hardness.Sorted.ThreadClauseProof
