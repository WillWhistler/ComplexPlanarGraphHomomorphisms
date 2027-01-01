module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportClosed
public import SymPlGH.Evaluation.Odd.Record.Row.RowWalkFields
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeEval

/-!
# The rows of the visits of the walk of an island core

Lemma 14.37 (the walk of a core continues below the island core with the same
arms), Lemma 14.36, read in the labelled frame of Section 14.

The nodes of the walk of the text are nodes of its walk without islands (`RowVisits.no_island`): the walk without
islands enters every composite the walk with islands enters. The walk of a core from the second arm of a core whose row
is a node of the walk without islands, its closure no occurrence read at its outputs, reaches visits whose rows are
nodes of that walk (`coreReached_rowVisits`). So when the outputs of the nodes of the walk without islands have the
output letters of their expansions, the outputs of the left arms of the reached tensor products have the output
lengths of their nodes (`coreReached_outLen`, the premise `hlen` of `coreReached_outAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr OExpr CompressedExpansion)

section Rows

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel} {carries : Fin S.coupons → Bool}
  {island : CExpr S → Bool} {v₀ : RowVisit S H Z (fun z => (AL z).Sel) d}

/-- **The nodes of the walk of the text are nodes of its walk without islands.** -/
theorem RowVisits.no_island {v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (h : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v) :
    RowVisits code act inProgram outP ws AL HoutL carries (fun _ => false) v₀ v := by
  induction h with
  | root => exact RowVisits.root
  | compL _ hn hni ih => exact RowVisits.compL ih hn (by simp [(Bool.or_eq_false_iff.mp hni).2])
  | compR _ hn hni ih => exact RowVisits.compR ih hn (by simp [(Bool.or_eq_false_iff.mp hni).2])
  | tensorL _ hn ih => exact RowVisits.tensorL ih hn
  | tensorR _ hn ih => exact RowVisits.tensorR ih hn

end Rows

section Core

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {leafL : ℕ → Bool} {carries : Fin S.coupons → Bool}
  {v₀ : RowVisit S H (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d}

/-- **The rows of the visits of the walk of a core are nodes of the walk of the text without islands**, when the row
of the core is one and its closure is no occurrence read at its outputs. -/
theorem coreReached_rowVisits {v : CoreVisit.Of Wk} {cl U : CExpr S}
    (h₀ : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ v.row)
    (hn : v.row.node = .comp cl U) (hocc : occReadNode carries cl U = false) {w : CoreVisit.Of Wk}
    (hw : CoreReached Wk leafL carries (CoreVisit.armCR Wk v cl U) w) :
    RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ w.row := by
  induction hw with
  | root => exact RowVisits.compR h₀ hn (by simp [hocc])
  | compL _ hc hni ih => exact RowVisits.compL ih hc (by simp [(Bool.or_eq_false_iff.mp hni).2])
  | compR _ hc hni ih => exact RowVisits.compR ih hc (by simp [(Bool.or_eq_false_iff.mp hni).2])
  | tensorL _ hc ih => exact RowVisits.tensorL ih hc
  | tensorR _ hc ih => exact RowVisits.tensorR ih hc

/-- **The outputs of the left arms of the reached tensor products have the output lengths of their nodes** when the
outputs of the nodes of the walk of the text without islands have the output letters of their expansions, the root
expanding. -/
theorem coreReached_outLen (X : CompressedExpansion S) (D : (Fin N → Fin q) → Prop)
    (hroot : ∃ E ps, CExpr.expandVars X Wk.ws v₀.node = some (E, ps))
    (hlet : ∀ r, RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ r →
      ∀ z, D z → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws r.node = some (E, ps) →
        TSel.letters (r.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z) = E.2.1)
    {v : CoreVisit.Of Wk} {cl U : CExpr S}
    (h₀ : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries (fun _ => false) v₀ v.row)
    (hn : v.row.node = .comp cl U) (hocc : occReadNode carries cl U = false) :
    ∀ w f g, CoreReached Wk leafL carries (CoreVisit.armCR Wk v cl U) w → w.row.node = .tensor f g → ∀ z, D z →
      ((CoreVisit.armTL Wk w f g).row.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z).length =
        outLenC Wk.ws f := by
  intro w f g hw hnw z hz
  have hr := coreReached_rowVisits h₀ hn hocc (WalkVisits.tensorL hw hnw)
  obtain ⟨E, ps, hE⟩ := expands_of_rowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries
    (fun _ => false) X v₀ hroot _ hr
  have hl := hlet _ hr z hz hE
  have hE' : CExpr.expandVars X Wk.ws f = some (E, ps) := hE
  rw [← outLenC_spec X Wk.ws f hE', ← hl, List.length_map]

end Core

end SymPlGH.Evaluation.Odd.Record
