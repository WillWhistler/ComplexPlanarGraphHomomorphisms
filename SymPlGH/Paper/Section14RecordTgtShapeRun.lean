module

public import SymPlGH.Paper.Section14RecordRunFoldCoverNodeShape
public import SymPlGH.Paper.Section14RecordFormCodesTargets

/-!
# The shape of the expressions for their targets along the run (proof of Lemma 14.23, Section 14.10)

`MoveSpecTgtShape kind op`: at a record of the run whose expressions have the shape for their targets
(`ExprsTgtShape`), where the configuration of the move applies, the record that the move produces has the same
property. From a record of the run with this property, every record written by moves that keep it, and the last
record, have it (`runMoves_tgtShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Pd : PlusData} {Cat : PlusCatalogue Pd}

/-- **The moves keep the shape of the expressions for their targets**: from a record of the run whose expressions
have it, every record written and the last record have it. -/
theorem runMoves_tgtShape {select : Record → Option (ℕ × ℕ)} {ops : MoveKind → Record → ℕ → Option Record}
    (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops)
    (hmr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (x : Input D) :
    ∀ (f k : ℕ) (r : Record), RunStateCoverN D K Kt letters decs PM Cat x k r → ExprsTgtShape r.exprs →
      (∀ r' ∈ (runMoves select ops f r).1, ExprsTgtShape r'.exprs) ∧
      ∀ r', (runMoves select ops f r).2 = some r' → ExprsTgtShape r'.exprs := by
  intro f
  induction f with
  | zero =>
      intro k r _ hds
      refine ⟨by simp [runMoves], fun r' h => ?_⟩
      simp only [runMoves, Option.some.injEq] at h
      exact h ▸ hds
  | succ f ih =>
      intro k r hs hds
      rcases hselr : select r with _ | ⟨c, d⟩
      · simp only [runMoves, hselr]
        refine ⟨by simp, fun r' h => ?_⟩
        simp only [Option.some.injEq] at h
        exact h ▸ hds
      · obtain ⟨kind, hcode, ha⟩ := hsel.1 r c d hselr
        have hkind : MoveKind.ofCode c = kind := by rw [← hcode, MoveKind.ofCode_code]
        rcases hop : ops kind r d with _ | r'
        · simp only [runMoves, hselr, hkind, hop]
          exact ⟨by simp, by simp⟩
        · have hs' := hs.step (hm kind) (hmp kind) (hd kind) hc (hmr kind) ha hop
          have hds' := hd kind x r d hs.1.1 ha hds r' hop
          obtain ⟨i1, i2⟩ := ih (k + 1) r' hs' hds'
          simp only [runMoves, hselr, hkind, hop]
          refine ⟨fun r'' hr'' => ?_, i2⟩
          rcases List.mem_cons.1 hr'' with rfl | hr''
          · exact hds'
          · exact i1 r'' hr''

end Run

end SymPlGH.Paper.Section14Record
