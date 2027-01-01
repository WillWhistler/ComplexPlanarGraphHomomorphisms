module

public import SymPlGH.Paper.Section14PlusDiscFamilyMapCost
public import SymPlGH.Paper.Section14RecordRotSidesPieces
public import SymPlGH.Paper.Section14RecordProgramOpsGuard

/-! The cost invariant for applied maps along the run (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked


section Run
variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- A move only applies maps within the cost allowance. -/
def MoveSpecMaps (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
    ∀ r', op r d = some r' → MapsGrow r r'

variable {D K Kt letters decs PM}

theorem MoveSpecMaps.shaped {kind : MoveKind} {op : Record → ℕ → Option Record}
    (h : MoveSpecMaps D K Kt letters decs PM kind op) :
    MoveSpecMaps D K Kt letters decs PM kind (shapedOp op) := by
  intro x r d hr ha r' h'
  rw [hr.shapedOp] at h'
  exact h x r d hr ha r' h'

theorem runMoves_mapsPaid {select : Record → Option (ℕ × ℕ)} {ops : MoveKind → Record → ℕ → Option Record}
    (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecMaps D K Kt letters decs PM kind (ops kind)) (x : Input D) :
    ∀ (f : ℕ) (r : Record), Holds D K Kt letters decs PM x r → MapsPaid r.exprs →
      (∀ r' ∈ (runMoves select ops f r).1, MapsPaid r'.exprs) ∧
      ∀ r', (runMoves select ops f r).2 = some r' → MapsPaid r'.exprs := by
  intro f
  induction f with
  | zero =>
      intro r _ hds
      refine ⟨by simp [runMoves], fun r' h => ?_⟩
      simp only [runMoves, Option.some.injEq] at h
      exact h ▸ hds
  | succ f ih =>
      intro r hs hds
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
        · have hh := hm kind x r d hs ha
          rw [hop] at hh
          have hds' := (hd kind x r d hs ha r' hop).paid hds
          obtain ⟨i1, i2⟩ := ih r' hh.1 hds'
          simp only [runMoves, hselr, hkind, hop]
          refine ⟨fun r'' hr'' => ?_, i2⟩
          rcases List.mem_cons.1 hr'' with rfl | hr''
          · exact hds'
          · exact i1 r'' hr''


namespace Section14Pieces

variable (S : Section14Pieces D)

/-- The two facts about the implementation used in the run induction. -/
structure MapCosts : Prop where
  entrance : ∀ x, MapsPaid (S.entrance x).exprs
  moves : ∀ kind, MoveSpecMaps D S.K S.Kt S.letters S.decs S.PM kind (S.ops kind)

theorem mapsPaid_records (h : S.MapCosts) (x : Input D) :
    ∀ r ∈ (S.run x).records, MapsPaid r.exprs := by
  intro r hr
  simp only [Section14Pieces.run, recordRun] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h.entrance x
  · exact (runMoves_mapsPaid (selectMove_spec D S.K S.Kt S.letters S.decs S.PM)
      S.moves h.moves x (edges D x / 2) _ (S.runState_entrance x).1.1 (h.entrance x)).1 r hr

theorem outcome_mapsPaid (h : S.MapCosts) {x : Input D} {r : Record} {root : ℕ}
    (ho : (S.run x).outcome = some (r, root)) : MapsPaid r.exprs := by
  obtain ⟨-, -, h3, -⟩ := S.run_spec
  obtain ⟨-, -, -, -, hmem, -⟩ := h3 x r root ho
  exact S.mapsPaid_records h x r hmem

end Section14Pieces
end Run


end SymPlGH.Paper.Section14Record
