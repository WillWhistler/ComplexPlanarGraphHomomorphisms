module

public import SymPlGH.Paper.Section14RecordAssembly
public import SymPlGH.Paper.Section14RecordPlusPorts

/-!
# The closed record of the run, for the table (Lemmas 14.23 and 14.34)

Along the run of Lemma 14.23 the detached trees of the expressions stay small: the entrance has them small and every
move keeps them so (`Section14Pieces.detachedSmall_outcome`). The outcome of the run is printed by a program
(`Section14Pieces.runOutcomeProgram`). At the closed record of an outcome the facts that the expansion `D⁺` needs are
collected in `Section14Pieces.outcome_spec`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14OpenUnmarked

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Pd : PlusData} {Cat : PlusCatalogue Pd}

/-- **The moves keep the detached trees small**: from a record of the run with small detached trees, every record
written and the last record have small detached trees. -/
theorem runMoves_detached {select : Record → Option (ℕ × ℕ)} {ops : MoveKind → Record → ℕ → Option Record}
    (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hTg : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops)
    (hmr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecDetached D K Kt letters decs PM kind (ops kind)) (x : Input D) :
    ∀ (f k : ℕ) (r : Record), RunStateCoverN D K Kt letters decs PM Cat x k r → r.DetachedSmall (gsize D x) →
      (∀ r' ∈ (runMoves select ops f r).1, r'.DetachedSmall (gsize D x)) ∧
      ∀ r', (runMoves select ops f r).2 = some r' → r'.DetachedSmall (gsize D x) := by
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
        · have hs' := hs.step (hm kind) (hmp kind) (hTg kind) hc (hmr kind) ha hop
          have hds' := hd kind x r d hs.1.1 ha hds r' hop
          obtain ⟨i1, i2⟩ := ih (k + 1) r' hs' hds'
          simp only [runMoves, hselr, hkind, hop]
          refine ⟨fun r'' hr'' => ?_, i2⟩
          rcases List.mem_cons.1 hr'' with rfl | hr''
          · exact hds'
          · exact i1 r'' hr''

end Run

/-- A node of the expressions with items lies on the expressions. -/
theorem lt_length_of_exprLegs (K : RecordKit) (r : Record) {i : ℕ} {x : List Item × List Item}
    (h : r.exprLegs K i = some x) : i < r.exprs.length := by
  by_contra hi
  have hlen := length_legsFrom_ports K r.program [] r.exprs
  simp only [List.length_nil, Nat.zero_add] at hlen
  simp only [Record.exprLegs, List.getD_eq_getElem?_getD] at h
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

/-- **The content of a closed record with the invariants of the run** is a well-typed, covered node of the
expressions, a box on the empty string. -/
theorem content_of_closedRun (K : RecordKit) {r : Record} {root : ℕ}
    (h : RunInv K r) (hcl : r.IsClosed root) :
    r.rootNode < r.exprs.length ∧ (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [] := by
  obtain ⟨-, -, -, hfaces⟩ := hcl
  have hroot : r.rootNode = root := by simp [Record.rootNode, hfaces]
  obtain ⟨its, hlegs, hforall⟩ := h.contentItems ([], [], root) (by rw [hfaces]; exact List.mem_singleton_self _)
  have hits : its = [] := by
    simp only [Record.faceReading, List.reverse_nil, List.flatten_nil] at hforall
    exact List.forall₂_nil_left_iff.1 hforall
  subst hits
  simp only [List.flatten_nil] at hlegs
  have hlt : root < r.exprs.length := lt_length_of_exprLegs K r hlegs
  obtain ⟨src, tgt, hl, hs, ht, -⟩ := h.typed root hlt
  rw [hlegs] at hl
  simp only [Option.some.injEq, Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl⟩ := hl
  refine ⟨hroot ▸ hlt, ?_, ?_⟩
  · rw [hroot, ← hs]; simp [itemsWord]
  · rw [hroot, ← ht]; simp [itemsWord]

namespace Section14Pieces

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (S : Section14Pieces D)

/-- **The record of the entrance is a record of the run before any move.** -/
theorem runState_entrance (x : Input D) :
    RunStateCoverN D S.K S.Kt S.letters S.decs S.PM S.cat x 0 (S.entrance x) := by
  obtain ⟨hH, hq, hcount, hp, he, hplus⟩ := S.entrance_spec x
  have := edges_pos x
  exact ⟨⟨hH, by omega, by omega, by omega, by omega, fun h => by omega, hplus, S.entranceTgtShape x⟩,
    (S.entranceCover x).1, (S.entranceCover x).2.1, (S.entranceCover x).2.2.1, (S.entranceCover x).2.2.2⟩

/-- **Every record of the run has small detached trees** (fewer than `8|G|` nodes in every detached tree of its
expressions). -/
theorem detachedSmall_records (x : Input D) : ∀ r ∈ (S.run x).records, r.DetachedSmall (gsize D x) := by
  have h := runMoves_detached (selectMove_spec D S.K S.Kt S.letters S.decs S.PM) S.moves S.movesPlus S.movesTgtShape S.close
    S.movesRotSides S.movesDetached x (edges D x / 2) 0 (S.entrance x) (S.runState_entrance x) (S.entranceDetached x)
  intro r hr
  simp only [Section14Pieces.run, recordRun] at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact S.entranceDetached x
  · exact h.1 r hr

/-- **The outcome of the run is printed in polynomial time.** -/
theorem runOutcomeProgram : RunOutcomeProgram D S.run recordData := by
  obtain ⟨-, -, -, -, ⟨program, hprog⟩, -⟩ := S.run_spec
  exact ⟨program, hprog⟩

/-- **The closed record of an outcome of the run**, with what the expansion `D⁺` needs: it is closed, of value
`Z_W(G,w) = n^q Z(D)`, within the bounds of Lemma 14.23 with small detached trees, with the invariants of the run and
of the expansion, its fixed scalars among the first `S.scalars`; the content of its plane is a well-typed covered
node of the expressions, a box on the empty string. -/
theorem outcome_spec {x : Input D} {r : Record} {root : ℕ} (h : (S.run x).outcome = some (r, root)) :
    r.IsClosed root ∧ value D x = (n : ℂ) ^ r.q * r.closedValue S.K root ∧ Bounded (gsize D x) r ∧
      r.DetachedSmall (gsize D x) ∧ RunInv S.K r ∧ PlusInv S.cat S.K r ∧
      (∀ e ∈ r.exprs, ∀ c a, e = .scalar c a → c < S.scalars) ∧ r.rootNode = root ∧
      r.rootNode < r.exprs.length ∧ (nodeValue S.K r r.rootNode).src = [] ∧
      (nodeValue S.K r r.rootNode).tgt = [] := by
  obtain ⟨h1, -, h3, -⟩ := S.run_spec
  obtain ⟨-, hcl, -, hv, hmem, -, hinv, hplus, hsc⟩ := h3 x r root h
  have hb := ((h1 x).2.2 r hmem).2
  obtain ⟨hlt, hs, ht⟩ := content_of_closedRun S.K hinv hcl
  have hroot : r.rootNode = root := by simp [Record.rootNode, hcl.2.2.2]
  exact ⟨hcl, hv, hb, S.detachedSmall_records x r hmem, hinv, hplus, hsc, hroot, hlt, hs, ht⟩

end Section14Pieces

end SymPlGH.Paper.Section14Record
