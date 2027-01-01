module

public import SymPlGH.Paper.Section14RecordRunFoldCover
public import SymPlGH.Paper.Section14RecordPlusRunsNodeShapeSpec

/-!
# The run of Lemma 14.23 with the node shape of the readout leaves

The fold of the moves with the cover of the faces and the node shape of the readout leaves (`Section14RecordRunFoldCover`) carried together with the node
shape of the readout leaves (`Record.ReadoutsNodeShape`): from an entrance keeping it, and moves keeping the four
(`MoveSpecPlusCoverN`), every record of the run keeps the invariant of the expansion, the cover of the faces, split
readout leaves and their node shape (`recordRun_lemma14_17_coverN`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14OpenUnmarked

section RunCoverN

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) {Pd : PlusData} (Cat : PlusCatalogue Pd)

/-- **The record of the entrance covers its faces, has split readout leaves with the node shape, and its maps of
rotations read sides of rotations.** -/
def EntranceCoverSpecN (entrance : Input D → Record) : Prop :=
  ∀ x, FaceCover Cat K (entrance x) ∧ (entrance x).ReadoutsSplit ∧ (entrance x).ReadoutsNodeShape ∧
    (entrance x).RotSides

/-- **The invariant of the run after `k` moves, with the cover of the faces, the split readout leaves, their node
shape and the sides of the maps of the rotations.** -/
def RunStateCoverN (x : Input D) (k : ℕ) (r : Record) : Prop :=
  RunState D K Kt letters decs PM Cat x k r ∧ FaceCover Cat K r ∧ r.ReadoutsSplit ∧ r.ReadoutsNodeShape ∧ r.RotSides

variable {D K Kt letters decs PM Cat}

/-- **One move keeps the invariant of the run with the cover of the faces and the node shape of the readout leaves.** -/
theorem RunStateCoverN.step {ops : MoveKind → Record → ℕ → Option Record} {x : Input D} {k : ℕ} {r r' : Record}
    {kind : MoveKind} {d : ℕ} (hs : RunStateCoverN D K Kt letters decs PM Cat x k r)
    (hm : MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hd : MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (hc : MovesClose D K Kt letters decs PM ops)
    (hr : MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (ha : Applies r kind d) (hop : ops kind r d = some r') :
    RunStateCoverN D K Kt letters decs PM Cat x (k + 1) r' := by
  obtain ⟨hs, hcov, hrs, hns, hsd⟩ := hs
  have hH0 := hs.1
  have hplus := hmp x r d hH0 ha ⟨hs.2.2.2.2.2.2.1, hcov, hrs, hns⟩ hs.2.2.2.2.2.2.2 hsd r' hop
  have hsd' := hr x r d hH0 ha hsd r' hop
  have htg := hd x r d hH0 ha hs.2.2.2.2.2.2.2 r' hop
  have h := hm x r d hH0 ha
  rw [hop] at h
  obtain ⟨hH, hq, hcount, hprog, hexpr, -, -⟩ := h
  obtain ⟨-, hq0, hc0, hp0, he0, -⟩ := hs
  refine ⟨⟨hH, by omega, by omega, ?_, ?_, hc x r r' kind d hH0 ha hop, hplus.1, htg⟩, hplus.2.1, hplus.2.2.1, hplus.2.2.2, hsd'⟩
  · have : (k + 1) * (83 * gsize D x + 32) = k * (83 * gsize D x + 32) + (83 * gsize D x + 32) := by ring
    omega
  · have : (k + 1) * (7 * (36 * gsize D x + 20)) = k * (7 * (36 * gsize D x + 20)) + 7 * (36 * gsize D x + 20) := by
      ring
    omega

/-- **The fold of the moves with the cover of the faces and the node shape of the readout leaves** (as `runMoves_spec`). -/
theorem runMoves_spec_coverN {select : Record → Option (ℕ × ℕ)} {ops : MoveKind → Record → ℕ → Option Record}
    (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops) (hr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (x : Input D) (hE : 4 * (edges D x / 2) = 2 * edges D x) :
    ∀ (f k : ℕ) (r : Record), k + f = edges D x / 2 → RunStateCoverN D K Kt letters decs PM Cat x k r →
      (∀ r' ∈ (runMoves select ops f r).1, ∃ j ≤ edges D x / 2, RunStateCoverN D K Kt letters decs PM Cat x j r') ∧
      ((runMoves select ops f r).2 = none → value D x = 0) ∧
      ∀ r', (runMoves select ops f r).2 = some r' →
        (runMoves select ops f r).1.length = f ∧ RunStateCoverN D K Kt letters decs PM Cat x (edges D x / 2) r' := by
  intro f
  induction f with
  | zero =>
      intro k r hk hs
      refine ⟨by simp [runMoves], by simp [runMoves], ?_⟩
      intro r' h
      simp only [runMoves, Option.some.injEq] at h
      subst h
      have hk' : k = edges D x / 2 := by omega
      exact ⟨rfl, hk' ▸ hs⟩
  | succ f ih =>
      intro k r hk hs
      rcases hselr : select r with _ | ⟨c, d⟩
      · exfalso
        have hcount : 0 < r.graph.count := by have := hs.1.2.2.1; omega
        exact hsel.2 x r hs.1.1 hcount hselr
      · obtain ⟨kind, hcode, ha⟩ := hsel.1 r c d hselr
        have hkind : MoveKind.ofCode c = kind := by rw [← hcode, MoveKind.ofCode_code]
        rcases hop : ops kind r d with _ | r'
        · have h := hm kind x r d hs.1.1 ha
          rw [hop] at h
          simp only [runMoves, hselr, hkind, hop]
          exact ⟨by simp, fun _ => h, by simp⟩
        · have hs' := hs.step (hm kind) (hmp kind) (hd kind) hc (hr kind) ha hop
          obtain ⟨i1, i2, i3⟩ := ih (k + 1) r' (by omega) hs'
          simp only [runMoves, hselr, hkind, hop]
          refine ⟨?_, i2, ?_⟩
          · intro r'' hr''
            rcases List.mem_cons.1 hr'' with rfl | hr''
            · exact ⟨k + 1, by omega, hs'⟩
            · exact i1 r'' hr''
          · intro r'' h
            obtain ⟨hl, hr⟩ := i3 r'' h
            exact ⟨by simp [hl], hr⟩

/-- **The run of Lemma 14.23 with the cover of the faces and the node shape of the readout leaves** (as `recordRun_spec`): every record of the run keeps the
invariant of the expansion and the cover of the faces, and so does the closed record at the end. -/
theorem recordRun_spec_coverN {entrance : Input D → Record} {select : Record → Option (ℕ × ℕ)}
    {ops : MoveKind → Record → ℕ → Option Record} (hent : EntranceSpec D K Kt letters decs PM Cat entrance)
    (hentc : EntranceCoverSpecN D K Cat entrance)
    (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (hentT : ∀ x, ExprsTgtShape (entrance x).exprs)
    (hc : MovesClose D K Kt letters decs PM ops) (hr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hval : ClosedValueSpec D K Kt letters decs PM) :
    (∀ x, (recordRun D entrance select ops x).moves ≤ edges D x / 2 ∧
      (recordRun D entrance select ops x).records.length = (recordRun D entrance select ops x).moves + 1 ∧
      ∀ r ∈ (recordRun D entrance select ops x).records, r.TreesNormal ∧ Bounded (gsize D x) r ∧
        PlusInv Cat K r ∧ FaceCover Cat K r ∧ r.ReadoutsSplit ∧ r.ReadoutsNodeShape) ∧
    (∀ x, (recordRun D entrance select ops x).outcome = none → value D x = 0) ∧
    (∀ x r root, (recordRun D entrance select ops x).outcome = some (r, root) →
      (recordRun D entrance select ops x).moves = edges D x / 2 ∧ r.IsClosed root ∧ r.q ≤ edges D x / 2 ∧
        value D x = (n : ℂ) ^ r.q * r.closedValue K root ∧
        Record.RunsArcs Cat K r ∧ Record.Ribbons Cat K r ∧ Record.LeafWires Cat K r ∧
        r ∈ (recordRun D entrance select ops x).records ∧ RunInv K r ∧ PlusInv Cat K r ∧ FaceCover Cat K r ∧
        root = r.root) := by
  have start : ∀ x, RunStateCoverN D K Kt letters decs PM Cat x 0 (entrance x) := by
    intro x
    obtain ⟨hH, hq, hcount, hp, he, hplus⟩ := hent x
    have := edges_pos x
    exact ⟨⟨hH, by omega, by omega, by omega, by omega, fun h => by omega, hplus, hentT x⟩, (hentc x).1, (hentc x).2.1, (hentc x).2.2.1,
      (hentc x).2.2.2⟩
  have hE : ∀ x, 4 * (edges D x / 2) = 2 * edges D x := fun x => by
    obtain ⟨h, hh⟩ := even_edges x; omega
  have spec := fun x =>
    runMoves_spec_coverN hsel hm hmp hd hc hr x (hE x) (edges D x / 2) 0 (entrance x) (by omega) (start x)
  have hlen : ∀ (f : ℕ) (r : Record), (runMoves select ops f r).1.length ≤ f := by
    intro f
    induction f with
    | zero => intro r; simp [runMoves]
    | succ f ih =>
        intro r
        simp only [runMoves]
        split
        · simp
        · split
          · simp
          · simp only [List.length_cons]; exact Nat.succ_le_succ (ih _)
  refine ⟨fun x => ⟨hlen _ _, by simp [recordRun], ?_⟩, fun x h => (spec x).2.1 (by simpa [recordRun] using h), ?_⟩
  · intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨((start x).1.bounded (Nat.zero_le _)).1, ((start x).1.bounded (Nat.zero_le _)).2,
        (start x).1.2.2.2.2.2.2.1, (start x).2.1, (start x).2.2.1, (start x).2.2.2.1⟩
    · obtain ⟨j, hj, hs⟩ := (spec x).1 r hr
      exact ⟨(hs.1.bounded hj).1, (hs.1.bounded hj).2, hs.1.2.2.2.2.2.2.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · intro x r root h
    simp only [recordRun, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨r', hr', rfl, rfl⟩ := h
    obtain ⟨hl, hs, hcov, -⟩ := (spec x).2.2 r' hr'
    have hcount : r'.graph.count = 0 := by have := hs.2.2.1; have := hE x; omega
    have hcl := hs.2.2.2.2.2.1 hcount
    obtain ⟨h1, h2, h3⟩ := plusRunInvW_closed hcl hs.2.2.2.2.2.2.1.runs
    exact ⟨hl, hcl, hs.2.1, hval x r' r'.root hs.1 hcl, h1, h2, h3, runMoves_end_mem _ _ _ _ _ hr', hs.1.1,
      hs.2.2.2.2.2.2.1, hcov, rfl⟩

/-- **The run of Lemma 14.23 with the cover of the faces and the node shape of the readout leaves**, with the selection of Lemma 14.5 (as
`recordRun_lemma14_17`). -/
theorem recordRun_lemma14_17_coverN {entrance : Input D → Record}
    {ops : MoveKind → Record → ℕ → Option Record} (hent : EntranceSpec D K Kt letters decs PM Cat entrance)
    (hentc : EntranceCoverSpecN D K Cat entrance)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (hentT : ∀ x, ExprsTgtShape (entrance x).exprs)
    (hc : MovesClose D K Kt letters decs PM ops) (hr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind)) :
    (∀ x, (recordRun D entrance selectMove ops x).moves ≤ edges D x / 2 ∧
      (recordRun D entrance selectMove ops x).records.length = (recordRun D entrance selectMove ops x).moves + 1 ∧
      ∀ r ∈ (recordRun D entrance selectMove ops x).records, r.TreesNormal ∧ Bounded (gsize D x) r ∧
        PlusInv Cat K r ∧ FaceCover Cat K r ∧ r.ReadoutsSplit ∧ r.ReadoutsNodeShape) ∧
    (∀ x, (recordRun D entrance selectMove ops x).outcome = none → value D x = 0) ∧
    (∀ x r root, (recordRun D entrance selectMove ops x).outcome = some (r, root) →
      (recordRun D entrance selectMove ops x).moves = edges D x / 2 ∧ r.IsClosed root ∧ r.q ≤ edges D x / 2 ∧
        value D x = (n : ℂ) ^ r.q * r.closedValue K root ∧
        Record.RunsArcs Cat K r ∧ Record.Ribbons Cat K r ∧ Record.LeafWires Cat K r ∧
        r ∈ (recordRun D entrance selectMove ops x).records ∧ RunInv K r ∧ PlusInv Cat K r ∧ FaceCover Cat K r ∧
        root = r.root) :=
  recordRun_spec_coverN hent hentc (selectMove_spec D K Kt letters decs PM) hm hmp hd hentT hc hr
    (closedValue_spec D K Kt letters decs PM)

end RunCoverN

end SymPlGH.Paper.Section14Record
