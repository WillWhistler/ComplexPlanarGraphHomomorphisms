module

public import SymPlGH.Paper.Section14RecordStepInterface
public import SymPlGH.Paper.Section14RecordEntrance
public import SymPlGH.Paper.Section14RecordPlusRunInv
public import SymPlGH.Paper.Section14RecordPlusRunsClosed
public import SymPlGH.Paper.Section14RecordPlusRunsInvW

/-!
# The run of Lemma 14.23: the fold of the moves and the bounds

The run starts at the record of the entrance and makes the moves of Lemma 14.5, each followed by the replacement of
the detached trees, until the remaining graph is empty. Every move removes four darts, and the entrance has `2|E|`
darts, so there are exactly `|E|/2` moves, unless a detached tree has the value `0` first. `runMoves` folds the
moves over a supply of `|E|/2` steps; `recordRun` is the run of Lemma 14.23.

Along the run, after `k` moves, the record holds at exponent `q ≤ |E|/2`, has `2|E| - 4k` darts, at most
`18|E| + k(83|G| + 32)` program nodes and at most `33|G| + 7k(36|G| + 20)` expression nodes. With
`k ≤ |E|/2`, `|E|` even and `|V| ≥ 1`, this gives the printed bounds: fewer than `8|G|` tree nodes (the trees in normal
form with at most `2|G|` leaves), at most `(83/2)|E||G| + 34|E| ≤ 42|G|²` program nodes and at most `160|G|²`
expression nodes.
At the end the remaining graph is empty and the record is closed (`MovesClose`), and its value is the content of the
plane.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14OpenUnmarked

/-- The move of a code (the inverse of `MoveKind.code`). -/
def MoveKind.ofCode : ℕ → MoveKind
  | 0 => .contraction
  | 1 => .shadedBigon
  | 2 => .unshadedBigon
  | 3 => .shadedLeaf
  | _ => .unshadedLeaf

theorem MoveKind.ofCode_code : ∀ k : MoveKind, MoveKind.ofCode k.code = k
  | .contraction => rfl
  | .shadedBigon => rfl
  | .unshadedBigon => rfl
  | .shadedLeaf => rfl
  | .unshadedLeaf => rfl

theorem MoveKind.delta_le_one : ∀ k : MoveKind, k.delta ≤ 1
  | .contraction => by decide
  | .shadedBigon => by decide
  | .unshadedBigon => by decide
  | .shadedLeaf => by decide
  | .unshadedLeaf => by decide

/-- The node of the content of the first face of a record. -/
def Record.root (r : Record) : ℕ := (r.faces.headD ([], [], 0)).2.2

/-- **The moves after a record**, with a supply of `f` steps: the records written, and the end, `none` for the value
`0` or the last record. A step selects a move and a dart; no selection ends the run. -/
def runMoves (select : Record → Option (ℕ × ℕ)) (ops : MoveKind → Record → ℕ → Option Record) :
    ℕ → Record → List Record × Option Record
  | 0, r => ([], some r)
  | f + 1, r =>
      match select r with
      | none => ([], some r)
      | some (c, d) =>
          match ops (MoveKind.ofCode c) r d with
          | none => ([], none)
          | some r' => (r' :: (runMoves select ops f r').1, (runMoves select ops f r').2)

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)

/-- **The run of Lemma 14.23** on an instance: the record of the entrance, then `|E|/2` moves. -/
def recordRun (entrance : Input D → Record) (select : Record → Option (ℕ × ℕ))
    (ops : MoveKind → Record → ℕ → Option Record) (x : Input D) : RecordRun :=
  ⟨entrance x :: (runMoves select ops (edges D x / 2) (entrance x)).1,
    (runMoves select ops (edges D x / 2) (entrance x)).1.length,
    (runMoves select ops (edges D x / 2) (entrance x)).2.map fun r => (r, r.root)⟩

variable (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) {Pd : PlusData} (Cat : PlusCatalogue Pd)

/-- **The record of the entrance** (Lemma 14.21 with the counts of the entrance): it holds, at the exponent
`|E|/2`, with the `2|E|` darts of `G`, at most `18|E|` program nodes and at most `33|G|` expression nodes,
and it keeps the invariant of the expansion `PlusInv`. -/
def EntranceSpec (entrance : Input D → Record) : Prop :=
  ∀ x, Holds D K Kt letters decs PM x (entrance x) ∧ (entrance x).q = edges D x / 2 ∧
    (entrance x).graph.count = 2 * edges D x ∧ (entrance x).programNodes ≤ 18 * edges D x ∧
    (entrance x).exprNodes ≤ 33 * gsize D x ∧ PlusInv Cat K (entrance x)

/-- **The selection** (Lemma 14.5 on records): a selected code and dart are a move that applies, and a record of the
run with darts has a selection. -/
def SelectSpec (select : Record → Option (ℕ × ℕ)) : Prop :=
  (∀ r c d, select r = some (c, d) → ∃ kind, kind.code = c ∧ Applies r kind d) ∧
  ∀ x r, Holds D K Kt letters decs PM x r → 0 < r.graph.count → select r ≠ none

/-- **The last move closes the diagram**: a move that leaves no dart leaves a closed record, one unshaded face with
an empty reading and no tree. -/
def MovesClose (ops : MoveKind → Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r r' : Record) (kind : MoveKind) (d : ℕ), Holds D K Kt letters decs PM x r →
    Applies r kind d → ops kind r d = some r' → r'.graph.count = 0 → r'.IsClosed r'.root

/-- **The value of a closed record of the run** (the end of the moves): `Z_W(G,w) = n^q Z(D)`. -/
def ClosedValueSpec : Prop :=
  ∀ (x : Input D) (r : Record) (root : ℕ), Holds D K Kt letters decs PM x r → r.IsClosed root →
    value D x = (n : ℂ) ^ r.q * r.closedValue K root

/-- **The invariant of the run after `k` moves**, with the shape of the expressions for their targets. -/
def RunState (x : Input D) (k : ℕ) (r : Record) : Prop :=
  Holds D K Kt letters decs PM x r ∧ r.q ≤ edges D x / 2 ∧ r.graph.count + 4 * k = 2 * edges D x ∧
    r.programNodes ≤ 18 * edges D x + k * (83 * gsize D x + 32) ∧
    r.exprNodes ≤ 33 * gsize D x + k * (7 * (36 * gsize D x + 20)) ∧
    (r.graph.count = 0 → r.IsClosed r.root) ∧ PlusInv Cat K r ∧ ExprsTgtShape r.exprs

variable {D K Kt letters decs PM Cat}

/-- **One move keeps the invariant of the run.** -/
theorem RunState.step {ops : MoveKind → Record → ℕ → Option Record} {x : Input D} {k : ℕ} {r r' : Record}
    {kind : MoveKind} {d : ℕ} (hs : RunState D K Kt letters decs PM Cat x k r)
    (hm : MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : MoveSpecPlus Cat K D Kt letters decs PM kind (ops kind))
    (hd : MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (hc : MovesClose D K Kt letters decs PM ops)
    (ha : Applies r kind d) (hop : ops kind r d = some r') : RunState D K Kt letters decs PM Cat x (k + 1) r' := by
  have hH0 := hs.1
  have hplus := hmp x r d hH0 ha hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2 r' hop
  have htg := hd x r d hH0 ha hs.2.2.2.2.2.2.2 r' hop
  have h := hm x r d hH0 ha
  rw [hop] at h
  obtain ⟨hH, hq, hcount, hprog, hexpr, -, -⟩ := h
  obtain ⟨-, hq0, hc0, hp0, he0, -⟩ := hs
  refine ⟨hH, by omega, by omega, ?_, ?_, hc x r r' kind d hH0 ha hop, hplus, htg⟩
  · have : (k + 1) * (83 * gsize D x + 32) = k * (83 * gsize D x + 32) + (83 * gsize D x + 32) := by ring
    omega
  · have : (k + 1) * (7 * (36 * gsize D x + 20)) = k * (7 * (36 * gsize D x + 20)) + 7 * (36 * gsize D x + 20) := by
      ring
    omega

/-- **The fold of the moves**: from a record of the run after `k` moves with `f` steps left, every record written is a
record of the run after at most `k + f` moves; the end `none` has the value `0`; a last record is reached after
exactly `f` further moves. -/
theorem runMoves_spec {select : Record → Option (ℕ × ℕ)} {ops : MoveKind → Record → ℕ → Option Record}
    (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlus Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (hc : MovesClose D K Kt letters decs PM ops)
    (x : Input D) (hE : 4 * (edges D x / 2) = 2 * edges D x) :
    ∀ (f k : ℕ) (r : Record), k + f = edges D x / 2 → RunState D K Kt letters decs PM Cat x k r →
      (∀ r' ∈ (runMoves select ops f r).1, ∃ j ≤ edges D x / 2, RunState D K Kt letters decs PM Cat x j r') ∧
      ((runMoves select ops f r).2 = none → value D x = 0) ∧
      ∀ r', (runMoves select ops f r).2 = some r' →
        (runMoves select ops f r).1.length = f ∧ RunState D K Kt letters decs PM Cat x (edges D x / 2) r' := by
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
      · -- no selection: the graph is empty, impossible with a step left
        exfalso
        have hcount : 0 < r.graph.count := by have := hs.2.2.1; omega
        exact hsel.2 x r hs.1 hcount hselr
      · obtain ⟨kind, hcode, ha⟩ := hsel.1 r c d hselr
        have hkind : MoveKind.ofCode c = kind := by rw [← hcode, MoveKind.ofCode_code]
        rcases hop : ops kind r d with _ | r'
        · have h := hm kind x r d hs.1 ha
          rw [hop] at h
          simp only [runMoves, hselr, hkind, hop]
          exact ⟨by simp, fun _ => h, by simp⟩
        · have hs' := hs.step (hm kind) (hmp kind) (hd kind) hc ha hop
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

/-- **The last record of the moves is the record started from or one written.** -/
theorem runMoves_end_mem (select : Record → Option (ℕ × ℕ)) (ops : MoveKind → Record → ℕ → Option Record) :
    ∀ (f : ℕ) (r t : Record), (runMoves select ops f r).2 = some t → t ∈ r :: (runMoves select ops f r).1
  | 0, r, t, h => by simp only [runMoves, Option.some.injEq] at h; simp [runMoves, h]
  | f + 1, r, t, h => by
      rcases hs : select r with _ | ⟨c, d⟩
      · simp only [runMoves, hs, Option.some.injEq] at h ⊢; simp [h]
      · rcases ho : ops (MoveKind.ofCode c) r d with _ | r'
        · simp [runMoves, hs, ho] at h
        · simp only [runMoves, hs, ho] at h ⊢
          exact List.mem_cons_of_mem _ (runMoves_end_mem select ops f r' t h)

/-! ## The bounds -/

theorem vertices_pos (x : Input D) : 0 < vertices D x := by
  have h1 := sum_halfDegree x
  have h2 := length_seedSites x
  have h3 := edges_pos x
  rcases hs : seedSites x with _ | ⟨v, l⟩
  · rw [hs] at h1; simp at h1; omega
  · rw [hs] at h2; simp at h2; omega

/-- **The bounds of Lemma 14.23 along the run**: a record of the run after at most `|E|/2` moves has fewer than
`8|G|` tree nodes, at most `42|G|²` program nodes (`18|E| + (|E|/2)(83|G| + 32) =
(83/2)|E||G| + 34|E|`, and `|V| ≥ 1`) and at most `160|G|²` expression nodes (`33|G| + (|E|/2) · 7(36|G| + 20)`).
-/
theorem RunState.bounded {x : Input D} {k : ℕ} {r : Record} (hs : RunState D K Kt letters decs PM Cat x k r)
    (hk : k ≤ edges D x / 2) : r.TreesNormal ∧ Bounded (gsize D x) r := by
  obtain ⟨hH, -, -, hp, he, -⟩ := hs
  have hV := vertices_pos x
  have hEv := even_edges x
  obtain ⟨h, hh⟩ := hEv
  have hg : gsize D x = vertices D x + edges D x := rfl
  have hk' : k ≤ h := by omega
  set g := gsize D x
  set E := edges D x
  have hgh : 2 * h + 1 ≤ g := by omega
  refine ⟨hH.1.normal, Record.treeNodes_lt hH.1.normal hH.2.2.2.2.2.2.2.1 hH.2.2.2.1 hH.2.2.2.2.2.2.2.2.1 hV, ?_, ?_⟩
  · have e1 : k * (83 * g + 32) ≤ h * (83 * g + 32) := Nat.mul_le_mul_right _ hk'
    have hgV : g = vertices D x + 2 * h := by omega
    have e2 : 83 * h * g + 68 * h ≤ 42 * g ^ 2 := by
      rw [hgV]; nlinarith [Nat.mul_le_mul_right h hV]
    calc r.programNodes ≤ 18 * E + k * (83 * g + 32) := hp
      _ ≤ 18 * E + h * (83 * g + 32) := by omega
      _ = 83 * h * g + 68 * h := by rw [hh]; ring
      _ ≤ 42 * g ^ 2 := e2
  · have e1 : k * (7 * (36 * g + 20)) ≤ h * (7 * (36 * g + 20)) := Nat.mul_le_mul_right _ hk'
    have e2 : 33 * g + 252 * h * g + 140 * h ≤ 160 * g ^ 2 := by nlinarith [hgh]
    calc r.exprNodes ≤ 33 * g + k * (7 * (36 * g + 20)) := he
      _ ≤ 33 * g + h * (7 * (36 * g + 20)) := by omega
      _ = 33 * g + 252 * h * g + 140 * h := by ring
      _ ≤ 160 * g ^ 2 := e2

/-- **The run of Lemma 14.23** (all but its computation in polynomial time): from the entrance, the selection and
the moves, the run makes at most `|E|/2` moves and writes one record more; every record is in normal form with the
bounds of Lemma 14.23; the end `none` has the value `0`; a closed end comes after exactly `|E|/2` moves, with
`q ≤ |E|/2`, `Z_W(G,w) = n^q Z(D)`, the runs of `D⁺` are arcs and ribbons with their leaf wires, and the closed
record, whose root is the content of its face, is a record of the run with the invariants of the run and of the
expansion. -/
theorem recordRun_spec {entrance : Input D → Record} {select : Record → Option (ℕ × ℕ)}
    {ops : MoveKind → Record → ℕ → Option Record} (hent : EntranceSpec D K Kt letters decs PM Cat entrance)
    (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlus Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (hentT : ∀ x, ExprsTgtShape (entrance x).exprs)
    (hc : MovesClose D K Kt letters decs PM ops) (hval : ClosedValueSpec D K Kt letters decs PM) :
    (∀ x, (recordRun D entrance select ops x).moves ≤ edges D x / 2 ∧
      (recordRun D entrance select ops x).records.length = (recordRun D entrance select ops x).moves + 1 ∧
      ∀ r ∈ (recordRun D entrance select ops x).records, r.TreesNormal ∧ Bounded (gsize D x) r) ∧
    (∀ x, (recordRun D entrance select ops x).outcome = none → value D x = 0) ∧
    (∀ x r root, (recordRun D entrance select ops x).outcome = some (r, root) →
      (recordRun D entrance select ops x).moves = edges D x / 2 ∧ r.IsClosed root ∧ r.q ≤ edges D x / 2 ∧
        value D x = (n : ℂ) ^ r.q * r.closedValue K root ∧
        Record.RunsArcs Cat K r ∧ Record.Ribbons Cat K r ∧ Record.LeafWires Cat K r ∧
        r ∈ (recordRun D entrance select ops x).records ∧ RunInv K r ∧ PlusInv Cat K r ∧ root = r.root) := by
  have start : ∀ x, RunState D K Kt letters decs PM Cat x 0 (entrance x) := by
    intro x
    obtain ⟨hH, hq, hcount, hp, he, hplus⟩ := hent x
    have := edges_pos x
    refine ⟨hH, by omega, by omega, by omega, by omega, fun h => by omega, hplus, hentT x⟩
  have hE : ∀ x, 4 * (edges D x / 2) = 2 * edges D x := fun x => by
    obtain ⟨h, hh⟩ := even_edges x; omega
  have spec := fun x => runMoves_spec hsel hm hmp hd hc x (hE x) (edges D x / 2) 0 (entrance x) (by omega) (start x)
  -- the length of the records written is at most the supply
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
    · exact (start x).bounded (Nat.zero_le _)
    · obtain ⟨j, hj, hs⟩ := (spec x).1 r hr
      exact hs.bounded hj
  · intro x r root h
    simp only [recordRun, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨r', hr', rfl, rfl⟩ := h
    obtain ⟨hl, hs⟩ := (spec x).2.2 r' hr'
    have hcount : r'.graph.count = 0 := by have := hs.2.2.1; have := hE x; omega
    have hcl := hs.2.2.2.2.2.1 hcount
    obtain ⟨h1, h2, h3⟩ := plusRunInvW_closed hcl hs.2.2.2.2.2.2.1.runs
    exact ⟨hl, hcl, hs.2.1, hval x r' r'.root hs.1 hcl, h1, h2, h3, runMoves_end_mem _ _ _ _ _ hr', hs.1.1,
      hs.2.2.2.2.2.2.1, rfl⟩

end Run

end SymPlGH.Paper.Section14Record
