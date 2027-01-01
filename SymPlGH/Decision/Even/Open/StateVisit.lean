module

public import SymPlGH.Decision.Even.Open.VisitChain
public import SymPlGH.Decision.Even.Open.VisitTree
public import SymPlGH.Decision.Even.Open.HostVisitStep
public import SymPlGH.Decision.Even.Open.StateVac

/-!
# The host visit in the state

Theorem 14.10 (`Σ_w j^W_{yw} Tr(Q_w D) = Tr_C(Q_y Γ_W(D))`; at a corner this is a stem
strip and at a fringe it is the visit of a decoder; the transferred host visit is expanded
down to its leaves by Lemma 14.7), on the open state. The stack of strips on the stem of the corner
`q` of a black face (the
host, listed by its darts `L`, the edge ending at `q` last) leaves the stem and visits every other leaf of the host in
host order (`OState.visitHost`): a fringe is replayed (the strip of the word `W` of the stack at its root), a corner
gets the strip of its visit on its stem (`visitStrip`) or, at the root of its vertex, above the root. The first visit
enters at the first sides of the stack, the last leaves at its second sides, and the leaving side of each visit is
joined to the entering side of the next by a cup in the white face between them.

Read on the white faces, the stack is the visit of the corner `q` (`stackVisit`): a white corner holds the entering
side of the visit of the corner before it (`OState.visX`), its middle (`OState.visCore`) and the leaving side of the
visit of the corner after it (`OState.visY`). The visits read in the white face across an edge of the host form the
junction of the edge (`OState.junction`), the visits joined by cups (`cupsIn_visits`).

* `replayFringes`, `fringeVisits`: replayed fringe intervals.
* `VisitPlan`, `stackVisit`, `OState.visSeg`, `OState.visTree`, `OState.visitList`, `OState.junction`,
  `OState.visit₁`, `OState.visitHost`: the step.
* `VisitData`: the data of a host visit in a state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### Replayed fringes -/

/-- **A replayed fringe interval** (for Theorem 14.10): each fringe takes the strip of the word `W`
at its root, with the sides
of its visit, in order; the fringes after the last listed visit are kept. -/
def replayFringes (W : Word) : List (Bool × CTree) → List (List ℕ × List ℕ) → List (Bool × CTree)
  | f :: fs, xy :: xys => (f.1, .strip W xy.1 xy.2 f.2) :: replayFringes W fs xys
  | [], _ => []
  | f :: fs, [] => f :: fs

/-- The visits of a fringe interval: of each fringe, the entering side, the legs of its tree, the leaving side. -/
def fringeVisits (fs : List (Bool × CTree)) (xys : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ × List ℕ) :=
  (fs.zip xys).map fun p => (p.2.1, p.1.2.legs, p.2.2)

/-- Replaying no visits keeps the fringes. -/
theorem replayFringes_nil (W : Word) (fs : List (Bool × CTree)) : replayFringes W fs [] = fs := by
  cases fs <;> rfl

/-- The legs of the replayed fringes are the legs of the fringe visits. -/
theorem legs_replayFringes (W : Word) : ∀ (fs : List (Bool × CTree)) (xys : List (List ℕ × List ℕ)),
    xys.length = fs.length →
      (replayFringes W fs xys).flatMap (fun f => f.2.legs) = visitsLegs (fringeVisits fs xys)
  | [], [], _ => rfl
  | f :: fs, xy :: xys, h => by
      have ih := legs_replayFringes W fs xys (by simpa using h)
      simp only [fringeVisits, visitsLegs] at ih
      simp only [replayFringes, fringeVisits, visitsLegs, List.zip_cons_cons, List.map_cons, List.flatMap_cons,
        CTree.legs, ih, List.append_assoc]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The middle legs of the fringe visits are the legs of the fringe trees. -/
theorem legs_fringeVisits : ∀ (fs : List (Bool × CTree)) (xys : List (List ℕ × List ℕ)),
    xys.length = fs.length → (fringeVisits fs xys).flatMap (fun z => z.2.1) = fs.flatMap fun f => f.2.legs
  | [], [], _ => rfl
  | f :: fs, xy :: xys, h => by
      have ih := legs_fringeVisits fs xys (by simpa using h)
      simp only [fringeVisits] at ih
      simp only [fringeVisits, List.zip_cons_cons, List.map_cons, List.flatMap_cons, ih]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-! ### The plan of a host visit -/

/-- **The plan of a host visit**: the record of the vertex of the corner `q` with its tree `T₀` without the stack `ps`
on the stem of `q`, the host listed by its darts `L`, and the sides of the visits of the fringes along each edge
(`fsd`) and of the corners (`csd`). -/
structure VisitPlan (D : Type) where
  pre : List (VRec D)
  post : List (VRec D)
  vQ : D
  dsQ : List D
  T₀ : CTree
  q : D
  ps : StripStack
  L : List D
  fsd : D → List (List ℕ × List ℕ)
  csd : D → Option (List ℕ × List ℕ)

/-- **The stack on the stem of the corner `q`, read as its visit**: entering at its second sides, leaving at its first
sides. -/
def stackVisit {D : Type} [DecidableEq D] (q : D) (ps : StripStack) (d : D) : Option (List ℕ × List ℕ) :=
  if d = q then some (stackSecond ps, stackFirst ps) else none

/-- The strip of the visit of a root corner, above the root: entering at `x`, leaving at `y`. -/
def rootVisit (W : Word) : Option (List ℕ × List ℕ) → CTree → CTree
  | some xy, t => .strip W xy.1 xy.2 t
  | none, t => t

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

variable (st : OState D)

/-- The entering side of the visit of the corner before the white corner `u`: the white corner starts with it. -/
def visX (csd : D → Option (List ℕ × List ℕ)) (u : D) : List Item :=
  (((csd (st.S.left u)).map Prod.fst).getD []).map Sum.inl

/-- The leaving side of the visit of the corner after the white corner `u`: the white corner ends with it. -/
def visY (csd : D → Option (List ℕ × List ℕ)) (u : D) : List Item :=
  (((csd (st.S.left⁻¹ u)).map Prod.snd).getD []).map Sum.inl

/-- **The middle of a white corner**: its contents without the sides of the stack. -/
def visCore (q : D) (ps : StripStack) (u : D) : List Item :=
  ((st.seg u).drop (st.visX (stackVisit q ps) u).length).take
    ((st.seg u).length - (st.visX (stackVisit q ps) u).length - (st.visY (stackVisit q ps) u).length)

/-- **A white corner after the host visit**: the entering side of the visit of the corner before it, its middle, the
leaving side of the visit of the corner after it. -/
def visSeg (q : D) (ps : StripStack) (csd : D → Option (List ℕ × List ℕ)) (u : D) : List Item :=
  st.visX csd u ++ st.visCore q ps u ++ st.visY csd u

/-- The strips of the visits of the corner leaves of the darts `ds`, on their stems. -/
def leafVisits (W : Word) (csd : D → Option (List ℕ × List ℕ)) (ds : List D) : List (ℕ × CTree) :=
  ds.filterMap fun d => (csd d).map fun xy => (st.cname d, visitStrip W xy.1 xy.2 (st.cname d))

/-- **A vertex tree after the visits**: the strips of the visits of its corner leaves on their stems, the strip of the
visit of its root corner above the root. -/
def visTree (W : Word) (csd : D → Option (List ℕ × List ℕ)) (v : VRec D) : CTree :=
  rootVisit W (csd v.root) (v.tree.substMany (st.leafVisits W csd v.ds))

/-- **The visits of the leaves along the edge `e`** of the host: its fringes with their sides, then the corner at its
end when it is visited. -/
def visitGroup (fsd : D → List (List ℕ × List ℕ)) (csd : D → Option (List ℕ × List ℕ)) (e : D) :
    List (HLeaf × (List ℕ × List ℕ)) :=
  (fringeLeaves (st.fringes e)).zip (fsd e) ++
    ((csd (st.S.right e)).map fun xy =>
      (HLeaf.corner (st.cname (st.S.right e)) (st.C.shore (st.S.right e)), xy)).toList

/-- **The visits of a host** listed by its darts, in host order. -/
def visitList (L : List D) (fsd : D → List (List ℕ × List ℕ)) (csd : D → Option (List ℕ × List ℕ)) :
    List (HLeaf × (List ℕ × List ℕ)) :=
  L.flatMap (st.visitGroup fsd csd)

/-- **The visits read in the white face across the edge `e`** of the host: the leaving side of the visit of the
corner before the edge, the visits of its fringes, the entering side of the visit of the corner after it. -/
def junction (fsd : D → List (List ℕ × List ℕ)) (csd : D → Option (List ℕ × List ℕ)) (e : D) :
    List (List ℕ × List ℕ × List ℕ) :=
  ((csd (st.S.left⁻¹ e)).map fun xy => (([] : List ℕ), ([] : List ℕ), xy.2)).toList ++
    fringeVisits (st.fringes e) (fsd e) ++
    ((csd (st.S.right e)).map fun xy => (xy.1, ([] : List ℕ), ([] : List ℕ))).toList

/-- The cups of a white face at its dart `w`: those of the junction of the edge of `w`, when it is an edge of the
host. -/
def visCupsAt (L : List D) (fsd : D → List (List ℕ × List ℕ)) (csd : D → Option (List ℕ × List ℕ)) (w : D) :
    List (List ℕ × List ℕ) :=
  if st.S.right w ∈ L then visitsCups (st.junction fsd csd (st.S.right w)) else []

/-- **The cups of a white face** listed by `Lw`, in the order of its units read from its last dart. -/
def visFaceCups (L : List D) (fsd : D → List (List ℕ × List ℕ)) (csd : D → Option (List ℕ × List ℕ))
    (Lw : List D) : List (List ℕ × List ℕ) :=
  match Lw.getLast? with
  | none => []
  | some g => chainCups (fun w _ => st.visCupsAt L fsd csd w) g Lw

/-- The cups of all the junctions of the host. -/
def visAllCups (L : List D) (fsd : D → List (List ℕ × List ℕ)) (csd : D → Option (List ℕ × List ℕ)) :
    List (List ℕ × List ℕ) :=
  L.flatMap fun e => visitsCups (st.junction fsd csd e)

/-- The records, the decorations and the legs after the host visit. -/
def visit₁ (pl : VisitPlan D) : OState D :=
  { st with
    verts := (pl.pre ++ ⟨pl.vQ, pl.dsQ, pl.T₀⟩ :: pl.post).map fun v =>
      ⟨v.root, v.ds, st.visTree (stackWord pl.ps) pl.csd v⟩
    seg := st.visSeg pl.q pl.ps pl.csd
    fringes := fun e => replayFringes (stackWord pl.ps) (st.fringes e) (pl.fsd e)
    legs := st.legs ++ visitLegs (visitNames (st.visitList pl.L pl.fsd pl.csd)) }

/-- **The map of a white face after the host visit**: the old map read on the run of the old units of the face, the
cups of its junctions inserted on the run of the new units, read back on the new reading. -/
def visInner (pl : VisitPlan D) (Lw : List D) (R : List ℕ → ℂ) : List ℕ → ℂ :=
  match Lw.getLast? with
  | none => R
  | some g =>
    fun l => insertCupsAt (st.visFaceCups pl.L pl.fsd pl.csd Lw)
      (itemLegs (runOf ((st.visit₁ pl).deco.unit (st.visX pl.csd) (st.visCore pl.q pl.ps) (st.visY pl.csd)) g Lw))
      (fun l' => R (l'.drop (itemLegs (st.visCore pl.q pl.ps (st.S.right g) ++
          st.visY (stackVisit pl.q pl.ps) (st.S.right g))).length ++
        l'.take (itemLegs (st.visCore pl.q pl.ps (st.S.right g) ++
          st.visY (stackVisit pl.q pl.ps) (st.S.right g))).length))
      (l.drop ((itemLegs ((st.visit₁ pl).deco.reading Lw)).length -
          (itemLegs (st.visCore pl.q pl.ps (st.S.right g) ++ st.visY pl.csd (st.S.right g))).length) ++
        l.take ((itemLegs ((st.visit₁ pl).deco.reading Lw)).length -
          (itemLegs (st.visCore pl.q pl.ps (st.S.right g) ++ st.visY pl.csd (st.S.right g))).length))

/-- **The host visit** (for Theorem 14.10): the stack on the stem of `q` visits every other leaf of the host;
the white maps gain the cups of the junctions of their edges. -/
def visitHost (pl : VisitPlan D) : OState D :=
  { st.visit₁ pl with
    whites := st.whites.map fun w => ⟨w.ds, st.visInner pl w.ds w.R⟩
    outerMap := insertCupsAt
      (orderCups (itemLegs (st.visit₁ pl).frame.outerReading) (st.visAllCups pl.L pl.fsd pl.csd))
      (itemLegs (st.visit₁ pl).frame.outerReading) st.outerMap }

end OState

/-- **The data of a host visit** in a state: the record of the vertex of the corner `q` with the stack `ps` on the stem
of `q`, a corner of the black face listed by `L`, listed with the edge ending at `q` last; visits of every fringe of
the host and of every corner of the host other than `q`; the first visit entering at the first sides of the stack, the
last leaving at its second sides; new and distinct names at the gaps between the visits; the entering sides carrying
the dual of the word of the stack and the leaving sides the word. -/
structure VisitData (st : OState D) (pl : VisitPlan D) : Prop where
  verts : st.verts = pl.pre ++
    ⟨pl.vQ, pl.dsQ, pl.T₀.substAt (st.cname pl.q) (stackOn pl.ps (.leaf (st.cname pl.q)))⟩ :: pl.post
  memQ : pl.q ∈ pl.dsQ
  blackQ : st.black pl.q = true
  shoreQ : st.C.shore pl.q = true
  host : pl.L ∈ st.blacks
  last : pl.L.getLast? = some (st.S.right pl.q)
  fsd_len : ∀ e ∈ pl.L, (pl.fsd e).length = (st.fringes e).length
  fsd_off : ∀ e, e ∉ pl.L → pl.fsd e = []
  csd_some : ∀ d, (pl.csd d).isSome = true ↔ st.S.left d ∈ pl.L ∧ d ≠ pl.q
  ne : st.visitList pl.L pl.fsd pl.csd ≠ []
  first : (st.visitList pl.L pl.fsd pl.csd).head?.map (fun h => h.2.1) = some (stackFirst pl.ps)
  final : (st.visitList pl.L pl.fsd pl.csd).getLast?.map (fun h => h.2.2) = some (stackSecond pl.ps)
  nodup : (visitLegs (visitNames (st.visitList pl.L pl.fsd pl.csd))).Nodup
  fresh : ∀ n ∈ visitLegs (visitNames (st.visitList pl.L pl.fsd pl.csd)), n ∉ st.legs
  sides : ∀ h ∈ st.visitList pl.L pl.fsd pl.csd,
    h.2.1.map st.ltr = WordNode.dualWord (stackWord pl.ps) ∧ h.2.2.map st.ltr = stackWord pl.ps

/-! ### The white corners around the stack -/

/-- A list of legs at the end of a concatenation whose first part is empty or ends with a leaf ends the second part. -/
theorem legs_suffix {A X Pf S : List Item} (h : A ++ X = Pf ++ S) (hX : ∀ x ∈ X, ∃ n, x = Sum.inl n)
    (hPf : Pf = [] ∨ ∃ Pf' m, Pf = Pf' ++ [Sum.inr m]) : ∃ A', S = A' ++ X := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hPf', hX'⟩ | ⟨c', -, hS⟩
  · rcases a'.eq_nil_or_concat with rfl | ⟨a'', x, rfl⟩
    · exact ⟨[], by simpa using hX'.symm⟩
    · exfalso
      rcases hPf with hP0 | ⟨Pf', m, hPm⟩
      · rw [hP0] at hPf'; simp at hPf'
      · rw [hPm, List.concat_eq_append, ← List.append_assoc] at hPf'
        have hx : [Sum.inr m] = [x] := (List.append_inj' hPf' rfl).2
        obtain ⟨n, hn⟩ := hX x (by rw [hX']; simp)
        rw [hn] at hx
        simp at hx
  · exact ⟨c', hS⟩

/-- A list of legs at the start of a concatenation whose second part is empty or starts with a leaf starts the first
part. -/
theorem legs_prefix {X B S Qf : List Item} (h : X ++ B = S ++ Qf) (hX : ∀ x ∈ X, ∃ n, x = Sum.inl n)
    (hQf : Qf = [] ∨ ∃ Qf' m, Qf = Sum.inr m :: Qf') : ∃ B', S = X ++ B' := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hS, -⟩ | ⟨c', hX', hQ⟩
  · exact ⟨a', hS⟩
  · cases c' with
    | nil => exact ⟨[], by simpa using hX'.symm⟩
    | cons x c'' =>
        exfalso
        rcases hQf with hQ0 | ⟨Qf', m, hQm⟩
        · rw [hQ0] at hQ; simp at hQ
        · rw [hQm] at hQ
          have hx : Sum.inr m = x := (List.cons.inj hQ).1
          obtain ⟨n, hn⟩ := hX x (by rw [hX']; simp)
          rw [hn] at hx
          cases hx

section Basic

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : VisitPlan D} (dat : VisitData st pl)

include dat in
/-- The vertex record of the visit is a vertex of the state. -/
theorem VisitData.mem_rec : (⟨pl.vQ, pl.dsQ, pl.T₀.substAt (st.cname pl.q)
    (stackOn pl.ps (.leaf (st.cname pl.q)))⟩ : VRec D) ∈ st.verts := by
  rw [dat.verts]; exact List.mem_append_right _ List.mem_cons_self

include dat in
/-- The other vertex records are vertices of the state. -/
theorem VisitData.mem_other {u : VRec D} (hu : u ∈ pl.pre ++ pl.post) : u ∈ st.verts := by
  rw [dat.verts]
  rcases List.mem_append.mp hu with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

include inv dat in
/-- The darts of the vertex of `q` read `left q, q, left⁻¹ q` consecutively. -/
theorem VisitData.split : ∃ P Q, pl.dsQ = P ++ st.S.left pl.q :: pl.q :: st.S.left⁻¹ pl.q :: Q :=
  inv.corner_split dat.mem_rec dat.memQ dat.blackQ

include inv dat in
/-- The white corners before and after `q` differ. -/
theorem VisitData.left_ne : st.S.left pl.q ≠ st.S.left⁻¹ pl.q := by
  obtain ⟨P, Q, hds⟩ := dat.split inv
  have nd : pl.dsQ.Nodup := (List.nodup_cons.mp (inv.vert_nodup dat.mem_rec)).2
  rw [hds] at nd
  intro e
  rw [e] at nd
  have h := (List.nodup_append.mp nd).2.1
  exact (List.nodup_cons.mp h).1 (List.mem_cons_of_mem _ List.mem_cons_self)

include inv dat in
/-- Two left moves do not fix the visited dart. -/
theorem VisitData.left_left_ne : st.S.left (st.S.left pl.q) ≠ pl.q := fun e =>
  dat.left_ne inv (by have h := congrArg (⇑st.S.left⁻¹) e; simpa using h)

include inv dat in
/-- Two inverse left moves do not fix the visited dart. -/
theorem VisitData.inv_inv_ne : st.S.left⁻¹ (st.S.left⁻¹ pl.q) ≠ pl.q := fun e =>
  dat.left_ne inv (by have h := congrArg (⇑st.S.left) e; simp at h; exact h.symm)

omit [Fintype D] in
/-- The stack read as a visit is the visit of `q` alone. -/
theorem stackVisit_self (q : D) (ps : StripStack) : stackVisit q ps q = some (stackSecond ps, stackFirst ps) := by
  simp [stackVisit]

omit [Fintype D] in
/-- The stack visit at a dart other than `q` is empty. -/
theorem stackVisit_of_ne {q d : D} (ps : StripStack) (h : d ≠ q) : stackVisit q ps d = none := by
  simp [stackVisit, h]

/-- The first stack items are the leg items of the first stack names. -/
theorem stackA_eq (ps : StripStack) : stackA ps = (stackFirst ps).map Sum.inl := by
  unfold stackA stackFirst
  rw [List.flatMap_def]

/-- The second stack items are the leg items of the second stack names. -/
theorem stackB_eq (ps : StripStack) : stackB ps = (stackSecond ps).map Sum.inl := by
  unfold stackB stackSecond
  rw [List.flatMap_def, List.map_reverse]

include inv in
/-- The darts of a vertex follow each other under `left⁻¹`, the root first. -/
theorem StateInv.step_chain {v : VRec D} (hv : v ∈ st.verts) : StepChain (⇑(st.S.left⁻¹)) (v.root :: v.ds) := by
  have cyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
    inv.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨_, hv, rfl⟩)
  exact stepChain_of_step _ fun i hi => by
    have h := cyc.2.2 i (by omega)
    have e : (i + 1) % (v.root :: v.ds).length = i + 1 := Nat.mod_eq_of_lt hi
    simp only [e] at h
    exact h

include inv in
/-- **The dart before a dart of a vertex**: the dart of the vertex before `w` in its list is `left w`. -/
theorem StateInv.before {v : VRec D} (hv : v ∈ st.verts) {P R : List D} {w : D} (hds : v.ds = P ++ w :: R) :
    P = [] ∨ ∃ P', P = P' ++ [st.S.left w] := by
  rcases P.eq_nil_or_concat with h | ⟨P', p, h⟩
  · exact .inl h
  · right
    refine ⟨P', ?_⟩
    rw [h, List.concat_eq_append]
    have chain := inv.step_chain hv
    rw [hds, h, List.concat_eq_append] at chain
    have e : st.S.left⁻¹ p = w :=
      StepChain.step_of_append (P := v.root :: P') (by
        simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using chain)
    rw [show p = st.S.left w by rw [← e]; simp]

include inv in
/-- **The dart after a dart of a vertex**: the dart of the vertex after `w` in its list is `left⁻¹ w`. -/
theorem StateInv.after {v : VRec D} (hv : v ∈ st.verts) {P R : List D} {w : D} (hds : v.ds = P ++ w :: R) :
    R = [] ∨ ∃ R', R = st.S.left⁻¹ w :: R' := by
  cases R with
  | nil => exact .inl rfl
  | cons r R' =>
      right
      refine ⟨R', ?_⟩
      have chain := inv.step_chain hv
      rw [hds] at chain
      have e : st.S.left⁻¹ w = r :=
        StepChain.step_of_append (P := v.root :: P) (by simpa only [List.cons_append] using chain)
      rw [e]

/-- Replacing an absent corner in a list does nothing. -/
theorem flatMap_replace_of_not_mem' (k : ℕ) (X : List Item) :
    ∀ l : List Item, Sum.inr k ∉ l → l.flatMap (fun i => if i = Sum.inr k then X else [i]) = l
  | [], _ => rfl
  | x :: l, h => by
      rw [List.mem_cons, not_or] at h
      rw [List.flatMap_cons, flatMap_replace_of_not_mem' k X l h.2, ite_eq_right (fun e => h.1 e.symm)]
      rfl

include inv dat in
/-- **The stack around the leaf of `q`**: the white corner before the leaf ends with the first sides of the stack, the
white corner after it starts with its second sides, and the tree without the stack reads the rest. -/
theorem VisitData.stack_segs : ∃ A B P Q, pl.dsQ = P ++ st.S.left pl.q :: pl.q :: st.S.left⁻¹ pl.q :: Q ∧
    st.seg (st.S.left pl.q) = A ++ (stackFirst pl.ps).map Sum.inl ∧
    st.seg (st.S.left⁻¹ pl.q) = (stackSecond pl.ps).map Sum.inl ++ B ∧
    pl.T₀.items = (P.map st.cornerItems).flatten ++ A ++
      Sum.inr (st.cname pl.q) :: (B ++ (Q.map st.cornerItems).flatten) := by
  obtain ⟨P, Q, hds⟩ := dat.split inv
  set kb := st.cname pl.q with hkb
  have hitems := inv.items _ dat.mem_rec
  change (pl.T₀.substAt kb (stackOn pl.ps (.leaf kb))).items = (pl.dsQ.map st.cornerItems).flatten at hitems
  have bQ := dat.blackQ
  have wL : st.black (st.S.left pl.q) = false := by
    have h := OState.black_leftInv st (st.S.left pl.q)
    have e : st.S.left⁻¹ (st.S.left pl.q) = pl.q := by simp
    rw [e, bQ] at h
    cases hc : st.black (st.S.left pl.q)
    · rfl
    · rw [hc] at h; exact absurd h (by decide)
  have wR : st.black (st.S.left⁻¹ pl.q) = false := by rw [OState.black_leftInv, bQ]; rfl
  have ciL : st.cornerItems (st.S.left pl.q) = st.seg (st.S.left pl.q) := by
    simp only [OState.cornerItems, wL, Bool.false_eq_true, ↓reduceIte]
  have ciR : st.cornerItems (st.S.left⁻¹ pl.q) = st.seg (st.S.left⁻¹ pl.q) := by
    simp only [OState.cornerItems, wR, Bool.false_eq_true, ↓reduceIte]
  have ciQ : st.cornerItems pl.q = [Sum.inr kb] := by simp only [OState.cornerItems, bQ, ↓reduceIte, hkb]
  -- the corner leaves just outside the two white corners
  have hP : (P.map st.cornerItems).flatten = [] ∨ ∃ Pf' m, (P.map st.cornerItems).flatten = Pf' ++ [Sum.inr m] := by
    rcases inv.before dat.mem_rec (show pl.dsQ = P ++ st.S.left pl.q :: (pl.q :: st.S.left⁻¹ pl.q :: Q) from hds)
      with h | ⟨P', h⟩
    · left; rw [h]; rfl
    · right
      have hb : st.black (st.S.left (st.S.left pl.q)) = true := by
        have h' := OState.black_leftInv st (st.S.left (st.S.left pl.q))
        rw [show st.S.left⁻¹ (st.S.left (st.S.left pl.q)) = st.S.left pl.q by simp, wL] at h'
        cases hc : st.black (st.S.left (st.S.left pl.q))
        · rw [hc] at h'; exact absurd h' (by decide)
        · rfl
      refine ⟨(P'.map st.cornerItems).flatten, st.cname (st.S.left (st.S.left pl.q)), ?_⟩
      rw [h, List.map_append, List.flatten_append]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        OState.cornerItems, hb, ↓reduceIte]
  have hQ : (Q.map st.cornerItems).flatten = [] ∨ ∃ Qf' m, (Q.map st.cornerItems).flatten = Sum.inr m :: Qf' := by
    rcases inv.after dat.mem_rec (show pl.dsQ = (P ++ [st.S.left pl.q, pl.q]) ++ st.S.left⁻¹ pl.q :: Q by
      rw [hds]; simp) with h | ⟨Q', h⟩
    · left; rw [h]; rfl
    · right
      have hb : st.black (st.S.left⁻¹ (st.S.left⁻¹ pl.q)) = true := by rw [OState.black_leftInv, wR]; rfl
      refine ⟨(Q'.map st.cornerItems).flatten, st.cname (st.S.left⁻¹ (st.S.left⁻¹ pl.q)), ?_⟩
      rw [h]
      simp only [List.map_cons, List.flatten_cons, OState.cornerItems, hb, ↓reduceIte, List.singleton_append]
  rw [hds] at hitems
  simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, ciL, ciR, ciQ] at hitems
  rw [CTree.items_substAt, items_stackOn, stackA_eq, stackB_eq] at hitems
  simp only [CTree.items] at hitems
  -- the leaf of `q` is read once in the tree without the stack
  have nd : (pl.T₀.substAt kb (stackOn pl.ps (.leaf kb))).leaves.Nodup := by
    have h := inv.leaves_nodup
    rw [List.flatMap_def] at h
    exact h.sublist (List.sublist_flatten_of_mem (List.mem_map.mpr ⟨_, dat.mem_rec, rfl⟩))
  have hlv : (pl.T₀.substAt kb (stackOn pl.ps (.leaf kb))).leaves = pl.T₀.leaves :=
    CTree.leaves_substAt_self kb _ (by rw [leaves_stackOn]; rfl) _
  rw [hlv, CTree.leaves_eq_items] at nd
  have hmem : Sum.inr kb ∈ pl.T₀.items := by
    by_contra hn
    rw [flatMap_replace_of_not_mem' kb _ _ hn] at hitems
    exact hn (by rw [hitems]; simp)
  obtain ⟨A₀, B₀, hT₀⟩ := List.append_of_mem hmem
  rw [hT₀, List.filterMap_append, List.filterMap_cons] at nd
  have nA : Sum.inr kb ∉ A₀ := fun h => by
    have := (List.nodup_append.mp nd).2.2 kb (List.mem_filterMap.mpr ⟨_, h, rfl⟩) kb (by simp) rfl
    exact this
  have nB : Sum.inr kb ∉ B₀ := fun h => by
    have hnd := (List.nodup_append.mp nd).2.1
    simp only [Sum.getRight?_inr] at hnd
    exact (List.nodup_cons.mp hnd).1 (List.mem_filterMap.mpr ⟨_, h, rfl⟩)
  rw [hT₀, List.flatMap_append, List.flatMap_cons, flatMap_replace_of_not_mem' kb _ _ nA,
    flatMap_replace_of_not_mem' kb _ _ nB] at hitems
  simp only [↓reduceIte] at hitems
  have notInl : ∀ (l : List ℕ), Sum.inr kb ∉ l.map (Sum.inl : ℕ → Item) := fun l h => by simp at h
  have key : (A₀ ++ (stackFirst pl.ps).map Sum.inl) ++ Sum.inr kb :: ((stackSecond pl.ps).map Sum.inl ++ B₀) =
      ((P.map st.cornerItems).flatten ++ st.seg (st.S.left pl.q)) ++
        Sum.inr kb :: (st.seg (st.S.left⁻¹ pl.q) ++ (Q.map st.cornerItems).flatten) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hitems ⊢
    exact hitems
  obtain ⟨e₁, -, e₂⟩ := (List.append_cons_inj_of_notMem
    (fun h => (List.mem_append.mp h).elim nA (notInl _)) (fun h => (List.mem_append.mp h).elim (notInl _) nB)).mp key
  have legsF : ∀ x ∈ (stackFirst pl.ps).map (Sum.inl : ℕ → Item), ∃ n, x = Sum.inl n := fun x hx => by
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx; exact ⟨n, rfl⟩
  have legsS : ∀ x ∈ (stackSecond pl.ps).map (Sum.inl : ℕ → Item), ∃ n, x = Sum.inl n := fun x hx => by
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx; exact ⟨n, rfl⟩
  obtain ⟨A, hA⟩ := legs_suffix e₁ legsF hP
  obtain ⟨B, hB⟩ := legs_prefix e₂ legsS hQ
  refine ⟨A, B, P, Q, hds, hA, hB, ?_⟩
  rw [hA, ← List.append_assoc] at e₁
  rw [hB, List.append_assoc] at e₂
  rw [hT₀, List.append_cancel_right e₁, List.append_cancel_left e₂]

include inv dat in
/-- **The white corners before the visit**: the sides of the stack at the two ends of the white corners next to the
leaf of `q`, the middles everywhere. -/
theorem VisitData.seg_old (u : D) : st.seg u = st.visX (stackVisit pl.q pl.ps) u ++ st.visCore pl.q pl.ps u ++
    st.visY (stackVisit pl.q pl.ps) u := by
  obtain ⟨A, B, P, Q, -, hA, hB, -⟩ := dat.stack_segs inv
  have hcore : ∀ (X C Y : List Item), st.seg u = X ++ C ++ Y → X = st.visX (stackVisit pl.q pl.ps) u →
      Y = st.visY (stackVisit pl.q pl.ps) u → st.seg u = st.visX (stackVisit pl.q pl.ps) u ++
        st.visCore pl.q pl.ps u ++ st.visY (stackVisit pl.q pl.ps) u := by
    intro X C Y hs hX hY
    have hC : st.visCore pl.q pl.ps u = C := by
      unfold OState.visCore
      rw [← hX, ← hY, hs, List.append_assoc, List.drop_left]
      have : (X ++ (C ++ Y)).length - X.length - Y.length = C.length := by simp
      rw [this, List.take_left]
    rw [hC, ← hX, ← hY]
    exact hs
  by_cases h₁ : u = st.S.left⁻¹ pl.q
  · subst h₁
    refine hcore _ B [] (by rw [hB, List.append_nil]) ?_ ?_
    · unfold OState.visX
      rw [show st.S.left (st.S.left⁻¹ pl.q) = pl.q by simp, stackVisit_self]
      rfl
    · unfold OState.visY
      rw [stackVisit_of_ne _ (dat.inv_inv_ne inv)]
      rfl
  · by_cases h₂ : u = st.S.left pl.q
    · subst h₂
      refine hcore [] A _ (by rw [hA, List.nil_append]) ?_ ?_
      · unfold OState.visX
        rw [stackVisit_of_ne _ (dat.left_left_ne inv)]
        rfl
      · unfold OState.visY
        rw [show st.S.left⁻¹ (st.S.left pl.q) = pl.q by simp, stackVisit_self]
        rfl
    · refine hcore [] (st.seg u) [] (by simp) ?_ ?_
      · have : st.S.left u ≠ pl.q := fun e => h₁ (by rw [← e]; simp)
        unfold OState.visX
        rw [stackVisit_of_ne _ this]
        rfl
      · have : st.S.left⁻¹ u ≠ pl.q := fun e => h₂ (by rw [← e]; simp)
        unfold OState.visY
        rw [stackVisit_of_ne _ this]
        rfl

/-! ### The host and its visits -/

include inv dat in
/-- The host is a cycle of the face walk. -/
theorem VisitData.cycle : IsCycleList (facePerm st.S) pl.L := (inv.records.blackCycle pl.L dat.host).1

/-- Two consecutive entries of a cycle list follow each other under the permutation. -/
theorem IsCycleList.step_of_append {α : Type} {p : Equiv.Perm α} {A B : List α} {x y : α}
    (h : IsCycleList p (A ++ x :: y :: B)) : p x = y := by
  have hi : A.length < (A ++ x :: y :: B).length := by simp
  have e := h.2.2 A.length hi
  have hx : (A ++ x :: y :: B)[A.length] = x := by simp
  have hy : (A.length + 1) % (A ++ x :: y :: B).length = A.length + 1 := Nat.mod_eq_of_lt (by simp)
  simp only [hx, hy] at e
  rw [e]
  simp [List.getElem_append_right]

include inv dat in
/-- **The host is listed from the edge after the corner `q`.** -/
theorem VisitData.head : ∃ L₁, pl.L = st.S.left pl.q :: L₁ := by
  have cyc := dat.cycle inv
  obtain ⟨x, L₁, hx⟩ := List.exists_cons_of_ne_nil cyc.ne_nil
  have cyc' : IsCycleList (facePerm st.S) (x :: L₁) := hx ▸ cyc
  have hl := dat.last
  rw [hx, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at hl
  have h := cyc'.apply_getLast
  rw [hl] at h
  have hq : facePerm st.S (st.S.right pl.q) = st.S.left pl.q := by
    show st.S.left (st.S.right (st.S.right pl.q)) = _
    rw [st.C.pairInvolutive]
  rw [hq] at h
  exact ⟨L₁, by rw [hx, h]⟩

include dat in
/-- **The host ends with the edge before the corner `q`.** -/
theorem VisitData.tail : ∃ L₂, pl.L = L₂ ++ [st.S.right pl.q] := by
  rcases pl.L.eq_nil_or_concat with h | ⟨L₂, e, h⟩
  · have := dat.last; rw [h] at this; simp at this
  · refine ⟨L₂, ?_⟩
    have hl := dat.last
    rw [h, List.concat_eq_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton, Option.some.injEq] at hl
    rw [h, List.concat_eq_append, hl]

include dat in
/-- The visit records nothing at the visited dart. -/
theorem VisitData.csd_q : pl.csd pl.q = none := by
  have h := dat.csd_some pl.q
  cases hc : pl.csd pl.q with
  | none => rfl
  | some xy => exact absurd ((h.mp (by rw [hc]; rfl)).2) (fun hne => hne rfl)

include dat in
/-- A visited corner is a corner of the host other than `q`. -/
theorem VisitData.csd_on {d : D} {xy : List ℕ × List ℕ} (h : pl.csd d = some xy) : st.S.left d ∈ pl.L ∧ d ≠ pl.q :=
  (dat.csd_some d).mp (by rw [h]; rfl)

include dat in
/-- Every visited corner other than the endpoint has corner sides. -/
theorem VisitData.csd_isSome {d : D} (h₁ : st.S.left d ∈ pl.L) (h₂ : d ≠ pl.q) : ∃ xy, pl.csd d = some xy :=
  Option.isSome_iff_exists.mp ((dat.csd_some d).mpr ⟨h₁, h₂⟩)

include dat in
/-- Corners outside the visit or at the endpoint have no corner sides. -/
theorem VisitData.csd_none {d : D} (h : st.S.left d ∉ pl.L ∨ d = pl.q) : pl.csd d = none := by
  cases hc : pl.csd d with
  | none => rfl
  | some xy =>
      obtain ⟨h₁, h₂⟩ := dat.csd_on hc
      rcases h with h | h
      · exact absurd h₁ h
      · exact absurd h h₂

include dat in
/-- At an edge of the host, the corner before it is visited unless it is `q`. -/
theorem VisitData.csd_before {e : D} (he : e ∈ pl.L) (hne : e ≠ st.S.left pl.q) :
    ∃ xy, pl.csd (st.S.left⁻¹ e) = some xy :=
  dat.csd_isSome (by simpa using he) fun h => hne (by rw [← h]; simp)

include inv dat in
/-- At an edge of the host, the corner after it is visited unless it is `q`. -/
theorem VisitData.csd_after {e : D} (he : e ∈ pl.L) (hne : st.S.right e ≠ pl.q) :
    ∃ xy, pl.csd (st.S.right e) = some xy :=
  dat.csd_isSome ((dat.cycle inv).apply_mem he) hne

end Basic

/-! ### The junctions of the host -/

/-- The legs of a leaf of a host: those of a fringe tree; a corner has none. -/
def HLeaf.legsOf : HLeaf → List ℕ
  | .fringe _ f => f.legs
  | .corner _ _ => []

/-- A visit as a run element: its entering side, the legs of its leaf, its leaving side. -/
def visTriple (h : HLeaf × (List ℕ × List ℕ)) : List ℕ × List ℕ × List ℕ := (h.2.1, h.1.legsOf, h.2.2)

/-- Zipping the fringe leaves with the sides gives the fringe visits. -/
theorem zip_fringeLeaves_map_visTriple : ∀ (fs : List (Bool × CTree)) (xys : List (List ℕ × List ℕ)),
    ((fringeLeaves fs).zip xys).map visTriple = fringeVisits fs xys
  | [], _ => rfl
  | _ :: _, [] => rfl
  | f :: fs, xy :: xys => by
      have ih := zip_fringeLeaves_map_visTriple fs xys
      simp only [fringeLeaves, fringeVisits] at ih ⊢
      simp only [List.map_cons, List.zip_cons_cons, ih]
      rfl

/-- The second components of the zipped fringe leaves are the sides. -/
theorem zip_fringeLeaves_map_snd : ∀ (fs : List (Bool × CTree)) (xys : List (List ℕ × List ℕ)),
    xys.length = fs.length → ((fringeLeaves fs).zip xys).map (fun h => h.2) = xys
  | [], [], _ => rfl
  | f :: fs, xy :: xys, h => by
      have ih := zip_fringeLeaves_map_snd fs xys (by simpa using h)
      simp only [fringeLeaves] at ih ⊢
      simp only [List.map_cons, List.zip_cons_cons, ih]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The ends of the fringe visits are the sides. -/
theorem fringeVisits_map_ends : ∀ (fs : List (Bool × CTree)) (xys : List (List ℕ × List ℕ)),
    xys.length = fs.length → (fringeVisits fs xys).map (fun z => (z.1, z.2.2)) = xys
  | [], [], _ => rfl
  | f :: fs, xy :: xys, h => by
      have ih := fringeVisits_map_ends fs xys (by simpa using h)
      simp only [fringeVisits] at ih ⊢
      simp only [List.map_cons, List.zip_cons_cons, ih]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The legs of a run of visits without the cups, read on a nonempty run. -/
theorem visitsOld_eq : ∀ (z : List ℕ × List ℕ × List ℕ) (zs : List (List ℕ × List ℕ × List ℕ)),
    visitsOld (z :: zs) = z.1 ++ (z :: zs).flatMap (fun u => u.2.1) ++ ((z :: zs).getLast (List.cons_ne_nil _ _)).2.2
  | z, [] => by simp [visitsOld, visitsTail]
  | z, z₁ :: zs => by
      have ih := visitsOld_eq z₁ zs
      simp only [visitsOld] at ih ⊢
      rw [show visitsTail (z :: z₁ :: zs) = z.2.1 ++ visitsTail (z₁ :: zs) from rfl]
      have ih' : visitsTail (z₁ :: zs) = (z₁ :: zs).flatMap (fun u => u.2.1) ++
          ((z₁ :: zs).getLast (List.cons_ne_nil _ _)).2.2 := by
        rw [List.append_assoc] at ih
        exact List.append_cancel_left ih
      rw [ih', List.getLast_cons_cons]
      simp only [List.flatMap_cons, List.append_assoc]

namespace OState

variable (st : OState D)

/-- **The items of the junction of the edge `e` for the visits `g`**: the leaving side of the visit of the corner
before the edge, the legs `F` of its fringes, the entering side of the visit of the corner after it. -/
def jItems (g : D → Option (List ℕ × List ℕ)) (F : List ℕ) (e : D) : List Item :=
  ((((g (st.S.left⁻¹ e)).map Prod.snd).getD []) ++ F ++ (((g (st.S.right e)).map Prod.fst).getD [])).map Sum.inl

end OState

section Junction

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : VisitPlan D} (dat : VisitData st pl)

include inv dat in
/-- The host holds each edge once. -/
theorem VisitData.nodup_l : pl.L.Nodup := (dat.cycle inv).nodup

include inv dat in
/-- **The first visit is along the edge after `q`**: its entering side starts the junction of that edge. -/
theorem VisitData.junction_first :
    (st.junction pl.fsd pl.csd (st.S.left pl.q)).head?.map (fun z => z.1) = some (stackFirst pl.ps) := by
  obtain ⟨L₁, hL⟩ := dat.head inv
  have hfirst := dat.first
  have hvl : st.visitList pl.L pl.fsd pl.csd = st.visitGroup pl.fsd pl.csd (st.S.left pl.q) ++
      L₁.flatMap (st.visitGroup pl.fsd pl.csd) := by
    rw [OState.visitList, hL, List.flatMap_cons]
  have hmem : st.S.left pl.q ∈ pl.L := by rw [hL]; exact List.mem_cons_self
  have hprev : pl.csd (st.S.left⁻¹ (st.S.left pl.q)) = none := by
    rw [show st.S.left⁻¹ (st.S.left pl.q) = pl.q by simp]; exact dat.csd_q
  have hlen := dat.fsd_len _ hmem
  have hjun : st.junction pl.fsd pl.csd (st.S.left pl.q) =
      fringeVisits (st.fringes (st.S.left pl.q)) (pl.fsd (st.S.left pl.q)) ++
        ((pl.csd (st.S.right (st.S.left pl.q))).map fun xy => (xy.1, ([] : List ℕ), ([] : List ℕ))).toList := by
    unfold OState.junction; rw [hprev]; rfl
  rw [hvl] at hfirst
  rw [hjun]
  unfold OState.visitGroup at hfirst
  by_cases hf : st.fringes (st.S.left pl.q) = []
  · rw [hf] at hlen hfirst ⊢
    have hxy : pl.fsd (st.S.left pl.q) = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    rw [hxy] at hfirst ⊢
    cases hc : pl.csd (st.S.right (st.S.left pl.q)) with
    | some xy =>
        rw [hc] at hfirst
        simpa [fringeLeaves, fringeVisits] using hfirst
    | none =>
        exfalso
        have hrq : st.S.right (st.S.left pl.q) = pl.q := by
          by_contra hne
          obtain ⟨xy, hxy'⟩ := dat.csd_after inv hmem hne
          rw [hc] at hxy'
          cases hxy'
        have e₁ : st.S.left pl.q = st.S.right pl.q := by
          have h := congrArg st.S.right hrq
          rwa [st.C.pairInvolutive] at h
        have hL₁ : L₁ = [] := by
          cases hl₁ : L₁ with
          | nil => rfl
          | cons x xs =>
              exfalso
              have nd := dat.nodup_l inv
              have hlast := dat.last
              rw [hL, hl₁] at nd hlast
              rw [List.getLast?_cons_cons] at hlast
              have hm : st.S.right pl.q ∈ x :: xs := List.mem_of_getLast? hlast
              rw [← e₁] at hm
              exact (List.nodup_cons.mp nd).1 hm
        apply dat.ne
        rw [hvl, hL₁]
        simp [OState.visitGroup, hf, hxy, hc, fringeLeaves]
  · obtain ⟨f, fs, hff⟩ := List.exists_cons_of_ne_nil hf
    rw [hff] at hlen hfirst ⊢
    obtain ⟨xy, xys, hxy⟩ : ∃ xy xys, pl.fsd (st.S.left pl.q) = xy :: xys := by
      cases hc : pl.fsd (st.S.left pl.q) with
      | nil => rw [hc] at hlen; simp at hlen
      | cons xy xys => exact ⟨xy, xys, rfl⟩
    rw [hxy] at hfirst ⊢
    simp only [fringeLeaves, List.map_cons, List.zip_cons_cons, List.cons_append, List.head?_cons,
      Option.map_some] at hfirst
    simp only [fringeVisits, List.zip_cons_cons, List.map_cons, List.cons_append, List.head?_cons, Option.map_some]
    exact hfirst

include inv dat in
/-- **The last visit is along the edge before `q`**: its leaving side ends the junction of that edge. -/
theorem VisitData.junction_last :
    (st.junction pl.fsd pl.csd (st.S.right pl.q)).getLast?.map (fun z => z.2.2) = some (stackSecond pl.ps) := by
  obtain ⟨L₂, hL⟩ := dat.tail
  have hfinal := dat.final
  have hvl : st.visitList pl.L pl.fsd pl.csd = L₂.flatMap (st.visitGroup pl.fsd pl.csd) ++
      st.visitGroup pl.fsd pl.csd (st.S.right pl.q) := by
    rw [OState.visitList, hL, List.flatMap_append, List.flatMap_singleton]
  have hmem : st.S.right pl.q ∈ pl.L := by rw [hL]; simp
  have hnext : pl.csd (st.S.right (st.S.right pl.q)) = none := by rw [st.C.pairInvolutive]; exact dat.csd_q
  have hlen := dat.fsd_len _ hmem
  have hgrp : st.visitGroup pl.fsd pl.csd (st.S.right pl.q) =
      (fringeLeaves (st.fringes (st.S.right pl.q))).zip (pl.fsd (st.S.right pl.q)) := by
    unfold OState.visitGroup; rw [hnext]; simp
  have hjun : st.junction pl.fsd pl.csd (st.S.right pl.q) =
      ((pl.csd (st.S.left⁻¹ (st.S.right pl.q))).map fun xy => (([] : List ℕ), ([] : List ℕ), xy.2)).toList ++
        fringeVisits (st.fringes (st.S.right pl.q)) (pl.fsd (st.S.right pl.q)) := by
    unfold OState.junction; rw [hnext]; simp
  rw [hvl, hgrp] at hfinal
  rw [hjun]
  by_cases hf : st.fringes (st.S.right pl.q) = []
  · rw [hf] at hlen hfinal ⊢
    have hxy : pl.fsd (st.S.right pl.q) = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    rw [hxy] at hfinal ⊢
    simp only [fringeLeaves, List.map_nil, List.zip_nil_left, List.append_nil, fringeVisits] at hfinal ⊢
    rcases L₂.eq_nil_or_concat with h₂ | ⟨L₃, e', h₂⟩
    · rw [h₂] at hfinal; simp at hfinal
    · rw [h₂, List.concat_eq_append] at hL hfinal
      have hstep : facePerm st.S e' = st.S.right pl.q := by
        have hc := dat.cycle inv
        rw [hL] at hc
        exact IsCycleList.step_of_append (A := L₃) (B := [])
          (by simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hc)
      have he'mem : e' ∈ pl.L := by rw [hL]; simp
      have he'ne : st.S.right e' ≠ pl.q := by
        intro e
        have nd := dat.nodup_l inv
        rw [hL] at nd
        have hdis := (List.nodup_append.mp nd).2.2 e' (by simp) (st.S.right pl.q) (by simp)
        exact hdis (by rw [← e, st.C.pairInvolutive])
      obtain ⟨xy, hxy'⟩ := dat.csd_after inv he'mem he'ne
      have hprev : st.S.left⁻¹ (st.S.right pl.q) = st.S.right e' := by
        rw [← hstep]; show st.S.left⁻¹ (st.S.left (st.S.right e')) = _; simp
      rw [hprev, hxy']
      rw [List.flatMap_append, List.flatMap_singleton] at hfinal
      have hg : st.visitGroup pl.fsd pl.csd e' = (fringeLeaves (st.fringes e')).zip (pl.fsd e') ++
          [(HLeaf.corner (st.cname (st.S.right e')) (st.C.shore (st.S.right e')), xy)] := by
        unfold OState.visitGroup; rw [hxy']; rfl
      rw [hg, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_singleton] at hfinal
      simpa using hfinal
  · have hne : (fringeLeaves (st.fringes (st.S.right pl.q))).zip (pl.fsd (st.S.right pl.q)) ≠ [] := by
      obtain ⟨f, fs, hff⟩ := List.exists_cons_of_ne_nil hf
      rw [hff] at hlen ⊢
      cases hc : pl.fsd (st.S.right pl.q) with
      | nil => rw [hc] at hlen; simp at hlen
      | cons xy xys => simp [fringeLeaves]
    have hne' : fringeVisits (st.fringes (st.S.right pl.q)) (pl.fsd (st.S.right pl.q)) ≠ [] := by
      obtain ⟨f, fs, hff⟩ := List.exists_cons_of_ne_nil hf
      rw [hff] at hlen ⊢
      cases hc : pl.fsd (st.S.right pl.q) with
      | nil => rw [hc] at hlen; simp at hlen
      | cons xy xys => simp [fringeVisits]
    rw [List.getLast?_append_of_ne_nil _ hne] at hfinal
    rw [List.getLast?_append_of_ne_nil _ hne']
    have e₁ := congrArg (fun l => l.getLast?.map Prod.snd) (zip_fringeLeaves_map_snd _ _ hlen)
    have e₂ := congrArg (fun l => l.getLast?.map Prod.snd) (fringeVisits_map_ends _ _ hlen)
    simp only [List.getLast?_map, Option.map_map] at e₁ e₂
    rw [← hfinal]
    exact e₂.trans e₁.symm

include inv dat in
/-- Every edge of the host has a nonempty junction. -/
theorem VisitData.junction_ne {e : D} (he : e ∈ pl.L) : st.junction pl.fsd pl.csd e ≠ [] := by
  by_cases h : e = st.S.left pl.q
  · intro h0
    have := dat.junction_first inv
    rw [← h, h0] at this
    simp at this
  · obtain ⟨xy, hxy⟩ := dat.csd_before he h
    unfold OState.junction
    rw [hxy]
    simp

include inv dat in
/-- **The junction of an edge of the host before the visit**: the sides of the stack at its ends, the legs of its
fringes between them. -/
theorem VisitData.junction_old {e : D} (he : e ∈ pl.L) :
    st.jItems (stackVisit pl.q pl.ps) (st.deco.fringeLegs e) e =
      (visitsOld (st.junction pl.fsd pl.csd e)).map Sum.inl := by
  obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil (dat.junction_ne inv he)
  have hA : (st.junction pl.fsd pl.csd e).flatMap (fun u => u.2.1) = st.deco.fringeLegs e := by
    unfold OState.junction
    rw [List.flatMap_append, List.flatMap_append, legs_fringeVisits _ _ (dat.fsd_len e he)]
    cases pl.csd (st.S.left⁻¹ e) <;> cases pl.csd (st.S.right e) <;> simp [Deco.fringeLegs, OState.deco]
  have hhead : z.1 = ((stackVisit pl.q pl.ps (st.S.left⁻¹ e)).map Prod.snd).getD [] := by
    by_cases h : e = st.S.left pl.q
    · have hf := dat.junction_first inv
      rw [← h, hz] at hf
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hf
      rw [hf, h, show st.S.left⁻¹ (st.S.left pl.q) = pl.q by simp, stackVisit_self]
      rfl
    · obtain ⟨xy, hxy⟩ := dat.csd_before he h
      have hz' := hz
      unfold OState.junction at hz'
      rw [hxy] at hz'
      simp only [Option.map_some, Option.toList_some, List.cons_append, List.cons.injEq] at hz'
      rw [← hz'.1, stackVisit_of_ne _ (fun e' => h (by rw [← e']; simp))]
      rfl
  have hlast : ((z :: zs).getLast (List.cons_ne_nil _ _)).2.2 =
      ((stackVisit pl.q pl.ps (st.S.right e)).map Prod.fst).getD [] := by
    by_cases h : st.S.right e = pl.q
    · have hl := dat.junction_last inv
      have he' : e = st.S.right pl.q := by rw [← h, st.C.pairInvolutive]
      rw [← he', hz, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hl
      simp only [Option.map_some, Option.some.injEq] at hl
      rw [hl, h, stackVisit_self]
      rfl
    · obtain ⟨xy, hxy⟩ := dat.csd_after inv he h
      have hz' : st.junction pl.fsd pl.csd e = (((pl.csd (st.S.left⁻¹ e)).map fun xy =>
          (([] : List ℕ), ([] : List ℕ), xy.2)).toList ++ fringeVisits (st.fringes e) (pl.fsd e)) ++
          [(xy.1, ([] : List ℕ), ([] : List ℕ))] := by
        unfold OState.junction; rw [hxy]; rfl
      have hg : (z :: zs).getLast (List.cons_ne_nil _ _) = (xy.1, ([] : List ℕ), ([] : List ℕ)) := by
        have := congrArg List.getLast? (hz.symm.trans hz')
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast?_append_of_ne_nil _
          (List.cons_ne_nil _ _), List.getLast?_singleton] at this
        exact Option.some.inj this
      rw [hg, stackVisit_of_ne _ h]
      rfl
  have hA' := hA
  rw [hz] at hA'
  rw [hz, visitsOld_eq, hA', hhead, hlast]
  rfl

include dat in
/-- **The junction of an edge of the host after the visit**: the visits along it. -/
theorem VisitData.junction_new {e : D} (he : e ∈ pl.L) :
    st.jItems pl.csd ((replayFringes (stackWord pl.ps) (st.fringes e) (pl.fsd e)).flatMap fun f => f.2.legs) e =
      (visitsLegs (st.junction pl.fsd pl.csd e)).map Sum.inl := by
  unfold OState.jItems OState.junction
  rw [legs_replayFringes _ _ _ (dat.fsd_len e he)]
  cases pl.csd (st.S.left⁻¹ e) <;> cases pl.csd (st.S.right e) <;> simp [visitsLegs]

include inv dat in
/-- **Away from the host the junctions are kept.** -/
theorem VisitData.junction_off {e : D} (he : e ∉ pl.L) :
    st.jItems (stackVisit pl.q pl.ps) (st.deco.fringeLegs e) e =
      st.jItems pl.csd ((replayFringes (stackWord pl.ps) (st.fringes e) (pl.fsd e)).flatMap fun f => f.2.legs) e := by
  have h₁ : stackVisit pl.q pl.ps (st.S.left⁻¹ e) = none :=
    stackVisit_of_ne _ fun h => he (by
      obtain ⟨L₁, hL⟩ := dat.head inv
      rw [hL, show e = st.S.left pl.q by rw [← h]; simp]; exact List.mem_cons_self)
  have h₂ : stackVisit pl.q pl.ps (st.S.right e) = none :=
    stackVisit_of_ne _ fun h => he (by
      obtain ⟨L₂, hL⟩ := dat.tail
      rw [hL, show e = st.S.right pl.q by rw [← h, st.C.pairInvolutive]]; simp)
  have h₃ : pl.csd (st.S.left⁻¹ e) = none := dat.csd_none (.inl (by simpa using he))
  have h₄ : pl.csd (st.S.right e) = none := dat.csd_none (.inl fun h => he (by
    have := (dat.cycle inv).inv_apply_mem h
    simpa [facePerm] using this))
  unfold OState.jItems
  rw [h₁, h₂, h₃, h₄, dat.fsd_off e he, replayFringes_nil]
  rfl

include inv dat in
/-- **A unit of a white face changes by the cups of the junction of its edge.** -/
theorem VisitData.unit_cupsIn {w w' : D} (hw : facePerm st.S w' = w) :
    CupsIn (st.deco.unit (st.visX (stackVisit pl.q pl.ps)) (st.visCore pl.q pl.ps)
        (st.visY (stackVisit pl.q pl.ps)) w w')
      ((st.visit₁ pl).deco.unit (st.visX pl.csd) (st.visCore pl.q pl.ps) (st.visY pl.csd) w w')
      (st.visCupsAt pl.L pl.fsd pl.csd w) := by
  have hl : st.S.left (st.S.right w') = w := hw
  have hrr : st.S.right (st.S.right w) = w := st.C.pairInvolutive w
  have hold : st.deco.unit (st.visX (stackVisit pl.q pl.ps)) (st.visCore pl.q pl.ps)
      (st.visY (stackVisit pl.q pl.ps)) w w' = st.visCore pl.q pl.ps (st.S.right w) ++
        st.jItems (stackVisit pl.q pl.ps) (st.deco.fringeLegs (st.S.right w)) (st.S.right w) := by
    simp only [Deco.unit, OState.jItems, OState.visX, OState.visY, List.map_append, List.append_assoc]
    rw [show st.deco.right = st.S.right from rfl, hl, hrr]
  have hnew : (st.visit₁ pl).deco.unit (st.visX pl.csd) (st.visCore pl.q pl.ps) (st.visY pl.csd) w w' =
      st.visCore pl.q pl.ps (st.S.right w) ++ st.jItems pl.csd
        ((replayFringes (stackWord pl.ps) (st.fringes (st.S.right w)) (pl.fsd (st.S.right w))).flatMap
          fun f => f.2.legs) (st.S.right w) := by
    simp only [Deco.unit, OState.jItems, OState.visX, OState.visY, List.map_append, List.append_assoc]
    rw [show (st.visit₁ pl).deco.right = st.S.right from rfl, hl, hrr]
    rfl
  rw [hold, hnew]
  unfold OState.visCupsAt
  by_cases he : st.S.right w ∈ pl.L
  · rw [ite_eq_left he, dat.junction_old inv he, dat.junction_new he]
    simpa using (CupsIn.refl (st.visCore pl.q pl.ps (st.S.right w))).append (cupsIn_visits _)
  · rw [ite_eq_right he, dat.junction_off inv he]
    exact CupsIn.refl _

include inv dat in
/-- **The run of units of a white face changes by the cups of its junctions.** -/
theorem VisitData.run_cupsIn {Lw : List D} (hcyc : IsCycleList (facePerm st.S) Lw) :
    CupsIn (runOf (st.deco.unit (st.visX (stackVisit pl.q pl.ps)) (st.visCore pl.q pl.ps)
        (st.visY (stackVisit pl.q pl.ps))) (Lw.getLast hcyc.ne_nil) Lw)
      (runOf ((st.visit₁ pl).deco.unit (st.visX pl.csd) (st.visCore pl.q pl.ps) (st.visY pl.csd))
        (Lw.getLast hcyc.ne_nil) Lw)
      (chainCups (fun w _ => st.visCupsAt pl.L pl.fsd pl.csd w) (Lw.getLast hcyc.ne_nil) Lw) :=
  runOf_cupsIn _ _ Lw fun pr hpr => dat.unit_cupsIn inv (pairsOf_step hcyc pr hpr)

end Junction

/-! ### The cups of the host -/

/-- The cup of a leaving side with the first of a run of visits. -/
def bridgeY : Option (List ℕ) → List (List ℕ × List ℕ × List ℕ) → List (List ℕ × List ℕ)
  | some y, z :: _ => [(y, z.1.reverse)]
  | _, _ => []

/-- The names of the cups of a visit are its legs. -/
theorem cupNames_visitsCups_visTriple : ∀ hs : List (HLeaf × (List ℕ × List ℕ)),
    cupNames (visitsCups (hs.map visTriple)) = visitLegs (visitNames hs)
  | [] => rfl
  | [_] => rfl
  | h :: h' :: hs => by
      have ih := cupNames_visitsCups_visTriple (h' :: hs)
      simp only [List.map_cons] at ih ⊢
      simp only [visitsCups, cupNames, List.flatMap_cons] at ih ⊢
      rw [ih]
      simp [visitNames, visitLegs, visTriple]

/-- The cups of the visit names are the product of the join values of their cup pairs. -/
theorem visitCups_eq_prod : ∀ (hs : List (HLeaf × (List ℕ × List ℕ))) (ℓ : ℕ → ℕ),
    visitCups (visitNames hs) ℓ = ((visitsCups (hs.map visTriple)).map fun p => joinVal p.1 p.2 ℓ).prod
  | [], _ => rfl
  | [_], _ => rfl
  | h :: h' :: hs, ℓ => by
      have ih := visitCups_eq_prod (h' :: hs) ℓ
      simp only [List.map_cons] at ih ⊢
      simp only [visitsCups, List.map_cons, List.prod_cons] at ih ⊢
      rw [← ih]
      rfl

namespace OState

variable (st : OState D)

/-- The visits of the leaves along the edge `e`, as a run. -/
def groupRun (fsd : D → List (List ℕ × List ℕ)) (csd : D → Option (List ℕ × List ℕ)) (e : D) :
    List (List ℕ × List ℕ × List ℕ) :=
  (st.visitGroup fsd csd e).map visTriple

end OState

/-- The run of a dart is its fringe visits followed by the corner visit, if any. -/
theorem OState.groupRun_eq (st : OState D) (fsd : D → List (List ℕ × List ℕ)) (csd : D → Option (List ℕ × List ℕ))
    (e : D) : st.groupRun fsd csd e = fringeVisits (st.fringes e) (fsd e) ++
      ((csd (st.S.right e)).map fun xy => (xy.1, ([] : List ℕ), xy.2)).toList := by
  unfold OState.groupRun OState.visitGroup
  rw [List.map_append, zip_fringeLeaves_map_visTriple]
  cases csd (st.S.right e) <;> rfl

/-- **The cups of the junction of an edge**: the cup of the leaving side of the visit before the edge with the first
visit along it, and the cups between the visits along it. -/
theorem OState.junction_cups (st : OState D) (fsd : D → List (List ℕ × List ℕ))
    (csd : D → Option (List ℕ × List ℕ)) (e : D) :
    visitsCups (st.junction fsd csd e) =
      bridgeY ((csd (st.S.left⁻¹ e)).map Prod.snd) (st.groupRun fsd csd e) ++ visitsCups (st.groupRun fsd csd e) := by
  rw [OState.groupRun_eq]
  unfold OState.junction
  have last : visitsCups (fringeVisits (st.fringes e) (fsd e) ++
      ((csd (st.S.right e)).map fun xy => (xy.1, ([] : List ℕ), ([] : List ℕ))).toList) =
      visitsCups (fringeVisits (st.fringes e) (fsd e) ++
        ((csd (st.S.right e)).map fun xy => (xy.1, ([] : List ℕ), xy.2)).toList) := by
    cases csd (st.S.right e) with
    | none => rfl
    | some xy => exact visitsCups_last _ _ _ _ _
  have head : ∀ y, bridgeY (some y) (fringeVisits (st.fringes e) (fsd e) ++
      ((csd (st.S.right e)).map fun xy => (xy.1, ([] : List ℕ), ([] : List ℕ))).toList) =
      bridgeY (some y) (fringeVisits (st.fringes e) (fsd e) ++
        ((csd (st.S.right e)).map fun xy => (xy.1, ([] : List ℕ), xy.2)).toList) := by
    intro y
    generalize fringeVisits (st.fringes e) (fsd e) = fv
    cases fv with
    | cons z zs => rfl
    | nil => cases csd (st.S.right e) <;> rfl
  cases hc : csd (st.S.left⁻¹ e) with
  | none =>
      simp only [Option.map_none, Option.toList, List.nil_append, bridgeY]
      exact last
  | some xy =>
      simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append]
      rw [← head xy.2, ← last]
      generalize fringeVisits (st.fringes e) (fsd e) ++
          ((csd (st.S.right e)).map fun xy => (xy.1, ([] : List ℕ), ([] : List ℕ))).toList = zs
      cases zs with
      | nil => rfl
      | cons z zs => rfl

/-- The bridge of a nonempty list followed by more is the bridge of the list. -/
theorem bridgeY_append (o : Option (List ℕ)) {zs : List (List ℕ × List ℕ × List ℕ)} (h : zs ≠ [])
    (zs' : List (List ℕ × List ℕ × List ℕ)) : bridgeY o (zs ++ zs') = bridgeY o zs := by
  obtain ⟨z, zs, rfl⟩ := List.exists_cons_of_ne_nil h
  cases o <;> rfl

/-- The bridge of visits ending in `c` is the bridge at the last side of `c`. -/
theorem visitsBridge_last (zs : List (List ℕ × List ℕ × List ℕ)) (c : List ℕ × List ℕ × List ℕ)
    (R : List (List ℕ × List ℕ × List ℕ)) : visitsBridge (zs ++ [c]) R = bridgeY (some c.2.2) R := by
  unfold visitsBridge
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
  cases R <;> rfl

section Cups

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : VisitPlan D} (dat : VisitData st pl)

include inv dat in
/-- **The cups of the junctions of the host are the cups between its consecutive visits.** -/
theorem VisitData.all_cups : st.visAllCups pl.L pl.fsd pl.csd =
    visitsCups ((st.visitList pl.L pl.fsd pl.csd).map visTriple) := by
  have key : ∀ (M' : List D) (a : D) (N : List D), pl.L = N ++ a :: M' →
      (a :: M').flatMap (fun e => visitsCups (st.junction pl.fsd pl.csd e)) =
        bridgeY ((pl.csd (st.S.left⁻¹ a)).map Prod.snd) ((a :: M').flatMap (st.groupRun pl.fsd pl.csd)) ++
          visitsCups ((a :: M').flatMap (st.groupRun pl.fsd pl.csd)) := by
    intro M'
    induction M' with
    | nil =>
        intro a N _
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact st.junction_cups _ _ a
    | cons b M'' ih =>
        intro a N hL
        have hab : facePerm st.S a = b :=
          IsCycleList.step_of_append (A := N) (B := M'') (by rw [← hL]; exact dat.cycle inv)
        have ha : st.S.right a ≠ pl.q := by
          intro e
          have ha' : a = st.S.right pl.q := by rw [← e, st.C.pairInvolutive]
          have nd := dat.nodup_l inv
          have hl := dat.last
          rw [hL] at nd hl
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons] at hl
          have hm : st.S.right pl.q ∈ b :: M'' := List.mem_of_getLast? hl
          rw [← ha'] at hm
          exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 hm
        have hamem : a ∈ pl.L := by rw [hL]; simp
        obtain ⟨xy, hxy⟩ := dat.csd_after inv hamem ha
        have hprev : st.S.left⁻¹ b = st.S.right a := by
          rw [← hab]; show st.S.left⁻¹ (st.S.left (st.S.right a)) = _; simp
        have ih' := ih b (N ++ [a]) (by rw [hL]; simp)
        rw [hprev, hxy] at ih'
        have hTa : st.groupRun pl.fsd pl.csd a =
            fringeVisits (st.fringes a) (pl.fsd a) ++ [(xy.1, ([] : List ℕ), xy.2)] := by
          rw [OState.groupRun_eq, hxy]; rfl
        have hne : st.groupRun pl.fsd pl.csd a ≠ [] := by rw [hTa]; simp
        have hR : (a :: b :: M'').flatMap (st.groupRun pl.fsd pl.csd) =
            st.groupRun pl.fsd pl.csd a ++ (b :: M'').flatMap (st.groupRun pl.fsd pl.csd) := by
          simp only [List.flatMap_cons]
        rw [List.flatMap_cons, st.junction_cups, ih', hR, bridgeY_append _ hne, visitsCups_append]
        rw [show visitsBridge (st.groupRun pl.fsd pl.csd a) ((b :: M'').flatMap (st.groupRun pl.fsd pl.csd)) =
            bridgeY (some xy.2) ((b :: M'').flatMap (st.groupRun pl.fsd pl.csd)) by
          rw [hTa, visitsBridge_last]]
        simp only [Option.map_some, List.append_assoc]
  obtain ⟨L₁, hL⟩ := dat.head inv
  have h := key L₁ (st.S.left pl.q) [] (by rw [hL]; rfl)
  rw [show st.S.left⁻¹ (st.S.left pl.q) = pl.q by simp, dat.csd_q] at h
  unfold OState.visAllCups OState.visitList
  rw [hL, h, List.map_flatMap]
  rfl

include inv dat in
/-- The cups of the host join the leaving side of a visit to the entering side of another. -/
theorem VisitData.mem_allCups {p : List ℕ × List ℕ} (hp : p ∈ st.visAllCups pl.L pl.fsd pl.csd) :
    ∃ h ∈ st.visitList pl.L pl.fsd pl.csd, ∃ h' ∈ st.visitList pl.L pl.fsd pl.csd, p = (h.2.2, h'.2.1.reverse) := by
  rw [dat.all_cups inv] at hp
  obtain ⟨z, hz, z', hz', rfl⟩ := mem_visitsCups hp
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.dropLast_subset _ hz)
  obtain ⟨h', hh', rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail hz')
  exact ⟨h, hh, h', hh', rfl⟩

include inv dat in
/-- The names of the cups of the host are the new names. -/
theorem VisitData.cupNames_all : cupNames (st.visAllCups pl.L pl.fsd pl.csd) =
    visitLegs (visitNames (st.visitList pl.L pl.fsd pl.csd)) := by
  rw [dat.all_cups inv, cupNames_visitsCups_visTriple]

include inv dat in
/-- The cups of the host carry the word of the stack and its dual. -/
theorem VisitData.cups_letters : ∀ p ∈ st.visAllCups pl.L pl.fsd pl.csd,
    ∃ Y : Word, p.1.map st.ltr = Y ∧ p.2.map st.ltr = Y.map flipLetter := by
  intro p hp
  obtain ⟨h, hh, h', hh', rfl⟩ := dat.mem_allCups inv hp
  refine ⟨stackWord pl.ps, (dat.sides h hh).2, ?_⟩
  rw [List.map_reverse, (dat.sides h' hh').1]
  simp [WordNode.dualWord, flipLetter, SymPlGH.Record.Direct.dualLetter, List.map_reverse]

omit [Fintype D] [DecidableEq D] in
/-- The cups of a run of entries are cups of its darts. -/
theorem mem_chainCups' {cupsOf : D → List (List ℕ × List ℕ)} {p : List ℕ × List ℕ} :
    ∀ {g : D} {L : List D}, p ∈ chainCups (fun w _ => cupsOf w) g L → ∃ w ∈ L, p ∈ cupsOf w
  | _, [], h => absurd h List.not_mem_nil
  | g, w :: ws, h => by
      simp only [chainCups, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨w', hw', h'⟩ := mem_chainCups' h
        exact ⟨w', List.mem_cons_of_mem _ hw', h'⟩
      · exact ⟨w, List.mem_cons_self, h⟩

/-- The cups of a white face are cups of the host. -/
theorem OState.faceCups_sub (st : OState D) (L : List D) (fsd : D → List (List ℕ × List ℕ))
    (csd : D → Option (List ℕ × List ℕ)) (Lw : List D) :
    ∀ p ∈ st.visFaceCups L fsd csd Lw, p ∈ st.visAllCups L fsd csd := by
  intro p hp
  unfold OState.visFaceCups at hp
  cases hg : Lw.getLast? with
  | none => rw [hg] at hp; exact absurd hp List.not_mem_nil
  | some g =>
      rw [hg] at hp
      obtain ⟨w, -, hw⟩ := mem_chainCups' hp
      unfold OState.visCupsAt at hw
      split_ifs at hw with he
      · exact List.mem_flatMap.mpr ⟨_, he, hw⟩
      · exact absurd hw List.not_mem_nil

end Cups

/-! ### The white faces after the visit -/

section Faces

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : VisitPlan D} (dat : VisitData st pl)

omit [Fintype D] [DecidableEq D] in
/-- A white face listed with its last dart. -/
theorem exists_last {L : List D} (h : L ≠ []) : ∃ L' g, L = L' ++ [g] ∧ L.getLast? = some g ∧ L.getLast h = g := by
  rcases L.eq_nil_or_concat with h' | ⟨L', g, h'⟩
  · exact absurd h' h
  · refine ⟨L', g, by rw [h', List.concat_eq_append], by rw [h', List.concat_eq_append]; simp, ?_⟩
    subst h'
    simp [List.concat_eq_append]

include inv dat in
/-- **A white face read before and after the visit**: the old reading is `Po ++ So` and the old run of units
`So ++ Po`; the new reading is `Pn ++ Sn` and the new run `Sn ++ Pn`; the runs differ by the cups of the face. -/
theorem VisitData.face_runs {L : List D} (hcyc : IsCycleList (facePerm st.S) L) :
    ∃ g Po So Pn Sn, L.getLast? = some g ∧
      st.deco.reading L = Po ++ So ∧ (st.visit₁ pl).deco.reading L = Pn ++ Sn ∧
      So = st.visCore pl.q pl.ps (st.S.right g) ++ st.visY (stackVisit pl.q pl.ps) (st.S.right g) ∧
      Sn = st.visCore pl.q pl.ps (st.S.right g) ++ st.visY pl.csd (st.S.right g) ∧
      runOf ((st.visit₁ pl).deco.unit (st.visX pl.csd) (st.visCore pl.q pl.ps) (st.visY pl.csd)) g L = Sn ++ Pn ∧
      CupsIn (So ++ Po) (Sn ++ Pn) (chainCups (fun w _ => st.visCupsAt pl.L pl.fsd pl.csd w) g L) := by
  obtain ⟨L', g, hL, hg, hgl⟩ := exists_last hcyc.ne_nil
  have hrun := dat.run_cupsIn inv hcyc
  rw [hgl] at hrun
  obtain ⟨eo₁, eo₂⟩ := Deco.reading_units (dc := st.deco) (dat.seg_old inv) L' g
  obtain ⟨en₁, en₂⟩ := Deco.reading_units (dc := (st.visit₁ pl).deco) (X := st.visX pl.csd)
    (C := st.visCore pl.q pl.ps) (Y := st.visY pl.csd) (fun _ => rfl) L' g
  subst hL
  rw [eo₂, en₂] at hrun
  exact ⟨g, _, _, _, _, hg, eo₁, en₁, rfl, rfl, en₂, hrun⟩

include inv dat in
/-- The cups of a white face have new first names, read in no old reading. -/
theorem VisitData.cups_first {o : List Item} (ho : ∀ n ∈ itemLegs o, n ∈ st.legs) :
    ∀ p ∈ st.visAllCups pl.L pl.fsd pl.csd, ∀ y, p.1.head? = some y → y ∉ itemLegs o := by
  intro p hp y hy hyo
  have hn : y ∈ cupNames (st.visAllCups pl.L pl.fsd pl.csd) :=
    List.mem_flatMap.mpr ⟨p, hp, List.mem_append_left _ (List.mem_of_mem_head? hy)⟩
  rw [dat.cupNames_all inv] at hn
  exact dat.fresh y hn (ho y hyo)

include inv dat in
/-- The two names of each cup of the host are read alike. -/
theorem VisitData.cups_len : ∀ p ∈ st.visAllCups pl.L pl.fsd pl.csd, p.2.length = p.1.length := by
  intro p hp
  obtain ⟨Y, h₁, h₂⟩ := dat.cups_letters inv p hp
  have a := congrArg List.length h₁
  have b := congrArg List.length h₂
  simp only [List.length_map] at a b
  rw [b, a]

include inv dat in
/-- **The maps of the white faces after the visit are plane.** -/
theorem VisitData.inner_mem {w : WRec D} (hw : w ∈ st.whites) :
    PM.mem ((itemLegs ((st.visit₁ pl).deco.reading w.ds)).map st.ltr) (st.visInner pl w.ds w.R) := by
  have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have hcyc : IsCycleList (facePerm st.S) w.ds := (inv.records.whiteCycle w.ds (List.mem_map.mpr ⟨w, hw, rfl⟩)).1
  obtain ⟨g, Po, So, Pn, Sn, hg, eo, en, hSo, hSn, hrun, hc⟩ := dat.face_runs inv hcyc
  have old : PM.mem ((itemLegs (st.deco.reading w.ds)).map st.ltr) w.R := inv.region_mem w hw
  have old' := PM.cast old (show (itemLegs (st.deco.reading w.ds)).map st.ltr =
    (itemLegs Po).map st.ltr ++ (itemLegs So).map st.ltr by rw [eo, itemLegs_append, List.map_append])
  have step₁ := PM.cast (PM.rot old') (show (itemLegs So).map st.ltr ++ (itemLegs Po).map st.ltr =
    (itemLegs (So ++ Po)).map st.ltr by rw [itemLegs_append, List.map_append])
  have sub : ∀ p ∈ chainCups (fun w _ => st.visCupsAt pl.L pl.fsd pl.csd w) g w.ds,
      p ∈ st.visAllCups pl.L pl.fsd pl.csd := fun p hp =>
    OState.faceCups_sub st pl.L pl.fsd pl.csd w.ds p (by unfold OState.visFaceCups; rw [hg]; exact hp)
  have legsOld : ∀ n ∈ itemLegs (So ++ Po), n ∈ st.legs := fun n hn => inv.reading_legs hL n (by
    rw [eo, itemLegs_append]; rw [itemLegs_append] at hn
    exact List.mem_append.mpr ((List.mem_append.mp hn).symm))
  have step₂ := mem_insertCupsAt PM _ hc (fun p hp => dat.cups_letters inv p (sub p hp))
    (fun p hp => dat.cups_first inv legsOld p (sub p hp)) step₁
  have step₃ := PM.cast (PM.rot (PM.cast step₂ (show (itemLegs (Sn ++ Pn)).map st.ltr =
      (itemLegs Sn).map st.ltr ++ (itemLegs Pn).map st.ltr by rw [itemLegs_append, List.map_append])))
    (show (itemLegs Pn).map st.ltr ++ (itemLegs Sn).map st.ltr =
      (itemLegs ((st.visit₁ pl).deco.reading w.ds)).map st.ltr by rw [en, itemLegs_append, List.map_append])
  simp only [List.length_map] at step₃
  have hpN : (itemLegs ((st.visit₁ pl).deco.reading w.ds)).length - (itemLegs Sn).length =
      (itemLegs Pn).length := by
    rw [en, itemLegs_append, List.length_append]; omega
  unfold OState.visInner OState.visFaceCups
  simp only [hg]
  rw [hrun, ← hSo, ← hSn, hpN]
  exact step₃

include inv dat in
/-- **The map of a white face after the visit, read on the new legs**, is the old map times the cups of the face. -/
theorem VisitData.inner_value {w : WRec D} (hw : w ∈ st.whites) (ℓ ℓ' : ℕ → ℕ)
    (hℓ : ∀ m, m ∉ visitLegs (visitNames (st.visitList pl.L pl.fsd pl.csd)) → ℓ' m = ℓ m) :
    st.visInner pl w.ds w.R ((itemLegs ((st.visit₁ pl).deco.reading w.ds)).map ℓ') =
      w.R ((itemLegs (st.deco.reading w.ds)).map ℓ) *
        ((st.visFaceCups pl.L pl.fsd pl.csd w.ds).map fun p => joinVal p.1 p.2 ℓ').prod := by
  have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have hcyc : IsCycleList (facePerm st.S) w.ds := (inv.records.whiteCycle w.ds (List.mem_map.mpr ⟨w, hw, rfl⟩)).1
  obtain ⟨g, Po, So, Pn, Sn, hg, eo, en, hSo, hSn, hrun, hc⟩ := dat.face_runs inv hcyc
  have sub : ∀ p ∈ chainCups (fun w _ => st.visCupsAt pl.L pl.fsd pl.csd w) g w.ds,
      p ∈ st.visAllCups pl.L pl.fsd pl.csd := fun p hp =>
    OState.faceCups_sub st pl.L pl.fsd pl.csd w.ds p (by unfold OState.visFaceCups; rw [hg]; exact hp)
  have legsOld : ∀ n ∈ itemLegs (So ++ Po), n ∈ st.legs := fun n hn => inv.reading_legs hL n (by
    rw [eo, itemLegs_append]; rw [itemLegs_append] at hn
    exact List.mem_append.mpr ((List.mem_append.mp hn).symm))
  have hpN : (itemLegs ((st.visit₁ pl).deco.reading w.ds)).length - (itemLegs Sn).length =
      (itemLegs Pn).length := by
    rw [en, itemLegs_append, List.length_append]; omega
  have hval := insertCupsAt_apply _ (R := fun l' => w.R (l'.drop (itemLegs So).length ++ l'.take (itemLegs So).length))
    hc (fun p hp => dat.cups_len inv p (sub p hp)) (fun p hp => dat.cups_first inv legsOld p (sub p hp)) ℓ'
  have oldMap : (itemLegs (st.deco.reading w.ds)).map ℓ' = (itemLegs (st.deco.reading w.ds)).map ℓ :=
    List.map_congr_left fun n hn => hℓ n fun hn' => dat.fresh n hn' (inv.reading_legs hL n hn)
  have hnew : ((itemLegs ((st.visit₁ pl).deco.reading w.ds)).map ℓ').drop (itemLegs Pn).length ++
      ((itemLegs ((st.visit₁ pl).deco.reading w.ds)).map ℓ').take (itemLegs Pn).length =
      (itemLegs (Sn ++ Pn)).map ℓ' := by
    rw [en, itemLegs_append, itemLegs_append, List.map_append, List.map_append,
      List.drop_left' (by rw [List.length_map]), List.take_left' (by rw [List.length_map])]
  have hold : ((itemLegs (So ++ Po)).map ℓ').drop (itemLegs So).length ++
      ((itemLegs (So ++ Po)).map ℓ').take (itemLegs So).length = (itemLegs (st.deco.reading w.ds)).map ℓ' := by
    rw [eo, itemLegs_append, itemLegs_append, List.map_append, List.map_append,
      List.drop_left' (by rw [List.length_map]), List.take_left' (by rw [List.length_map])]
  unfold OState.visInner OState.visFaceCups
  simp only [hg]
  rw [hrun, ← hSo, ← hSn, hpN, hnew, hval, hold, oldMap]

end Faces

/-! ### The outer region after the visit -/

section Outer

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : VisitPlan D} (dat : VisitData st pl)

include inv dat in
/-- **An outer face after the visit, read from a mark**: the old reading from the mark with the cups of the face. -/
theorem VisitData.face_afterMark {L : List D} (hL : L ∈ facePieces st.pieces) {m : ℕ}
    (hm : Sum.inr m ∈ st.deco.reading L) :
    ∃ c, CupsIn (afterMark (st.deco.reading L) m) (afterMark ((st.visit₁ pl).deco.reading L) m) c ∧
      c.Perm (st.visFaceCups pl.L pl.fsd pl.csd L) := by
  have hcyc := (inv.records.outerCycle L hL).1
  have white := (inv.records.outerCycle L hL).2
  obtain ⟨g, Po, So, Pn, Sn, hg, eo, en, -, -, -, hc⟩ := dat.face_runs inv hcyc
  have nd := inv.reading_rights_nodup hcyc white
  rw [eo] at nd hm
  have hm' : Sum.inr m ∈ So ++ Po := List.mem_append.mpr (List.mem_append.mp hm).symm
  have nd' : (itemRights (So ++ Po)).Nodup := by
    rw [itemRights_append] at nd ⊢; exact List.nodup_append_comm.mp nd
  have ndn : (itemRights (Sn ++ Pn)).Nodup := by
    have := hc.getRight
    unfold itemRights; rw [this]; exact nd'
  have hmn : Sum.inr m ∈ Sn ++ Pn := hc.subset _ hm'
  obtain ⟨c, hc', hperm⟩ := hc.afterMark_perm hm'
  refine ⟨c, ?_, ?_⟩
  · rw [eo, en, afterMark_swap hm' nd', afterMark_swap hmn ndn]
    exact hc'
  · unfold OState.visFaceCups; rw [hg]; exact hperm

include inv dat in
/-- **The outer reading after the visit** is the old outer reading with the cups of the outer faces. -/
theorem VisitData.outer_cupsIn : ∃ c, CupsIn st.frame.outerReading (st.visit₁ pl).frame.outerReading c ∧
    c.Perm ((facePieces st.pieces).flatMap (st.visFaceCups pl.L pl.fsd pl.csd)) := by
  have piece : ∀ (P : Piece D) (m : ℕ), P ∈ st.pieces → Sum.inr m ∈ st.deco.pieceReading P →
      ∃ c, CupsIn (afterMark (st.deco.pieceReading P) m) (afterMark ((st.visit₁ pl).deco.pieceReading P) m) c ∧
        c.Perm (facePieces [P] |>.flatMap (st.visFaceCups pl.L pl.fsd pl.csd)) := by
    intro P m hP hm
    cases P with
    | face L =>
        obtain ⟨c, hc, hp⟩ := dat.face_afterMark inv (mem_facePieces hP) hm
        exact ⟨c, hc, by simpa [facePieces] using hp⟩
    | tree m' t => exact ⟨[], CupsIn.refl _, by simp [facePieces]⟩
  rcases inv.pieces_shape with ⟨P, hP, h1, -⟩ | ⟨P₁, P₂, hP, h1, h2⟩
  · obtain ⟨c, hc, hp⟩ := piece P markOne (by rw [hP]; exact List.mem_cons_self) h1
    refine ⟨c, ?_, by rw [hP]; exact hp⟩
    have e₁ : st.frame.outerReading = afterMark (st.deco.pieceReading P) markOne := by
      simp only [Frame.outerReading, OState.frame, hP]
    have e₂ : (st.visit₁ pl).frame.outerReading = afterMark ((st.visit₁ pl).deco.pieceReading P) markOne := by
      show Frame.outerReading ⟨_, _, _, _, st.pieces, _, _, _, _⟩ = _
      simp only [Frame.outerReading, hP]
    rw [e₁, e₂]
    exact hc
  · obtain ⟨c₁, hc₁, hp₁⟩ := piece P₁ markOne (by rw [hP]; exact List.mem_cons_self) h1
    obtain ⟨c₂, hc₂, hp₂⟩ := piece P₂ markTwo (by rw [hP]; simp) h2
    refine ⟨c₁ ++ c₂, ?_, ?_⟩
    · have e₁ : st.frame.outerReading = afterMark (st.deco.pieceReading P₁) markOne ++
          afterMark (st.deco.pieceReading P₂) markTwo := by
        simp only [Frame.outerReading, OState.frame, hP]
      have e₂ : (st.visit₁ pl).frame.outerReading = afterMark ((st.visit₁ pl).deco.pieceReading P₁) markOne ++
          afterMark ((st.visit₁ pl).deco.pieceReading P₂) markTwo := by
        show Frame.outerReading ⟨_, _, _, _, st.pieces, _, _, _, _⟩ = _
        simp only [Frame.outerReading, hP]
      rw [e₁, e₂]
      exact hc₁.append hc₂
    · rw [hP]
      have : facePieces [P₁, P₂] = facePieces [P₁] ++ facePieces [P₂] := by
        cases P₁ <;> cases P₂ <;> rfl
      rw [this, List.flatMap_append]
      exact hp₁.append hp₂


include inv dat in
/-- The names of the cups of the host are distinct. -/
theorem VisitData.cups_nodup : (cupNames (st.visAllCups pl.L pl.fsd pl.csd)).Nodup := by
  rw [dat.cupNames_all inv]; exact dat.nodup

include inv dat in
/-- A cup of the host with no first names has no second names. -/
theorem VisitData.cups_empty : ∀ p ∈ st.visAllCups pl.L pl.fsd pl.csd, p.1 = [] → p.2 = [] := by
  intro p hp h1
  have := dat.cups_len inv p hp
  rw [h1] at this
  exact List.length_eq_zero_iff.mp this

include inv dat in
/-- **The outer map after the visit**: the old outer map with the cups of the outer faces inserted. -/
theorem VisitData.outer_map : ∃ c, CupsIn st.frame.outerReading (st.visit₁ pl).frame.outerReading c ∧
    c.Perm ((facePieces st.pieces).flatMap (st.visFaceCups pl.L pl.fsd pl.csd)) ∧
    (st.visitHost pl).outerMap = insertCupsAt (c.filter fun p => !p.1.isEmpty)
      (itemLegs (st.visit₁ pl).frame.outerReading) st.outerMap := by
  obtain ⟨c, hc, hp⟩ := dat.outer_cupsIn inv
  have sub : ∀ p ∈ c, p ∈ st.visAllCups pl.L pl.fsd pl.csd := fun p hpc => by
    obtain ⟨L, -, hpL⟩ := List.mem_flatMap.mp (hp.subset hpc)
    exact OState.faceCups_sub st pl.L pl.fsd pl.csd L p hpL
  have fresh : ∀ m ∈ cupNames (st.visAllCups pl.L pl.fsd pl.csd), m ∉ itemLegs st.frame.outerReading :=
    fun m hm hm' => by
      rw [dat.cupNames_all inv] at hm
      exact dat.fresh m hm (inv.outer_legs m hm')
  have hord := orderCups_eq (dat.cups_nodup inv) hc sub fresh
  refine ⟨c, hc, hp, ?_⟩
  show insertCupsAt (orderCups (itemLegs (st.visit₁ pl).frame.outerReading) (st.visAllCups pl.L pl.fsd pl.csd))
    (itemLegs (st.visit₁ pl).frame.outerReading) st.outerMap = _
  rw [hord]

include inv dat in
/-- **The outer content after the visit is plane.** -/
theorem VisitData.outer_ok : (st.visitHost pl).OuterPlane Kt PM := by
  obtain ⟨c, hc, hp, hmap⟩ := dat.outer_map inv
  have sub : ∀ p ∈ c, p ∈ st.visAllCups pl.L pl.fsd pl.csd := fun p hpc => by
    obtain ⟨L, -, hpL⟩ := List.mem_flatMap.mp (hp.subset hpc)
    exact OState.faceCups_sub st pl.L pl.fsd pl.csd L p hpL
  have hlegs := inv.outer_legs
  have hc' := hc.filter_ne_nil fun p hpc => dat.cups_empty inv p (sub p hpc)
  have hlet : ∀ p ∈ c.filter (fun p => !p.1.isEmpty), ∃ Y : Word, p.1.map st.ltr = Y ∧
      p.2.map st.ltr = Y.map flipLetter := fun p hpc => dat.cups_letters inv p (sub p (List.mem_of_mem_filter hpc))
  have hfirst : ∀ p ∈ c.filter (fun p => !p.1.isEmpty), ∀ y, p.1.head? = some y →
      y ∉ itemLegs st.frame.outerReading := fun p hpc => dat.cups_first inv hlegs p (sub p (List.mem_of_mem_filter hpc))
  have old := inv.outer_ok
  unfold OState.OuterPlane at old ⊢
  change (match st.pieces with
    | [_] => ∃ (k : ℕ) (g₁ g₂ : List ℕ → ℂ),
        k = (itemLegs ((st.visit₁ pl).frame.outerReading.takeWhile
          fun x => decide (x ≠ Sum.inr markTwo))).length ∧
        PM.mem ((st.visitHost pl).legWord ((itemLegs (st.visit₁ pl).frame.outerReading).take k)) g₁ ∧
        PM.mem ((st.visitHost pl).legWord ((itemLegs (st.visit₁ pl).frame.outerReading).drop k)) g₂ ∧
        ∀ l, (st.visitHost pl).outerMap l = g₁ (l.take k) * g₂ (l.drop k)
    | [_, _] => PM.mem ((st.visitHost pl).legWord (itemLegs (st.visit₁ pl).frame.outerReading))
        (st.visitHost pl).outerMap
    | _ => False)
  rw [hmap]
  rcases inv.pieces_shape with ⟨P, hP, -, -⟩ | ⟨P₁, P₂, hP, -, -⟩
  · rw [hP] at old ⊢
    obtain ⟨k, g₁, g₂, hk, h₁, h₂, hR⟩ := old
    exact split_insertCupsAt PM _ hc' hlet hfirst hk h₁ h₂ hR
  · rw [hP] at old ⊢
    exact mem_insertCupsAt PM _ hc' hlet hfirst old

include inv dat in
/-- **The outer content after the visit, read on the new legs**, is the old content times the cups of the outer
faces. -/
theorem VisitData.outer_value (ℓ ℓ' : ℕ → ℕ)
    (hℓ : ∀ m, m ∉ visitLegs (visitNames (st.visitList pl.L pl.fsd pl.csd)) → ℓ' m = ℓ m) :
    (st.visitHost pl).outerMap ((itemLegs (st.visit₁ pl).frame.outerReading).map ℓ') =
      st.outerMap ((itemLegs st.frame.outerReading).map ℓ) *
        (((facePieces st.pieces).flatMap (st.visFaceCups pl.L pl.fsd pl.csd)).map
          fun p => joinVal p.1 p.2 ℓ').prod := by
  obtain ⟨c, hc, hp, hmap⟩ := dat.outer_map inv
  have sub : ∀ p ∈ c, p ∈ st.visAllCups pl.L pl.fsd pl.csd := fun p hpc => by
    obtain ⟨L, -, hpL⟩ := List.mem_flatMap.mp (hp.subset hpc)
    exact OState.faceCups_sub st pl.L pl.fsd pl.csd L p hpL
  have hlegs := inv.outer_legs
  have hc' := hc.filter_ne_nil fun p hpc => dat.cups_empty inv p (sub p hpc)
  have hval := insertCupsAt_apply _ (R := st.outerMap) hc'
    (fun p hpc => dat.cups_len inv p (sub p (List.mem_of_mem_filter hpc)))
    (fun p hpc => dat.cups_first inv hlegs p (sub p (List.mem_of_mem_filter hpc))) ℓ'
  have oldMap : (itemLegs st.frame.outerReading).map ℓ' = (itemLegs st.frame.outerReading).map ℓ :=
    List.map_congr_left fun n hn => hℓ n fun hn' => dat.fresh n hn' (hlegs n hn)
  rw [hmap, hval, oldMap, prod_joinVal_filter c (fun p hpc => dat.cups_empty inv p (sub p hpc)) ℓ']
  congr 1
  exact (hp.map _).prod_eq

end Outer

end SymPlGH.Decision.Even.Open
