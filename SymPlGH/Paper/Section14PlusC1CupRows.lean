module

public import SymPlGH.Paper.Section14PlusDetachedLetterEs
public import SymPlGH.Paper.Section14PlusDiscRotSidesEntries
public import SymPlGH.Paper.Section14PlusDiscRotateEntries
public import SymPlGH.Paper.Section14PlusDiscTextGeometryTrace
public import SymPlGH.Paper.Section14PlusDiscLetterPlace

/-!
# The cups of the local tensors in the ports of the discs, with their leaves in `D⁺` (Lemma 14.36)

A cup of a string standing as a part in the local tensor `Λ'` of a construction (C1) of the disc with seams of the root
comes from a cup of a node, from a cup placed in an identity, or from a bending; the letter entries of the disc
(`Record.letterEs'`) carry it with its leaf in `D⁺`. We list these cups as **rows** (`Record.cupRows`, in parallel with
`Record.letterEs'`): the path of the cup in the term of the disc, the number of steps of that path inside `Λ'`, the leaf
of the cup in `D⁺`, the first leaf of the cup in the written-out `Λ'`, and the kind of its entry (a cup of a string,
`LetterPart.cup`, or the nested cups of the ports of a bending, `LetterPart.cups`). The rows of the disc, of its
construction (C1) and of its local tensor in its port are kept apart, as for the entries.

* `Disc.insT_eq_insPos`: the moved path of a part is the moved position (`Disc.insPos`), so it is read off the trace of
  the insertion;
* `insCupsEL_cup`: an entry of a cup after the cups of the blocks are placed is the entry at the path moved by the
  traces of the insertions;
* `Record.cupRows_ent`: **every row is a letter entry** at its path, with its leaf and its kind.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-! ## The moved path of a part is the moved position -/

section Moved

variable {W A : Type} (K : Kinds W A)

/-- **A path moved by the cups of the blocks** placed one after the other from the position `n` (`Disc.insertCups`). -/
def insTChain : Disc W A → ℕ → List (List W) → List Step → List Step
  | _, _, [], P => P
  | d, n, X :: Xs, P => insTChain (d.insertCup K n X) (n + X.length) Xs (Disc.insT K d n X P)

/-- The kinds of the entries of cups of strings and of nested cups of ports. -/
def cupPartB : LetterPart → Bool
  | .cup _ _ => true
  | .cups _ => true
  | _ => false

/-- **An entry of a cup after the cup of `X` is placed**: the entry at the moved path. -/
theorem insEL_cup (d : Disc W A) (n : ℕ) (X : List W) (k : List Step × ℕ × LetterPart)
    {es : List (List Step × List W × (List Step × ℕ × LetterPart))} {e : List Step × List W × (List Step × ℕ × LetterPart)}
    (he : e ∈ es) (hc : cupPartB e.2.2.2.2 = true) :
    (Disc.insT K d n X (e.1 ++ e.2.2.1), e.2.1, (([] : List Step), e.2.2.2)) ∈
      insEL K isDiscL splitAtL cutAtL d n X k es := by
  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e, he, ?_⟩)
  obtain ⟨pos, w, q, oT, kp⟩ := e
  cases kp <;> simp only [cupPartB, Bool.false_eq_true] at hc <;>
    simp only [insEnt, isDiscL, Bool.false_eq_true, ite_false] <;>
    rcases Disc.insId K d n X (pos ++ q) with _ | sp <;> simp [splitAtL]

/-- **An entry of a cup after the cups of the blocks are placed**: an entry at the path moved by the traces of the
insertions, with the same leaf and kind. -/
theorem insCupsEL_cup : ∀ (d : Disc W A) (n : ℕ) (Xs : List (List W)) (kf : ℕ → List Step × ℕ × LetterPart)
    (es : List (List Step × List W × (List Step × ℕ × LetterPart))) (e : List Step × List W × (List Step × ℕ × LetterPart)),
    e ∈ es → cupPartB e.2.2.2.2 = true →
    ∃ e' ∈ insCupsEL K isDiscL splitAtL cutAtL d n Xs kf es,
      e'.1 ++ e'.2.2.1 = insTChain K d n Xs (e.1 ++ e.2.2.1) ∧ e'.2.2.2 = e.2.2.2
  | d, n, [], kf, es, e, he, _ => ⟨e, he, rfl, rfl⟩
  | d, n, X :: Xs, kf, es, e, he, hc => by
      have hm := insEL_cup K d n X (kf 0) he hc
      obtain ⟨e', h1, h2, h3⟩ := insCupsEL_cup (d.insertCup K n X) (n + X.length) Xs (fun j => kf (j + 1)) _ _ hm hc
      refine ⟨e', h1, ?_, h3⟩
      rw [h2, List.append_nil]
      rfl

end Moved

/-! ## The rows -/

/-- **A row**: the path of a cup in the term of a disc, the number of steps of the path inside the local tensor `Λ'`
of its construction (C1), the leaf of the cup in `D⁺`, its first leaf in the written-out `Λ'`, and the kind of its
entry. -/
abbrev CupRow : Type := List Step × ℕ × ℕ × ℕ × LetterPart

/-- Rows under a prefix of steps. -/
def cupPrefR (pre : List Step) (cs : List CupRow) : List CupRow := cs.map fun c => (pre ++ c.1, c.2)

/-- Rows whose first leaf in the written-out local tensor moves by `u`. -/
def cupLoffR (u : ℕ) (cs : List CupRow) : List CupRow :=
  cs.map fun c => (c.1, c.2.1, c.2.2.1, u + c.2.2.2.1, c.2.2.2.2)

/-- **The rows of a local tensor in its port, as rows of the disc whose local tensor `Λ'` it is**: under the first arm
of the composite, all of their path inside `Λ'`. -/
def cupLamR (cs : List CupRow) : List CupRow := cs.map fun c => (Step.compL :: c.1, c.1.length, c.2.2)

/-- Rows moved by the cups of the blocks placed one after the other. -/
def cupInsR {W A : Type} (K : Kinds W A) (d : Disc W A) (n : ℕ) (Xs : List (List W)) (cs : List CupRow) :
    List CupRow := cs.map fun c => (insTChain K d n Xs c.1, c.2)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **The letter entries of the nodes read at their own**: the maps of rotated forms, the rotations, the closings and the
detached trees by their generators. -/
abbrev Record.c1Ext : ExtLetterEs :=
  Record.rotExtLetterEs Cat K r leg cands (rotSidesEntries Cat r.program) (Record.rotateLetterEs Cat K r)
    (Record.closeLetterEs Cat K r) (Record.detachedLetterEs Cat K r leg cands)

/-- The number of the leaves of the written-out local tensor in its port of an earlier node. -/
def Record.portLeaves (i a : ℕ) : ℕ :=
  ((Record.envParts' Cat leg cands K r i a).port.map fun t => leafCount (flatten Cat r.program t)).getD 0

open Classical in
/-- **The rows of the node `i` whose expansion stands at the leaf `o` of `D⁺`**: those of its disc, of its construction
(C1) and of its local tensor in its port, in parallel with `Record.letterEs'`. -/
def Record.cupRows (i o : ℕ) : List CupRow × List CupRow × List CupRow :=
  if hi : i < r.exprs.length then
    let sub : (a : ℕ) → List Step → List CupRow × List CupRow × List CupRow := fun a p =>
      if h : a < i then Record.cupRows a (Record.childOff Cat K r i p o) else ([], [], [])
    let disc : List CupRow → List CupRow × List CupRow × List CupRow := fun E => (E, cupPrefR [Step.tens_l] E, [])
    match r.exprs[i] with
    | .cup p => ([], [], [([], 0, o, 0, .cup (Cat.flatW (r.program.word p)).length 0)])
    | .juxt a b =>
        (cupPrefR [Step.tens_l] (sub a [Step.tens_l]).1 ++ cupPrefR [Step.tens_r, Step.tens_l] (sub b [Step.tens_r]).1,
          (sub a [Step.tens_l]).2.1 ++
            cupPrefR (tensRs (((Record.envParts' Cat leg cands K r i a).body.map fun bd => bd.items.length).getD 0))
              (sub b [Step.tens_r]).2.1, [])
    | .mtensor a b =>
        (cupPrefR [Step.tens_l] (sub a [Step.tens_l]).1 ++ cupPrefR [Step.tens_r, Step.tens_l] (sub b [Step.tens_r]).1,
          (sub a [Step.tens_l]).2.1 ++
            cupPrefR (tensRs (((Record.envParts' Cat leg cands K r i a).body.map fun bd => bd.items.length).getD 0))
              (sub b [Step.tens_r]).2.1,
          cupPrefR [Step.tens_l] (sub a [Step.tens_l]).2.2 ++
            cupLoffR (Record.portLeaves Cat K r leg cands i a) (cupPrefR [Step.tens_r] (sub b [Step.tens_r]).2.2))
    | .placeCup p a n =>
        let discE : List CupRow :=
          match (r.exprLegs K a).bind fun la => splitItems r.program n la.2,
              (Record.envParts' Cat leg cands K r i a).disc with
          | some c, some da =>
              cupInsR (plusKinds Cat r.program) da (discLetters Cat r.program c.1).length
                (cupBlocks Cat r.program p (Record.gapPlan Cat K r)) (sub a [Step.compL]).1
          | _, _ => []
        let portE : List CupRow :=
          match (r.exprLegs K a).bind fun la => splitItems r.program n la.2,
              (Record.envParts' Cat leg cands K r i a).port with
          | some c, some (.ident w) =>
              [([Step.tens_r, Step.tens_l], 0, Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o,
                leafCount (flatten Cat r.program (.ident (w.take (discLetters Cat r.program c.1).length))),
                .cup (Cat.flatW (r.program.word p)).length 0)]
          | _, _ => []
        (discE, cupPrefR [Step.tens_l] discE, portE)
    | .bend a _ =>
        match (Record.xAt Cat K r i) with
        | .comp (.tensor cps _) (.tensor _ _) =>
            disc (([Step.compL, Step.tens_l], 1, Record.childOff Cat K r i [Step.compL, Step.tens_l] o, 0,
                .cups ((leavesFrom cps 0).filterMap fun e => match e.2 with
                  | .cup q => some (portWordAt (Cat.plusProgram r.program) q).length
                  | _ => none)) ::
              cupPrefR [Step.compR, Step.tens_r, Step.tens_l] (sub a [Step.compR, Step.tens_r]).1)
        | _ => disc (cupPrefR [Step.compR, Step.tens_r, Step.tens_l] (sub a [Step.compR, Step.tens_r]).1)
    | .apply m a => disc (cupLamR (sub a [Step.compL]).2.2 ++ cupPrefR [Step.compR] (sub m [Step.compR]).2.1)
    | .mcomp a b =>
        disc (match (Record.envParts' Cat leg cands K r i a).disc, (Record.envParts' Cat leg cands K r i b).port,
            (r.exprLegs K b).map Prod.snd with
          | some Δ, some t, some T =>
              if t.atoms = 0 ∧ GapsOK Cat r.program Δ T then (sub a [Step.compL]).1
              else cupLamR (sub a [Step.compL]).2.2 ++ cupPrefR [Step.compR] (sub b [Step.compR]).2.1
          | _, _, _ => cupLamR (sub a [Step.compL]).2.2 ++ cupPrefR [Step.compR] (sub b [Step.compR]).2.1)
    | .scalar _ a => sub a []
    | .rotate a k =>
        match (r.exprLegs K a).bind fun la => splitItems r.program k la.2 with
        | some c => disc (cupPrefR (rotatePath c.1.length) (sub a [Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1)
        | none => ([], [], [])
    | .close a n p =>
        match (r.exprLegs K a).bind fun la => (splitItems r.program n la.2).bind fun c =>
            (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d) with
        | some _ => disc (cupPrefR [Step.compL] (sub a [Step.compL]).1)
        | none => ([], [], [])
    | .rotMap tR tL j k =>
        match r.exprLegs K tR, r.exprLegs K tL, r.exprLegs K j with
        | some lR, some lL, some lJ =>
            match splitItems r.program k lJ.2, splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1,
                splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1, splitItems r.program k lL.2,
                splitItems r.program k lR.2 with
            | some cJ, some cR, some cL, some cLt, some cRt =>
                match rotSidePieces Cat r.program leg K i 0 3
                    (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
                    (itemsWord r.program cR.1) (itemsWord r.program cRt.2),
                  rotSidePieces Cat r.program leg K i 1 2
                    (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
                    (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with
                | some oR, some oL =>
                    match seamsOf Cat r.program leg cands i oR oL (rotPorts Cat r.program cJ.1) 1
                        ((rotPorts Cat r.program cJ.1).length - 1) with
                    | some ss =>
                        disc (cupPrefR (rotInnerPath oR oL ss (rotPorts Cat r.program cJ.1).length)
                          (sub j [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1)
                    | none => ([], [], [])
                | _, _ => ([], [], [])
            | _, _, _, _, _ => ([], [], [])
        | _, _, _ => ([], [], [])
    | _ => ([], [], [])
  else ([], [], [])
termination_by i
decreasing_by assumption

/-! ## Every row is a letter entry -/

/-- **Rows that are entries**: every row is a cup, and an entry of `E` stands at its path with its leaf and kind. -/
def RowsIn (cs : List CupRow) (E : List LetterEntry) : Prop :=
  ∀ c ∈ cs, cupPartB c.2.2.2.2 = true ∧ ∃ e ∈ E, e.1 ++ e.2.2.1 = c.1 ∧ e.2.2.2 = (c.2.2.1, c.2.2.2.2)

/-- **Rows of a local tensor in its port that are entries**, at the position `[]`. -/
def PortRowsIn (cs : List CupRow) (E : List LetterEntry) : Prop :=
  ∀ c ∈ cs, cupPartB c.2.2.2.2 = true ∧ ∃ e ∈ E, e.1 = [] ∧ e.2.2.1 = c.1 ∧ e.2.2.2 = (c.2.2.1, c.2.2.2.2)

theorem rowsIn_nil (E : List LetterEntry) : RowsIn [] E := fun _ h => by cases h

theorem portRowsIn_nil (E : List LetterEntry) : PortRowsIn [] E := fun _ h => by cases h

theorem rowsIn_append {cs ds : List CupRow} {E F : List LetterEntry} (h : RowsIn cs E) (h' : RowsIn ds F) :
    RowsIn (cs ++ ds) (E ++ F) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h1, e, he, h2⟩ := h c hc; exact ⟨h1, e, List.mem_append_left _ he, h2⟩
  · obtain ⟨h1, e, he, h2⟩ := h' c hc; exact ⟨h1, e, List.mem_append_right _ he, h2⟩

theorem portRowsIn_append {cs ds : List CupRow} {E F : List LetterEntry} (h : PortRowsIn cs E)
    (h' : PortRowsIn ds F) : PortRowsIn (cs ++ ds) (E ++ F) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h1, e, he, h2⟩ := h c hc; exact ⟨h1, e, List.mem_append_left _ he, h2⟩
  · obtain ⟨h1, e, he, h2⟩ := h' c hc; exact ⟨h1, e, List.mem_append_right _ he, h2⟩

theorem rowsIn_cons_right {cs : List CupRow} {E : List LetterEntry} (e : LetterEntry) (h : RowsIn cs E) :
    RowsIn cs (e :: E) := fun c hc => by
  obtain ⟨h1, e', he, h2⟩ := h c hc; exact ⟨h1, e', List.mem_cons_of_mem _ he, h2⟩

theorem rowsIn_append_left {cs : List CupRow} {E : List LetterEntry} (F : List LetterEntry) (h : RowsIn cs F) :
    RowsIn cs (E ++ F) := fun c hc => by
  obtain ⟨h1, e', he, h2⟩ := h c hc; exact ⟨h1, e', List.mem_append_right _ he, h2⟩

theorem rowsIn_pref {cs : List CupRow} {E : List LetterEntry} (pre : List Step) (h : RowsIn cs E) :
    RowsIn (cupPrefR pre cs) (prefL pre E) := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h1, e, he, h2, h3⟩ := h c0 hc0
  exact ⟨h1, (pre ++ e.1, e.2), List.mem_map.mpr ⟨e, he, rfl⟩, by simp [← h2], h3⟩

theorem portRowsIn_pref {cs : List CupRow} {E : List LetterEntry} (pre : List Step) (h : PortRowsIn cs E) :
    PortRowsIn (cupPrefR pre cs) (innerL pre E) := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h1, e, he, h2, h3, h4⟩ := h c0 hc0
  exact ⟨h1, (e.1, e.2.1, (pre ++ e.2.2.1, e.2.2.2)), List.mem_map.mpr ⟨e, he, rfl⟩, h2, by simp [h3], h4⟩

theorem portRowsIn_loff {cs : List CupRow} {E : List LetterEntry} (u : ℕ) (h : PortRowsIn cs E) :
    PortRowsIn (cupLoffR u cs) E := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  exact h c0 hc0

theorem rowsIn_lam {cs : List CupRow} {E : List LetterEntry} (h : PortRowsIn cs E) :
    RowsIn (cupLamR cs) (innerL [Step.compL] E) := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h1, e, he, h2, h3, h4⟩ := h c0 hc0
  exact ⟨h1, (e.1, e.2.1, ([Step.compL] ++ e.2.2.1, e.2.2.2)), List.mem_map.mpr ⟨e, he, rfl⟩, by simp [h2, h3], h4⟩

theorem rowsIn_ins {A : Type} (K : Kinds Letter A) (d : Disc Letter A) (n : ℕ) (Xs : List Word)
    (kf : ℕ → List Step × ℕ × LetterPart) {cs : List CupRow} {E : List LetterEntry} (h : RowsIn cs E) :
    RowsIn (cupInsR K d n Xs cs) (insCupsEL K isDiscL splitAtL cutAtL d n Xs kf E) := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h1, e, he, h2, h3⟩ := h c0 hc0
  obtain ⟨e', he', h4, h5⟩ := insCupsEL_cup K d n Xs kf E e he (by rw [h3]; exact h1)
  exact ⟨h1, e', he', by rw [h4, h2], by rw [h5, h3]⟩

/-- **The rows of a node are entries**: those of its disc, of its construction (C1) and of its local tensor in its
port. -/
def Record.CupEntAt (i o : ℕ) : Prop :=
  RowsIn (Record.cupRows Cat K r leg cands i o).1 (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) i o).1 ∧
    RowsIn (Record.cupRows Cat K r leg cands i o).2.1
      (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) i o).2.1 ∧
    PortRowsIn (Record.cupRows Cat K r leg cands i o).2.2
      (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) i o).2.2

end SymPlGH.Paper.Section14Composite
