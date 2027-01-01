module

public import SymPlGH.Evaluation.Odd.Record.CompileTokens
public import SymPlGH.Evaluation.Odd.Record.CompileWalk
public import SymPlGH.Evaluation.Odd.Record.CompileCaps
public import SymPlGH.Evaluation.Odd.Record.CompileFinal

/-!
# The token word as two folds

See Section 15. The token word of the
expanded diagram is computed by two folds with small steps:

* the tree: a fold over operations (`microStep`) on a state (position of the current carrier,
  word of labels, tokens); the operations of a walk step (`stepOps`) are read from the edges and
  the mark rows alone (a split and an edge map for a step down, followed by the fields of both
  ends of the edge, each applied only on its shore; a counit for a step up; a split for a leg);
  each operation reads the shore and the degree of the carrier off the word, a carrier at the canonical degree
  of its charge (`CanonLaws`: the table keeps it so);
* the edge maps of the off-tree legs: the same fold over `edgeOps` (back to the first position, then the edge map
  of the left shore at every position, `foldl_edgeOps_edgesAll`);
* the caps: a fold over the cap order (`capMicroStep`) on a state (edges of the legs, word of
  labels before the edge maps, tokens, closing compositions).

`micro_walkStep`: one walk step by the operations, on a word holding the carrier of the current
vertex after the legs. `treeMicro_eq`, `capsMicro_eq` (in `ExpansionTable` for the table of an
expansion table and a legal input): on a correct plane tree code they give `TokenTable.tree` and
`TokenTable.caps`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH.Geometry

/-- An operation: tag (`0` split, `1` edge map, `2` field, `3` counit, `4` leg) and two numbers
(for a field: its shore as `0`/`1` and its mark). -/
abbrev MicroOp := ℕ × (ℕ × ℕ)

/-- The state of the tree fold: the position of the current carrier, the word of labels, the
tokens. -/
abbrev MicroState := ℕ × (List (Bool × ℕ) × List ExprToken)

namespace TokenTable

variable (tt : TokenTable)

/-- The shore number of a shore. -/
def shoreNat (s : Bool) : ℕ := if s then 1 else 0

/-- **One operation of the tree fold.** -/
def microStep (S : MicroState) (op : MicroOp) : MicroState :=
  let s := shoreAt S.2.1 S.1
  match op.1 with
  | 0 => (S.1, tt.node S.2 S.1 s)
  | 1 => (S.1, tt.edge S.2 S.1 s)
  | 2 => if op.2.1 = shoreNat s then (S.1, tt.fieldStep S.2 S.1 s op.2.2) else S
  | 3 => (S.1, tt.close S.2 S.1 s)
  | 4 => (S.1 + 1, tt.node S.2 S.1 s)
  | 5 => (S.1 + 1, tt.edge S.2 S.1 false)
  | 6 => (0, S.2)
  | _ => S

/-- The field operations of a list of marks on a shore. -/
def fieldOps (s : Bool) (js : List ℕ) : List MicroOp :=
  js.map fun j => (2, (shoreNat s, j))

/-- The marks of a vertex code from the two mark rows. -/
def rowMarks (lm rm : List (List ℕ)) (v : VertexCode) : List ℕ :=
  if v.1 then rm[v.2]?.getD [] else lm[v.2]?.getD []

/-- **The operations of one walk step**, from the edges and the mark rows. -/
def stepOps (edges : List (ℕ × ℕ)) (lm rm : List (List ℕ)) (w : WalkStep) : List MicroOp :=
  match w.1 with
  | 0 =>
    [(0, (0, 0)), (1, (0, 0))] ++
      fieldOps true (rm[(edges[w.2]?.getD (0, 0)).2]?.getD []) ++
        fieldOps false (lm[(edges[w.2]?.getD (0, 0)).1]?.getD [])
  | 1 => [(3, (0, 0))]
  | 2 => [(4, (0, 0))]
  | _ => []

/-- The operations of the tree. -/
def treeOps (edges : List (ℕ × ℕ)) (lm rm : List (List ℕ)) (code : PlaneTreeCode) :
    List MicroOp :=
  fieldOps code.1.1 (rowMarks lm rm code.1) ++
    (code.2.1.map (stepOps edges lm rm)).flatten ++ [(3, (0, 0))]

/-- **The tree tokens by the fold.** -/
def treeMicro (edges : List (ℕ × ℕ)) (lm rm : List (List ℕ)) (code : PlaneTreeCode) :
    MicroState :=
  (treeOps edges lm rm code).foldl tt.microStep
    (0, ([(code.1.1, tt.unitLabel)], [(0, [tt.unitState code.1.1])]))

/-- The operations of the edge maps of the off-tree legs on a word of `n` legs: back to the first position, then
the edge map of the left shore at each position. -/
def edgeOps (n : ℕ) : List MicroOp := (6, (0, 0)) :: List.replicate n (5, (0, 0))

/-- The operations of the edge maps, one per entry of a list. -/
def edgeOpsOf (l : List ℕ) : List MicroOp := (6, (0, 0)) :: l.map fun _ => (5, (0, 0))

/-- The edge operations of a list depend only on its length. -/
theorem edgeOpsOf_eq (l : List ℕ) : edgeOpsOf l = edgeOps l.length := by
  simp [edgeOpsOf, edgeOps, List.map_const']

/-- Folding the edge operations is folding the edge steps. -/
theorem foldl_edgeOp : ∀ (m p : ℕ) (B : List (Bool × ℕ) × List ExprToken),
    (List.replicate m ((5, (0, 0)) : MicroOp)).foldl tt.microStep (p, B) =
      (p + m, (List.range' p m).foldl (fun B j => tt.edge B j false) B)
  | 0, p, B => by simp
  | m + 1, p, B => by
    rw [List.replicate_succ, List.foldl_cons]
    simp only [microStep]
    rw [foldl_edgeOp m (p + 1), List.range'_succ, List.foldl_cons]
    congr 1
    omega

/-- **The edge maps by the fold.** -/
theorem foldl_edgeOps (S : MicroState) (n : ℕ) :
    ((edgeOps n).foldl tt.microStep S).2 = (List.range n).foldl (fun B j => tt.edge B j false) S.2 := by
  rw [edgeOps, List.foldl_cons]
  simp only [microStep]
  rw [foldl_edgeOp, List.range_eq_range']

/-- Folding the edge operations of all lengths makes all edges. -/
theorem foldl_edgeOps_edgesAll (S : MicroState) :
    ((edgeOps S.2.1.length).foldl tt.microStep S).2 = tt.edgesAll S.2 := by
  rw [foldl_edgeOps]
  rfl

/-! ## The operations on a word split at the current carrier -/

/-- The shore at the middle position is the shore of the middle entry. -/
theorem shoreAt_mid (X Y : List (Bool × ℕ)) (s : Bool) (c : ℕ) :
    shoreAt (X ++ (s, c) :: Y) X.length = s := by simp [shoreAt]

/-- The degree at the middle position is the degree of the middle entry. -/
theorem degreeAt_mid (X Y : List (Bool × ℕ)) (s : Bool) (c : ℕ) :
    degreeAt (X ++ (s, c) :: Y) X.length = c := by simp [degreeAt]

/-- Growing at the middle position emits the leg tokens. -/
theorem grow_mid (X Y : List (Bool × ℕ)) (ℓ : Bool × ℕ) (toks : List ExprToken) (k : ℕ)
    (v : List (Bool × ℕ)) :
    tt.grow (X ++ ℓ :: Y, toks) X.length ℓ k v =
      (X ++ v ++ Y, toks ++ [(1, X.map tt.leg), (0, [k]), (4, []), (1, Y.map tt.leg), (4, []),
        (3, [])]) := by
  obtain ⟨t1, t2, t3⟩ := ExpansionTable.take_append_cons X Y ℓ
  unfold grow
  rw [ite_of_pos t3, t1, t2]

/-- The shore code is injective. -/
theorem shoreNat_inj {s t : Bool} (h : shoreNat t = shoreNat s) : t = s := by
  cases s <;> cases t <;> simp_all [shoreNat]

/-- A node step at the middle position replaces the entry by its two children. -/
theorem node_mid (X Y : List (Bool × ℕ)) (s : Bool) (c : ℕ) (hc : tt.canonNum c = c)
    (toks : List ExprToken) :
    ∃ toks', tt.node (X ++ (s, c) :: Y, toks) X.length s =
      (X ++ (s, tt.legDegree s) :: (s, tt.nextDegree s c) :: Y, toks') := by
  unfold node
  rw [degreeAt_mid, hc, grow_mid]
  exact ⟨_, Prod.ext (by simp) rfl⟩

/-- A field step at the middle position updates the middle entry. -/
theorem fieldStep_mid (X Y : List (Bool × ℕ)) (s : Bool) (c : ℕ) (hc : tt.canonNum c = c)
    (toks : List ExprToken) (j : ℕ) :
    ∃ toks', tt.fieldStep (X ++ (s, c) :: Y, toks) X.length s j =
      (X ++ (s, tt.fieldRest s j c) :: Y, toks') := by
  unfold fieldStep
  rw [degreeAt_mid, hc, grow_mid]
  have h := tt.grow_mid (X ++ [(s, tt.fieldRest s j c)]) Y (s, tt.fieldDegree s j)
    (toks ++ [(1, X.map tt.leg), (0, [tt.fieldNode s j c]), (4, []), (1, Y.map tt.leg), (4, []),
      (3, [])]) (tt.fieldEff s j) []
  simp only [List.length_append, List.length_singleton] at h
  rw [show X ++ [(s, tt.fieldRest s j c), (s, tt.fieldDegree s j)] ++ Y =
    X ++ [(s, tt.fieldRest s j c)] ++ (s, tt.fieldDegree s j) :: Y by simp, h]
  exact ⟨_, Prod.ext (by simp) rfl⟩

/-- A micro step on a field of the same shore is a field step at the middle. -/
theorem microStep_field_same (X Y : List (Bool × ℕ)) (s : Bool) (c : ℕ) (toks : List ExprToken)
    (j : ℕ) :
    tt.microStep (X.length, (X ++ (s, c) :: Y, toks)) (2, (shoreNat s, j)) =
      (X.length, tt.fieldStep (X ++ (s, c) :: Y, toks) X.length s j) := by
  simp only [microStep, shoreAt_mid, ite_true]

/-- A micro step on a field of the other shore leaves the state unchanged. -/
theorem microStep_field_other (X Y : List (Bool × ℕ)) (s t : Bool) (c : ℕ) (hts : t ≠ s)
    (toks : List ExprToken) (j : ℕ) :
    tt.microStep (X.length, (X ++ (s, c) :: Y, toks)) (2, (shoreNat t, j)) =
      (X.length, (X ++ (s, c) :: Y, toks)) := by
  simp only [microStep, shoreAt_mid]
  rw [ite_of_neg (fun e => hts (shoreNat_inj e))]

/-- Field steps on the same shore update the middle entry. -/
theorem fields_mid (s : Bool) : ∀ (js : List ℕ) (X Y : List (Bool × ℕ)) (c : ℕ)
    (toks : List ExprToken),
    (∀ j ∈ js, ∀ d, tt.canonNum d = d → tt.canonNum (tt.fieldRest s j d) = tt.fieldRest s j d) →
    tt.canonNum c = c →
    (fieldOps s js).foldl tt.microStep (X.length, (X ++ (s, c) :: Y, toks)) =
      (X.length, tt.fields X.length s (X ++ (s, c) :: Y, toks) js) ∧
      ∃ c' toks', tt.fields X.length s (X ++ (s, c) :: Y, toks) js = (X ++ (s, c') :: Y, toks')
  | [], X, Y, c, toks, _, _ => ⟨rfl, c, toks, rfl⟩
  | j :: js, X, Y, c, toks, hr, hc => by
    obtain ⟨toks', h⟩ := tt.fieldStep_mid X Y s c hc toks j
    have ih := fields_mid s js X Y (tt.fieldRest s j c) toks'
      (fun j' hj' => hr j' (by simp [hj'])) (hr j (by simp) c hc)
    simp only [fieldOps, List.map_cons, List.foldl_cons]
    rw [tt.microStep_field_same, h]
    simp only [fields]
    rw [h]
    exact ih

/-- Field steps on the other shore leave the state unchanged. -/
theorem fields_other (s t : Bool) (hts : t ≠ s) : ∀ (js : List ℕ) (X Y : List (Bool × ℕ)) (c : ℕ)
    (toks : List ExprToken),
    (fieldOps t js).foldl tt.microStep (X.length, (X ++ (s, c) :: Y, toks)) =
      (X.length, (X ++ (s, c) :: Y, toks))
  | [], X, Y, c, toks => rfl
  | j :: js, X, Y, c, toks => by
    simp only [fieldOps, List.map_cons, List.foldl_cons]
    rw [tt.microStep_field_other X Y s t c hts]
    exact fields_other s t hts js X Y c toks

/-! ## The walk -/

/-- The far end of an edge is on the other shore. -/
theorem farEnd_cases {g : GraphCode} {e : ℕ} {v u : VertexCode} (hf : farEnd g e v = some u) :
    ∃ a b, g.edges[e]? = some (a, b) ∧
      ((v = (false, a) ∧ u = (true, b)) ∨ (v = (true, b) ∧ u = (false, a))) := by
  unfold farEnd at hf
  split at hf
  · next a b hab =>
    refine ⟨a, b, hab, ?_⟩
    split_ifs at hf with h1 h2
    · cases hf; exact Or.inl ⟨h1, rfl⟩
    · cases hf; exact Or.inr ⟨h2, rfl⟩
  · cases hf

/-- The step operations at a down edge are the edge operations and the field operations. -/
theorem stepOps_down (edges : List (ℕ × ℕ)) (lm rm : List (List ℕ)) {e a b : ℕ}
    (hab : edges[e]? = some (a, b)) :
    stepOps edges lm rm (0, e) = [(0, (0, 0)), (1, (0, 0))] ++
      fieldOps true (rm[b]?.getD []) ++ fieldOps false (lm[a]?.getD []) := by
  simp [stepOps, hab]

/-- **The canonical carriers** of a table along the marks: the degree `1` is canonical, and a mark of a vertex
leaves a carrier at a canonical degree at one. -/
structure CanonLaws (marks : VertexCode → List ℕ) : Prop where
  one : ∀ s, tt.canonNum (tt.oneDegree s) = tt.oneDegree s
  rest : ∀ v, ∀ j ∈ marks v, ∀ d, tt.canonNum d = d → tt.canonNum (tt.fieldRest v.1 j d) = tt.fieldRest v.1 j d

/-- **One walk step by the operations**, on a word holding the carrier of the current vertex, at a canonical
degree, after the legs. -/
theorem micro_walkStep (g : GraphCode) (lm rm : List (List ℕ)) (marks : VertexCode → List ℕ)
    (hm : ∀ v, marks v = rowMarks lm rm v) (hcl : tt.CanonLaws marks) (st st' : WalkState) (w : WalkStep)
    (h : walkStep g st w = some st') (B : List (Bool × ℕ) × List ExprToken)
    (v : VertexCode) (tail : List VertexCode) (hs : st.stack = v :: tail)
    (X Y : List (Bool × ℕ)) (c : ℕ) (hX : X.length = st.legs.length)
    (hB : B.1 = X ++ (v.1, c) :: Y) (hc : tt.canonNum c = c) :
    (stepOps g.edges lm rm w).foldl tt.microStep (st.legs.length, B) =
        (st'.legs.length, tt.step g marks st B w) := by
  obtain ⟨tag, e⟩ := w
  obtain ⟨bs, toks⟩ := B
  simp only at hB
  subst hB
  rw [← hX]
  rcases tag with _ | _ | _ | tag
  · -- down
    simp only [walkStep, hs] at h
    obtain ⟨u, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨a, b, hab, hvu⟩ := farEnd_cases hf
    rw [stepOps_down g.edges lm rm hab]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hstep : tt.step g marks st (X ++ (v.1, c) :: Y, toks) (0, e) =
        tt.fields X.length u.1 (tt.edge (tt.node (X ++ (v.1, c) :: Y, toks) X.length v.1)
          X.length v.1) (marks u) := by
      simp only [step, hs, hf, hX]
    rw [hstep]
    obtain ⟨t1, h1⟩ := tt.node_mid X Y v.1 c hc toks
    have c1 : tt.microStep (X.length, (X ++ (v.1, c) :: Y, toks)) (0, (0, 0)) =
        (X.length, tt.node (X ++ (v.1, c) :: Y, toks) X.length v.1) := by
      simp only [microStep, shoreAt_mid]
    rw [c1, h1]
    have c2 : tt.microStep (X.length, (X ++ (v.1, tt.legDegree v.1) ::
        (v.1, tt.nextDegree v.1 c) :: Y, t1)) (1, (0, 0)) =
        (X.length, tt.edge (X ++ (v.1, tt.legDegree v.1) :: (v.1, tt.nextDegree v.1 c) :: Y, t1)
          X.length v.1) := by
      simp only [microStep, shoreAt_mid]
    rw [c2]
    unfold edge
    rw [grow_mid]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    set t2 := t1 ++ [(1, X.map tt.leg), (0, [tt.edgeMap v.1]), (4, []),
      (1, ((v.1, tt.nextDegree v.1 c) :: Y).map tt.leg), (4, []), (3, [])]
    set Y' := (v.1, tt.nextDegree v.1 c) :: Y
    have hr : ∀ u : VertexCode, ∀ j ∈ rowMarks lm rm u, ∀ d, tt.canonNum d = d →
        tt.canonNum (tt.fieldRest u.1 j d) = tt.fieldRest u.1 j d :=
      fun u j hj => hcl.rest u j (by rw [hm]; exact hj)
    rw [hm]
    rcases hvu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp only
      simp only [Bool.not_false]
      obtain ⟨m1, c', t3, m2⟩ := tt.fields_mid true (rm[b]?.getD []) X Y'
        (tt.oneDegree true) t2 (by simpa [rowMarks] using hr (true, b)) (hcl.one true)
      rw [m1, m2, tt.fields_other true false (by decide)]
      simp only [rowMarks, ite_true]
      rw [m2, hX]
    · dsimp only
      simp only [Bool.not_true]
      rw [tt.fields_other false true (by decide)]
      obtain ⟨m1, -⟩ := tt.fields_mid false (lm[a]?.getD []) X Y' (tt.oneDegree false) t2
        (by simpa [rowMarks] using hr (false, a)) (hcl.one false)
      rw [m1, hX]
      simp only [rowMarks, Bool.false_eq_true, ↓reduceIte]
  · -- up
    rcases tail with _ | ⟨u, rest⟩
    · simp [walkStep, hs] at h
    simp only [walkStep, hs, Option.some.injEq] at h
    subst h
    have hstep : tt.step g marks st (X ++ (v.1, c) :: Y, toks) (1, e) =
        tt.close (X ++ (v.1, c) :: Y, toks) X.length v.1 := by
      simp only [step, hs, hX]
    rw [hstep]
    simp only [stepOps, List.foldl_cons, List.foldl_nil, microStep, shoreAt_mid]
    exact Prod.ext hX rfl
  · -- leg
    simp only [walkStep, hs] at h
    obtain ⟨u, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    have hstep : tt.step g marks st (X ++ (v.1, c) :: Y, toks) (2, e) =
        tt.node (X ++ (v.1, c) :: Y, toks) X.length v.1 := by
      simp only [step, hs, hX]
    rw [hstep]
    simp only [stepOps, List.foldl_cons, List.foldl_nil, microStep, shoreAt_mid]
    exact Prod.ext (by simp [hX]) rfl
  · simp [walkStep, hs] at h

/-! ## The caps -/

/-- The state of the cap fold: the edges of the legs, the word of labels, the tokens, the
closing compositions. -/
abbrev CapState := List ℕ × (List (Bool × ℕ) × (List ExprToken × List ExprToken))

/-- **One cap of the cap fold.** -/
def capMicroStep (C : CapState) (e : ℕ) : CapState :=
  let i := C.1.idxOf e
  let bs := C.2.1
  (C.1.take i ++ C.1.drop (i + 2), bs.take i ++ bs.drop (i + 2),
    C.2.2.1 ++ [(1, (bs.take i).map tt.capLeg), (0, [tt.edgeCap (shoreAt bs i)]), (4, []),
      (1, (bs.drop (i + 2)).map tt.capLeg), (4, [])],
    (3, []) :: C.2.2.2)

/-- The tokens of the cap fold. -/
def capsMicroTokens (C : CapState) : List ExprToken :=
  C.2.2.1 ++ [(1, [])] ++ C.2.2.2

/-- The index of `e` in the first components is the first index with first component `e`. -/
theorem idxOf_map_fst (word : List (ℕ × VertexCode)) (e : ℕ) :
    (word.map Prod.fst).idxOf e = word.findIdx (fun y => y.1 = e) := by
  induction word with
  | nil => rfl
  | cons y word ih =>
    by_cases h : y.1 = e
    · simp [List.findIdx_cons, h]
    · simp [List.findIdx_cons, h, ih]

/-- **The caps by the fold**: on a word holding each listed edge once at each end whose cap
order empties it, the fold empties the word and its tokens are those of the cap system. -/
theorem capsMicro_eq {q : ℕ} {Pr' : Presentation q q} (x : FieldedInput Pr') :
    ∀ (caps : List ℕ) (word : List (ℕ × VertexCode)) (offs : List ℕ) (A Cl : List ExprToken),
    ExpansionTable.CapWord x word offs → capRun word caps = some [] →
    (caps.foldl tt.capMicroStep
        (word.map Prod.fst, (word.map fun y => tt.legLabelN y.2.1, (A, Cl)))).2.1 = [] ∧
    ∃ toks, capsMicroTokens (caps.foldl tt.capMicroStep
        (word.map Prod.fst, (word.map fun y => tt.legLabelN y.2.1, (A, Cl)))) = A ++ toks ++ Cl ∧
      tt.caps (word.map fun y => tt.legLabelN y.2.1) (ExpansionTable.capPositions word caps) =
        some toks
  | [], word, offs, A, Cl, _, hrun => by
    simp only [capRun, Option.some.injEq] at hrun
    subst hrun
    refine ⟨rfl, [(1, [])], ?_, ?_⟩
    · simp [capsMicroTokens]
    · simp [caps, ExpansionTable.capPositions]
  | e :: rest, word, offs, A, Cl, hw, hrun => by
    simp only [capRun] at hrun
    cases hs : capStep word e with
    | none => rw [hs] at hrun; cases hrun
    | some word' =>
      rw [hs] at hrun
      simp only [Option.bind_some] at hrun
      obtain ⟨i, y₁, y₂, hsplit, h₁, h₂, hword', hi, hi2⟩ := ExpansionTable.capStep_split hs
      obtain ⟨a, b, hab, hpair, hw', -⟩ := ExpansionTable.capWord_split x hw hsplit h₁ h₂
      have hti : (word.take i).length = i := by simp; omega
      have hmid := ExpansionTable.get_mid (word.take i) (word.drop (i + 2)) y₁ y₂
      rw [← hsplit, hti] at hmid
      set bs := word.map fun y => tt.legLabelN y.2.1 with hbs
      have hbsi : bs[i]? = some (tt.legLabelN y₁.2.1) := by
        rw [hbs, List.getElem?_map, hmid.1]
        rfl
      have hbsi1 : bs[i + 1]? = some (tt.legLabelN y₂.2.1) := by
        rw [hbs, List.getElem?_map, hmid.2]
        rfl
      have hside : y₂.2.1 = !y₁.2.1 := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hshore : shoreAt bs i = y₁.2.1 := by
        simp [shoreAt, hbsi, legLabelN]
      have hcond : bs[i]? = some (tt.legLabelN (shoreAt bs i)) ∧
          bs[i + 1]? = some (tt.legLabelN (!shoreAt bs i)) := by
        rw [hshore, hbsi, hbsi1, hside]
        exact ⟨rfl, rfl⟩
      have hpos : ExpansionTable.capPositions word (e :: rest) =
          i :: ExpansionTable.capPositions word' rest := by
        simp only [ExpansionTable.capPositions, hs, hi]
      have hidx : (word.map Prod.fst).idxOf e = i := by rw [idxOf_map_fst, hi]
      have hbs' : bs.take i ++ bs.drop (i + 2) = word'.map fun y => tt.legLabelN y.2.1 := by
        rw [hword', hbs, List.map_append, List.map_take, List.map_drop]
      have hfs' : (word.map Prod.fst).take i ++ (word.map Prod.fst).drop (i + 2) =
          word'.map Prod.fst := by
        rw [hword', List.map_append, List.map_take, List.map_drop]
      set blk : List ExprToken := [(1, (bs.take i).map tt.capLeg), (0, [tt.edgeCap (shoreAt bs i)]),
        (4, []), (1, (bs.drop (i + 2)).map tt.capLeg), (4, [])] with hblk
      have ih := capsMicro_eq x rest word' (offs.erase e) (A ++ blk) ((3, []) :: Cl)
        (by rw [hword']; exact hw') hrun
      rw [List.foldl_cons]
      simp only [capMicroStep, hidx]
      rw [hfs', hbs']
      obtain ⟨ih1, toks, ih2, ih3⟩ := ih
      refine ⟨ih1, blk ++ toks ++ [(3, [])], ?_, ?_⟩
      · rw [ih2]
        simp
      · rw [hpos]
        simp only [caps]
        rw [ite_of_pos hcond, hbs', ih3]
        rfl

end TokenTable

/-! ## The tree fold of an expansion table on a legal input -/

variable {L : ExactFieldPresentation}

namespace ExpansionTable

variable {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q} {Res : ResiduePalette Pr} {N : ℕ} [NeZero N]
  {embed : Pr.field.K →+* L.K}
variable (T : ExpansionTable R Pr Res N embed) {root : L.K} (TL : T.Laws root) [NeZero q]
  (x : FieldedInput Pr)

omit [NeZero q] in
/-- The walk labels pair each step with its carrier charge. -/
theorem pair_walkLabels (st : WalkState) (B : T.Build) (v : VertexCode) (tail : List VertexCode)
    (hst : st.stack = v :: tail) (hB : B.1 = walkLabels Res N x st) :
    (T.pair B).1 = (st.legs.map fun y => encLabel (legLabel N y.2.1)) ++
      (v.1, (Degree.canon (carrierCharge Res N x st v)).val) ::
        (tail.map fun u => encLabel ((u.1, Degree.canon (carrierCharge Res N x st u)) : LegLabel N)) := by
  simp [hB, walkLabels, hst, encLabel, Function.comp_def]

omit [NeZero q] in
/-- **The table of an expansion table keeps the carriers canonical** along the marks of an input. -/
theorem canonLaws_tokenTable : T.tokenTable.CanonLaws (marksNat x) where
  one s := by
    show T.tokenTable.canonNum (Degree.one : Degree N).val = (Degree.one : Degree N).val
    rw [← Degree.canon_one]
    exact T.canonNum_canon 1
  rest v j hj d hd := by
    obtain ⟨j', -, rfl⟩ := List.mem_map.mp hj
    have hlt : d < 2 * degreeBound N + 1 := by
      by_contra hge
      have h0 : T.tokenTable.canonNum d = 0 := by
        simp [TokenTable.canonNum, tokenTable, degreeTable, hge]
      omega
    have e : T.tokenTable.fieldRest v.1 j'.val d = _ := T.fieldRest_get v.1 j' (Degree.ofNum ⟨d, hlt⟩)
    rw [e]
    exact T.canonNum_canon _

include TL in
/-- **The walk by the operations**, along the invariant of the expanded diagram. -/
theorem micro_walk (lm rm : List (List ℕ))
    (hm : ∀ v, marksNat x v = TokenTable.rowMarks lm rm v) (st' : WalkState)
    (close : ∀ v ∈ st'.entered,
      ∃ k : ZMod N, (Res.shoreOrder v.1 : ZMod N) * k = carrierCharge Res N x st' v) :
    ∀ (walk : List WalkStep) (st : WalkState) (B : T.Build),
    walkRun x.graph.val st walk = some st' → st'.entered.Nodup → WalkGood x st →
      T.WalkInv x st B →
      ((walk.map (TokenTable.stepOps x.graph.val.edges lm rm)).flatten).foldl
          T.tokenTable.microStep (st.legs.length, T.pair B) =
        (st'.legs.length, T.tokenTable.walk x.graph.val (marksNat x) st (T.pair B) walk)
  | [], st, B, h, _, _, _ => by
    cases h
    rfl
  | w :: rest, st, B, h, hnd, hgood, hinv => by
    simp only [walkRun] at h
    cases hs : walkStep x.graph.val st w with
    | none => rw [hs] at h; cases h
    | some st₁ =>
      rw [hs] at h
      obtain ⟨v, tail, hst⟩ : ∃ v tail, st.stack = v :: tail := by
        rcases hstk : st.stack with _ | ⟨v, tail⟩
        · exact absurd hstk hgood.stack_ne
        · exact ⟨v, tail, rfl⟩
      have e1 := T.tokenTable.micro_walkStep x.graph.val lm rm (marksNat x) hm (T.canonLaws_tokenTable x)
        st st₁ w hs (T.pair B) v tail hst _ _ _ (by simp) (T.pair_walkLabels x st B v tail hst hinv.1)
        (T.canonNum_canon _)
      obtain ⟨i₁, g₁⟩ := T.walkInv_step_run TL x st' close w rest st st₁ B hs h hnd hgood hinv
      simp only [List.map_cons, List.flatten_cons, List.foldl_append, TokenTable.walk, hs]
      rw [e1, ← T.pair_buildStep]
      exact micro_walk lm rm hm st' close rest st₁ _ h hnd g₁ i₁

include TL in
/-- **The tree tokens by the fold** on a correct plane tree code of a legal input; the word of the
tree state is the word of legs of the walk. -/
theorem treeMicro_eq (hlaw : Res.Law x) (lm rm : List (List ℕ))
    (hm : ∀ v, marksNat x v = TokenTable.rowMarks lm rm v) (code : PlaneTreeCode)
    (hc : PlaneTreeCorrect x.graph.val code) (st : WalkState)
    (hst : walkRun x.graph.val (WalkState.init code.1) code.2.1 = some st) :
    (T.tokenTable.treeMicro x.graph.val.edges lm rm code).2 =
        T.tokenTable.tree x.graph.val (marksNat x) code ∧
      (T.tokenTable.tree x.graph.val (marksNat x) code).1 =
        st.legs.map fun y => T.tokenTable.legLabelN y.2.1 := by
  have hnd : st.entered.Nodup := (hc.entered st hst).nodup_iff.mpr (nodup_vertexCodes x)
  obtain ⟨i0, g0⟩ := T.walkInv_init TL x code.1
  have hval := walkRun_downs_lt x code.2.1 _ st hst (by simp [WalkState.init])
  have close : ∀ v ∈ st.entered,
      ∃ k : ZMod N, (Res.shoreOrder v.1 : ZMod N) * k = carrierCharge Res N x st v :=
    fun v hv => closable_of_law x hlaw st (hc.legs st hst) (hc.downs_nodup st hst) hval v
      ((hc.entered st hst).subset hv)
  obtain ⟨i1, g1⟩ := T.walkInv_buildWalk TL x st close code.2.1 (WalkState.init code.1) _ hst
    hnd g0 i0
  have hstack : st.stack = [code.1] := hc.returns st hst
  have hrootE : code.1 ∈ st.entered := g1.word_mem code.1 (by simp [walkWord, hstack])
  have i2 := T.walkInv_up TL x st _ code.1 [] hstack (close code.1 hrootE) i1
  -- the fold
  have hinit := T.pair_fieldsAt 0 code.1.1 (T.rootState code.1.1) (marksAt x code.1)
  rw [T.pair_rootState] at hinit
  obtain ⟨m1, -⟩ := T.tokenTable.fields_mid code.1.1 (TokenTable.rowMarks lm rm code.1) [] []
    T.tokenTable.unitLabel [(0, [T.tokenTable.unitState code.1.1])]
    (fun j hj => (T.canonLaws_tokenTable x).rest code.1 j (by rw [hm]; exact hj)) (T.canonNum_canon 0)
  simp only [List.nil_append, List.length_nil] at m1
  have hmr : (marksAt x code.1).map Fin.val = TokenTable.rowMarks lm rm code.1 := hm code.1
  rw [hmr] at hinit
  have hw := T.micro_walk TL x lm rm hm st close code.2.1 (WalkState.init code.1) _ hst hnd g0 i0
  have htree : T.tokenTable.tree x.graph.val (marksNat x) code = T.pair (T.treeState x code) :=
    (T.pair_treeState x code).symm
  have hts : T.treeState x code = T.counitAt (T.buildWalk x (WalkState.init code.1)
      (T.fieldsAt 0 code.1.1 (T.rootState code.1.1) (marksAt x code.1)) code.2.1)
      st.legs.length code.1.1 := by
    simp only [treeState, hst, Option.getD_some]
  refine ⟨?_, ?_⟩
  · unfold TokenTable.treeMicro TokenTable.treeOps
    simp only [List.foldl_append]
    rw [m1, ← hinit]
    have h0 : (WalkState.init code.1).legs.length = 0 := rfl
    rw [h0] at hw
    rw [hw, htree, hts, T.pair_counitAt, ← T.pair_buildWalk]
    set B1 := T.buildWalk x (WalkState.init code.1)
      (T.fieldsAt 0 code.1.1 (T.rootState code.1.1) (marksAt x code.1)) code.2.1 with hB1
    have hB := T.pair_walkLabels x st B1 code.1 [] hstack i1.1
    have hX : (st.legs.map fun y => encLabel (legLabel N y.2.1)).length = st.legs.length := by
      simp
    simp only [List.foldl_cons, List.foldl_nil, TokenTable.microStep]
    have hB' : B1.1.map encLabel = _ := hB
    rw [hB', ← hX, List.map_nil, TokenTable.shoreAt_mid]
  · rw [htree, hts]
    show (T.counitAt _ _ _).1.map encLabel = _
    rw [i2.1]
    simp [walkLabels, encLabel, legLabel, TokenTable.legLabelN, tokenTable]

end ExpansionTable

end SymPlGH.Evaluation.Odd.Record
