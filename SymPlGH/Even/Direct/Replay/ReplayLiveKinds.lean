module

public import SymPlGH.Even.Direct.Replay.ReplayLiveLayout
public import SymPlGH.Even.Direct.NodeTurnsKinds

/-!
# The letters of the start variables

See Lemma 14.34. Every start variable of a state reads a letter of the sort of its label
(`MarksKinds`), for a sort `κ` of every label. The tensor products, rotations and caps keep it, and so does the
elimination with the starts (`kinds_finalM`). When every letter of the decorated program has the sort of its label,
the start variable of a carried entry reads a letter of the sort of the letter of the entry (`hkind_of_kinds`), the
hypothesis of `positionsCarried_of_compat`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The start variables read letters of the sort of their labels.** -/
def MarksKinds (κ : ℕ × ℕ → R.sorts) (c : CExpr R.signature) (mk : StartMarks) : Prop :=
  ∀ s ∈ mk.1, ∀ a, (CExpr.varKinds c)[s.2]? = some (some a) → R.letterSort a = κ s.1

/-- The tensor of marks with admissible kinds has admissible kinds. -/
theorem marksKinds_tensor (κ : ℕ × ℕ → R.sorts) {f g : CExpr R.signature} {mx my : StartMarks}
    (bx : ∀ s ∈ mx.1, s.2 < nVars f) (hx : MarksKinds κ f mx) (hy : MarksKinds κ g my) :
    MarksKinds κ (.tensor f g) (tensorMarks f mx my) := by
  intro s hs a ha
  simp only [tensorMarks, List.mem_append, List.mem_map] at hs
  simp only [CExpr.varKinds] at ha
  rcases hs with hs | ⟨s', hs', rfl⟩
  · rw [List.getElem?_append_left (bx s hs)] at ha
    exact hx s hs a ha
  · rw [List.getElem?_append_right (by simp only [nVars] at *; omega)] at ha
    have e : s'.2 + nVars f - (CExpr.varKinds f).length = s'.2 := by simp [nVars]
    rw [e] at ha
    exact hy s' hs' a ha

/-- Admissible kinds transfer between expressions with the same variable kinds. -/
theorem marksKinds_same (κ : ℕ × ℕ → R.sorts) {c c' : CExpr R.signature} (h : CExpr.varKinds c' = CExpr.varKinds c)
    {mk : StartMarks} (hx : MarksKinds κ c mk) : MarksKinds κ c' mk := by
  intro s hs a ha
  rw [h] at ha
  exact hx s hs a ha

/-- Rotating keeps the marks of admissible kinds. -/
theorem marksKinds_rot (κ : ℕ × ℕ → R.sorts) {mk : StartMarks} {c : CExpr R.signature} (e0 : ℕ) (addr : ℕ → ℕ)
    (p : ℕ × Bool) (row : List (ℕ × Bool)) (hx : MarksKinds κ c mk) :
    MarksKinds κ (rotNode e0 addr p row c) (rotMarks mk) :=
  marksKinds_same κ (varKinds_rotNode e0 addr p row c) hx

/-- Capping keeps the marks of admissible kinds. -/
theorem marksKinds_cap (κ : ℕ × ℕ → R.sorts) {mk : StartMarks} {c : CExpr R.signature} (e0 : ℕ) (addr : ℕ → ℕ)
    (p : ℕ × Bool) (row : List (ℕ × Bool)) (hx : MarksKinds κ c mk) :
    MarksKinds κ (capNode e0 addr p row c) mk :=
  marksKinds_same κ (varKinds_capNode e0 addr p row c) hx

/-! ## The start variables of the withReads layers -/

/-- The variable kinds of a read layer are one kind per occurrence of the start port. -/
theorem varKinds_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (a : Fin R.letters)
    (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    ∀ row : List (ℕ × Bool), CExpr.varKinds (readLayer (S := R.signature) e0 addr q0 (readPiece a u) row) =
      List.replicate (row.count q0) (some a)
  | [] => rfl
  | q :: row => by
      simp only [readLayer, CExpr.varKinds, varKinds_readLayer e0 addr q0 a u row, List.count_cons]
      by_cases h : q = q0
      · subst h
        simp [readPiece, CExpr.varKinds, List.replicate_succ]
      · have hb : (q == q0) = false := beq_false_of_ne h
        simp [h, hb, CExpr.varKinds]

/-- **Every withReads start variable reads the letter of its start piece** at the port of its reader. -/
theorem readsMarks_kinds (P : DecoProgram) (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ)
    (addr : ℕ → ℕ) (row : List (ℕ × Bool)) (nd : row.Nodup) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      ∀ s ∈ readsMarks P endOf row (nVars c) pieces, ∃ st ∈ pieces,
        s.1 = ((P.word st.2.2.1).headD ((0, false), (0, 0), [])).2.1 ∧
        (CExpr.varKinds (withReads letter endOf e0 addr row pieces c))[s.2]? =
          some (some (letter (st.2.2.1, endOf st.2.2.1)))
  | [], _ => fun s hs => by simp [readsMarks] at hs
  | st :: rest, c => by
      intro s hs
      have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
        simp only [withReads, List.foldl_cons]
      by_cases hm : readPort endOf st ∈ row
      · set c' : CExpr R.signature := .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)
          with hc'
        have hk : CExpr.varKinds c' = CExpr.varKinds c ++ [some (letter (st.2.2.1, endOf st.2.2.1))] := by
          rw [hc']
          simp only [CExpr.varKinds, readPieceOf, varKinds_readLayer, List.count_eq_one_of_mem nd hm,
            List.replicate_one]
        have hn : nVars c' = nVars c + 1 := by simp [nVars, hk]
        simp only [readsMarks, hm, ↓reduceIte, List.mem_cons] at hs
        rw [hW]
        simp only [hm, ↓reduceIte]
        rcases hs with rfl | hs
        · refine ⟨st, List.mem_cons_self, rfl, ?_⟩
          obtain ⟨tail, ht⟩ := varKinds_withReads letter endOf e0 addr row rest c'
          rw [ht, hk, List.append_assoc, List.getElem?_append_right (by simp [nVars]), List.getElem?_append_left
            (by simp [nVars])]
          simp [nVars]
        · rw [← hn] at hs
          obtain ⟨st', h1, h2⟩ := readsMarks_kinds P letter endOf e0 addr row nd rest c' s hs
          exact ⟨st', List.mem_cons_of_mem _ h1, h2⟩
      · simp only [readsMarks, hm, ↓reduceIte] at hs
        rw [hW]
        simp only [hm, ↓reduceIte]
        obtain ⟨st', h1, h2⟩ := readsMarks_kinds P letter endOf e0 addr row nd rest c s hs
        exact ⟨st', List.mem_cons_of_mem _ h1, h2⟩

section Elim

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (segs : ℕ → List (ℕ × Bool)) (ent : ℕ × Bool → List Bool) (e0 : ℕ) (addr : ℕ → ℕ) (κ : ℕ × ℕ → R.sorts)

/-- A state with its starts in its expression, the start variables reading letters of the sort of their labels. -/
def KindsIn (n : List (ℕ × Bool) × (NodeW R × StartMarks)) : Prop :=
  MarksOK X ws letterCup n.2.1.1 n.2.2 ∧ MarksKinds κ n.2.1.1 n.2.2

/-- Iterated rotation keeps the kinds admissible. -/
theorem kindsIn_rotKM : ∀ (k : ℕ) (s : List (ℕ × Bool) × (NodeW R × StartMarks)),
    KindsIn X ws letterCup κ s → KindsIn X ws letterCup κ (rotKM segs e0 addr k s)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, _), h =>
      kindsIn_rotKM k _ ⟨marksOK_rot e0 addr h.1, marksKinds_rot κ e0 addr p row h.2⟩

/-- The tensor of nodes with admissible kinds has admissible kinds. -/
theorem kindsIn_tensor {x y : List (ℕ × Bool) × (NodeW R × StartMarks)} (hx : KindsIn X ws letterCup κ x)
    (hy : KindsIn X ws letterCup κ y) :
    KindsIn X ws letterCup κ (x.1 ++ y.1, (tensorW x.2.1 y.2.1, tensorMarks x.2.1.1 x.2.2 y.2.2)) :=
  ⟨marksOK_tensor hx.1 hy.1, marksKinds_tensor κ hx.1.1 hx.2 hy.2⟩

/-- Capping a node keeps the kinds admissible. -/
theorem kindsIn_cap {p' : ℕ × Bool} {t : List (ℕ × Bool) × (NodeW R × StartMarks)} (ht : KindsIn X ws letterCup κ t) :
    KindsIn X ws letterCup κ (t.1.drop 2, (capNodeW segs e0 addr ent p' (t.1.drop 2) t.2.1, t.2.2)) :=
  ⟨marksOK_cap e0 addr ht.1, marksKinds_cap κ e0 addr p' (t.1.drop 2) ht.2⟩

/-- An elimination step keeps the kinds admissible. -/
theorem kindsIn_elimStepM (nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks)))
    (h : ∀ n ∈ nodes, KindsIn X ws letterCup κ n) :
    ∀ n ∈ elimStepM segs ent e0 addr nodes, KindsIn X ws letterCup κ n := by
  unfold elimStepM
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact h
    · obtain ⟨perm, -, -⟩ := capSplit_spec hc
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact kindsIn_cap X ws letterCup segs ent e0 addr κ
          (kindsIn_rotKM X ws letterCup segs e0 addr κ _ _ (h x (perm.symm.subset List.mem_cons_self)))
      · exact h n (perm.symm.subset (List.mem_cons_of_mem _ hn))
  · obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact kindsIn_cap X ws letterCup segs ent e0 addr κ (kindsIn_rotKM X ws letterCup segs e0 addr κ _ _
        (kindsIn_tensor X ws letterCup κ
          (kindsIn_rotKM X ws letterCup segs e0 addr κ _ _ (h x (perm.symm.subset List.mem_cons_self)))
          (kindsIn_rotKM X ws letterCup segs e0 addr κ _ _
            (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · exact h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))

/-- Elimination keeps the kinds admissible. -/
theorem kindsIn_eliminateM : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks))),
    (∀ n ∈ nodes, KindsIn X ws letterCup κ n) →
    ∀ n ∈ eliminateM segs ent e0 addr k nodes, KindsIn X ws letterCup κ n
  | 0, _, h => h
  | k + 1, nodes, h => kindsIn_eliminateM k _ (kindsIn_elimStepM X ws letterCup segs ent e0 addr κ nodes h)

/-- Closing the nodes keeps the kinds admissible. -/
theorem kindsIn_closeNodesM (he0 : portWordAt ws (e0, false) = []) :
    ∀ nodes : List (List (ℕ × Bool) × (NodeW R × StartMarks)), (∀ n ∈ nodes, KindsIn X ws letterCup κ n) →
      MarksOK X ws letterCup (closeNodesM e0 nodes).1.1 (closeNodesM e0 nodes).2 ∧
        MarksKinds κ (closeNodesM e0 nodes).1.1 (closeNodesM e0 nodes).2
  | [], _ => ⟨⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩,
      fun _ h => absurd h List.not_mem_nil⟩
  | x :: rest, h => by
      have ih := kindsIn_closeNodesM he0 rest fun n hn => h n (List.mem_cons_of_mem _ hn)
      have := kindsIn_tensor X ws letterCup κ (h x List.mem_cons_self) (x := x) (y := ([], closeNodesM e0 rest)) ih
      exact this

end Elim

section Final

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (nodeMarks : MacroState → MacroVertex → StartMarks) (κ : ℕ × ℕ → R.sorts)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- **The start variables of the compiled state read letters of the sort of their labels**, when those of the nodes
do. -/
theorem kinds_finalM (p : MacroState) (he0 : portWordAt (compressWords progOf addrOf p) ((progOf p).length, false) = [])
    (h : ∀ n ∈ stateNodesM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p,
      KindsIn X (compressWords progOf addrOf p) letterCup κ n) :
    MarksKinds κ (finalM X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried nodeMarks p).1.1
      (finalM X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried nodeMarks p).2 :=
  (kindsIn_closeNodesM X (compressWords progOf addrOf p) letterCup (progOf p).length κ he0 _
    (kindsIn_eliminateM X (compressWords progOf addrOf p) letterCup (segsOf p) (entOf p) (progOf p).length
      (addrOf p) κ _ _ h)).2

/-- **The letters of the decorated words have the sort of their labels**, from those of the stored words and one sort
for a letter and its dual. -/
theorem lab_decoWordAt (P : DecoProgram)
    (hsortP : ∀ i, ∀ t ∈ P.word i, R.letterSort (X.letterOf t.1) = κ t.2.1)
    (hsort : ∀ a : Letter, R.letterSort (X.letterOf (dualLetter a)) = R.letterSort (X.letterOf a)) :
    ∀ (i : ℕ) (b : Bool) (k : ℕ) (t' : DecoLetter), (decoWordAt P i b)[k]? = some t' →
      R.letterSort (X.letterOf t'.1) = κ t'.2.1 := by
  intro i b k t' h
  have hm := List.mem_of_getElem? h
  cases b
  · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at hm
    obtain ⟨u, hu, rfl⟩ := hm
    have := hsortP i u hu
    simp only [DecoLetter.dual]
    rw [← this]
    exact hsort u.1
  · simp only [decoWordAt, ↓reduceIte] at hm
    exact hsortP i t' hm

/-- The withReads starts of a node read letters of the sort of their labels, given those of its other starts, when a
letter and its dual have one sort. -/
theorem marksKinds_reads (p : MacroState) (starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length)
    (inWord : ∀ s ∈ labelStarts p, s.2 < ((eraseDecorated (progOf p)).word (addrOf p s.1)).length)
    (hsortP : ∀ i, ∀ t ∈ (compressDeco progOf addrOf p).word i, R.letterSort (X.letterOf t.1) = κ t.2.1)
    (hsort : ∀ a : Letter, R.letterSort (X.letterOf (dualLetter a)) = R.letterSort (X.letterOf a))
    (v : MacroVertex) (nd : v.2.Nodup) (vs : List ((ℕ × ℕ) × ℕ)) (ts : List ((ℕ × ℕ) × ℕ × ℕ))
    (hvs : MarksKinds κ (nodeExprReadsC X NT T progOf addrOf raOf capOf p v) (vs, ts)) :
    MarksKinds κ (nodeExprReadsC X NT T progOf addrOf raOf capOf p v)
      (vs ++ readsMarks (compressDeco progOf addrOf p) (readEnd (compressDeco progOf addrOf p)) v.2
        (nVars (nodeExprC NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p) (capOf p) v))
        (startPieces progOf addrOf p), ts) := by
  intro s hs a ha
  rcases List.mem_append.mp hs with hs | hs
  · exact hvs s hs a ha
  obtain ⟨st, hst, hl, hk⟩ := readsMarks_kinds (compressDeco progOf addrOf p)
    (fun q => X.letterOf ((portWordAt (compressWords progOf addrOf p) q).headD (0, false)))
    (readEnd (compressDeco progOf addrOf p)) (progOf p).length (addrOf p) v.2 nd _ _ s hs
  unfold nodeExprReadsC at ha
  rw [hk] at ha
  obtain rfl := Option.some.inj (Option.some.inj ha)
  obtain ⟨x, hx, -⟩ := startPieces_words progOf addrOf p starts inWord st hst
  have hw := word_eraseDecorated (compressDeco progOf addrOf p) st.2.2.1
  rw [show eraseDecorated (compressDeco progOf addrOf p) = compressWords progOf addrOf p from rfl, hx] at hw
  obtain ⟨u, hu⟩ : ∃ u, (compressDeco progOf addrOf p).word st.2.2.1 = [u] := by
    cases h : (compressDeco progOf addrOf p).word st.2.2.1 with
    | nil => rw [h] at hw; simp at hw
    | cons u rest =>
        rw [h] at hw
        simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hw
        exact ⟨u, by rw [hw.2]⟩
  rw [hu] at hl hw
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hw
  have hsx : R.letterSort (X.letterOf ((portWordAt (compressWords progOf addrOf p)
      (st.2.2.1, readEnd (compressDeco progOf addrOf p) st.2.2.1)).headD (0, false))) =
        R.letterSort (X.letterOf x) := by
    cases readEnd (compressDeco progOf addrOf p) st.2.2.1
    · simp [portWordAt, hx]
    · have e : (portWordAt (compressWords progOf addrOf p) (st.2.2.1, true)).headD (0, false) = dualLetter x := by
        simp [portWordAt, hx, WordNode.dualWord, dualLetter]
      rw [e, hsort]
  rw [hsx, hl]
  simp only [List.headD_cons]
  rw [← hw]
  exact hsortP _ u (by rw [hu]; exact List.mem_singleton_self u)

/-- **The nodes of a state, with their starts in their expressions and reading letters of the sort of their labels.** -/
theorem kindsIn_stateNodesM (p : MacroState)
    (h : ∀ v ∈ p.1.2.2, MarksOK X (compressWords progOf addrOf p) letterCup
      (nodeExprReadsC X NT T progOf addrOf raOf capOf p v) (nodeMarks p v) ∧
      MarksKinds κ (nodeExprReadsC X NT T progOf addrOf raOf capOf p v) (nodeMarks p v)) :
    ∀ n ∈ stateNodesM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p,
      KindsIn X (compressWords progOf addrOf p) letterCup κ n := by
  intro n hn
  obtain ⟨v, hv, b, rfl⟩ := mem_nodesFromM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks
      p 0 _ n
    hn
  exact h v hv

end Final

end SymPlGH.Record.Direct
