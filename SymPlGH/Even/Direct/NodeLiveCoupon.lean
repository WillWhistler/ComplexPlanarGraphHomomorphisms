module

public import SymPlGH.Even.Direct.NodeLiveReads
public import SymPlGH.Even.Direct.Replay.ReplayLiveKinds
public import SymPlGH.Even.Direct.NodeDecoState
public import SymPlGH.Even.Direct.LabelSorts

/-!
# The live coupon nodes

See Section 12. A coupon node of empty input creates the
strands of its leaving runs. At every compatible reading of its variables reading its starts, the carried position of a
leaving letter is its reader variable, which reads the start of the label of its decorated letter, and the decorated
letter carries the unit and no decoration: the leaving letters agree with the decorated words of their runs whatever the
entering letters carry (`agreeOn_leave_segs`). When the entering letters agree too, the whole carried word is the
decorated word, so the reader variables of the node, of its output layer and of its reads, hold the slots of their
decorated letters: the coupon node is live (`liveOK_coupon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Lists -/

section Lists

/-- Lists pointwise of the lengths of `f` give a flat map of the total length. -/
theorem length_flatMap_of_forall₂ {α β γ : Type} (f : α → List β) : ∀ {row : List α} {mss : List (List γ)},
    List.Forall₂ (fun q m => m.length = (f q).length) row mss → (row.flatMap f).length = mss.flatten.length
  | _, _, .nil => rfl
  | _, _, .cons h t => by
      simp only [List.flatMap_cons, List.flatten_cons, List.length_append, h, length_flatMap_of_forall₂ f t]

end Lists

/-! ## The agreement of the tags -/

section Tags

variable (P : DecoProgram)

variable (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)
  (rr : ℕ × Bool → ℕ → ℕ)

end Tags

/-! ## The starts of the leaving letters -/

section Marks

variable (P : DecoProgram)

/-- **The starts of the leaving letters of a coupon node**: at every leaving segment, the label of each of its decorated
letters with the reader variable of the letter, the variables counted from `base`. -/
def couponMarks : ℕ → List (ℕ × Bool × Bool × ℕ) → List ((ℕ × ℕ) × ℕ)
  | _, [] => []
  | base, s :: l => (if s.2.2.1 then (decoWordAt P s.1 s.2.1).mapIdx fun i t => (t.2.1, base + i) else []) ++
      couponMarks (base + P.len s.1) l

/-- Every coupon mark lies between the base and the base plus the length of the segment word. -/
theorem couponMarks_vars : ∀ (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)), ∀ mk ∈ couponMarks P base l,
    base ≤ mk.2 ∧ mk.2 < base + (segDecoWord P l).length
  | _, [], mk, h => by simp [couponMarks] at h
  | base, s :: l, mk, h => by
      have hl : (segDecoWord P (s :: l)).length = P.len s.1 + (segDecoWord P l).length := by
        simp [segDecoWord]
      rw [hl]
      simp only [couponMarks, List.mem_append] at h
      rcases h with h | h
      · split_ifs at h with hs
        · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp h
          simp only [length_decoWordAt] at hi
          dsimp only
          omega
        · simp at h
      · have := couponMarks_vars (base + P.len s.1) l mk h
        omega

end Marks

/-! ## The leaving letters of a coupon node -/

section Leave

variable {d : ℕ} (P : DecoProgram) (D : DecoReading R)

/-- The members of the leaving runs of a node with unit members, entering runs replaced by their frames, are the unit.
-/
theorem zip_enterFrames_leave (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (rd : ℕ × Bool → List Bool) :
    ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
      List.Forall₂ (fun q m => m.length = (segsQ q).length) row mss → (∀ ms ∈ mss, ∀ m ∈ ms, m = .one) →
      ∀ sm ∈ (row.flatMap segsQ).zip (enterFrames segsQ rd base row mss).flatten, sm.1.2.2.1 = true → sm.2 = .one
  | _, [], [], .nil, _, sm, hsm, _ => by simp at hsm
  | base, q :: row, ms :: mss, .cons h t, hone, sm, hsm, hd => by
      simp only [enterFrames, List.flatMap_cons, List.flatten_cons] at hsm
      rw [List.zip_append (by simp [h])] at hsm
      rcases List.mem_append.mp hsm with hsm | hsm
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hsm
        simp only [List.length_zip, List.length_mapIdx, List.length_zip] at hi
        simp only [List.getElem_zip, List.getElem_mapIdx] at hd ⊢
        simp only [hd, ↓reduceIte]
        exact hone ms List.mem_cons_self _ (List.getElem_mem _)
      · exact zip_enterFrames_leave segsQ rd _ row mss t (fun ms' h' => hone ms' (List.mem_cons_of_mem _ h')) sm hsm
          hd

end Leave

/-! ## The letters entering at a read run -/

section ReadRuns

variable {d : ℕ} (P : DecoProgram) (D : DecoReading R)

variable (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ)

end ReadRuns

/-! ## The variables of a coupon node -/

/-- The output reader variables of an occurrence of empty input under its reads read the letters of its output. -/
theorem varKinds_coupon (k : Fin R.signature.coupons) (hin : R.signature.input k = [])
    (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool))
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) :
    ∀ j (hj : j < (R.signature.output k).length),
      (CExpr.varKinds (withReads letter endOf e0 addr row pieces (occExpr (S := R.signature) k)))[1 + j]? =
        some (some ((R.signature.output k)[j])) := by
  intro j hj
  obtain ⟨tail, htail⟩ := varKinds_withReads letter endOf e0 addr row pieces (occExpr (S := R.signature) k)
  have hk0 : CExpr.varKinds (occExpr (S := R.signature) k) = none :: (R.signature.output k).map some := by
    simp [occExpr, CExpr.varKinds, hin]
  rw [htail, hk0, List.getElem?_append_left (by simp; omega), show 1 + j = j + 1 from Nat.add_comm 1 j,
    List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

/-! ## The live coupon nodes -/

section Coupon

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ)

/-- The read layers of a node add no turn slots. -/
theorem nTurns_withReads (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ)
    (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      nTurns X ws letterCup (withReads letter endOf e0 addr row pieces c) = nTurns X ws letterCup c
  | [], _ => rfl
  | st :: rest, c => by
      have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
        simp only [withReads, List.foldl_cons]
      rw [hW, nTurns_withReads letter endOf e0 row rest]
      split_ifs
      · have h0 := SymPlGH.Evaluation.Odd.Record.nTurns_readLayer X ws letterCup e0 addr (readPort endOf st)
          (letter (st.2.2.1, endOf st.2.2.1)) (readPorts st.2 (endOf st.2.2.1)) row
        simp only [nTurns] at h0 ⊢
        simp [wordCoords, h0, readPieceOf]
      · rfl

end Coupon

/-! ## The sorts of the starts of a coupon node -/

section Kinds

variable (X : CompressedExpansion R.signature) (P : DecoProgram)

/-- Every coupon mark is a letter of the segment word at its offset. -/
theorem mem_couponMarks : ∀ (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)), ∀ mk ∈ couponMarks P base l,
    ∃ (j : ℕ) (t : DecoLetter), (segDecoWord P l)[j]? = some t ∧ mk = (t.2.1, base + j)
  | _, [], mk, h => by simp [couponMarks] at h
  | base, s :: l, mk, h => by
      have hw : segDecoWord P (s :: l) = decoWordAt P s.1 s.2.1 ++ segDecoWord P l := by simp [segDecoWord]
      simp only [couponMarks, List.mem_append] at h
      rw [hw]
      rcases h with h | h
      · split_ifs at h with hs
        · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp h
          exact ⟨i, (decoWordAt P s.1 s.2.1)[i], by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi],
            rfl⟩
        · simp at h
      · obtain ⟨j, t, ht, rfl⟩ := mem_couponMarks (base + P.len s.1) l mk h
        refine ⟨P.len s.1 + j, t, ?_, by rw [Nat.add_assoc]⟩
        rw [List.getElem?_append_right (by simp), length_decoWordAt, Nat.add_sub_cancel_left]
        exact ht

/-- **The leaving letters of a coupon node read letters of the sort of their labels.** -/
theorem marksKinds_coupon (κ : ℕ × ℕ → R.sorts) (k : Fin R.signature.coupons) (hin : R.signature.input k = [])
    (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool))
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (l : List (ℕ × Bool × Bool × ℕ))
    (hout : R.signature.output k = (segDecoWord P l).map fun t => X.letterOf t.1)
    (hlab : ∀ (j : ℕ) (t : DecoLetter), (segDecoWord P l)[j]? = some t → R.letterSort (X.letterOf t.1) = κ t.2.1) :
    MarksKinds κ (withReads letter endOf e0 addr row pieces (occExpr k)) (couponMarks P 1 l, []) := by
  intro s hs a ha
  obtain ⟨j, t, ht, rfl⟩ := mem_couponMarks P 1 l s hs
  dsimp only at ha ⊢
  have hj : j < (R.signature.output k).length := by
    rw [hout, List.length_map]
    exact (List.getElem?_eq_some_iff.mp ht).1
  rw [varKinds_coupon k hin letter endOf e0 addr row pieces j hj] at ha
  have e : (R.signature.output k)[j] = X.letterOf t.1 := by
    have := congrArg (fun L => L[j]?) hout
    simp only [List.getElem?_map, ht, Option.map_some, List.getElem?_eq_getElem hj, Option.some.injEq] at this
    exact this
  obtain rfl := Option.some.inj (Option.some.inj ha)
  rw [e]
  exact hlab j t ht

/-- The letters of the segments of the ports of a row are the letters of the row word, when the stored word of every
ribbon is the concatenation of the decorated words of its segments. -/
theorem segDecoWord_ports (ws : WordProgram) (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ)
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) :
    ∀ row : List (ℕ × Bool), (∀ q ∈ row, segDecoWord P (segsAt (addr q.1)) = P.word (addr q.1)) →
      (segDecoWord P (row.flatMap (portSegsAt segsAt addr))).map (fun t => X.letterOf t.1) =
        (rowWord ws addr row).map X.letterOf
  | [], _ => rfl
  | q :: row, hrib => by
      rw [List.flatMap_cons, segDecoWord_append, List.map_append, rowWord_cons, List.map_append,
        segDecoWord_ports ws segsAt addr hws row (fun q' hq' => hrib q' (List.mem_cons_of_mem _ hq'))]
      congr 1
      obtain ⟨e, b⟩ := q
      have hq : segDecoWord P (segsAt (addr e)) = P.word (addr e) := hrib (e, b) List.mem_cons_self
      cases b
      · have hp : portSegsAt segsAt addr (e, false) = segsAt (addr e) := by simp [portSegsAt]
        have hpw : portWordAt ws (portAt addr (e, false)) = ws.word (addr e) := by simp [portWordAt, portAt]
        rw [hp, hq, hpw, ← hws, List.map_map]
        rfl
      · have hp : portSegsAt segsAt addr (e, true) = dualSegs (segsAt (addr e)) := by simp [portSegsAt]
        have hpw : portWordAt ws (portAt addr (e, true)) = WordNode.dualWord (ws.word (addr e)) := by
          simp [portWordAt, portAt]
        rw [hp, segDecoWord_dualSegs, hq, hpw, ← hws]
        simp [WordNode.dualWord, List.map_reverse, List.map_map, DecoLetter.dual, Function.comp_def]

end Kinds

/-! ## The coupon nodes of a state -/

section Nodes

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))
  (memOf : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm)

/-- **The starts of a coupon node**: the reader variables of its leaving letters, then the read variables of its
strand starts. -/
def couponNodeMarks (p : MacroState) (v : MacroVertex) : StartMarks :=
  (couponMarks (compressDeco progOf addrOf p) 1 (v.2.flatMap (portSegsAt (segsAt p) (addrOf p))) ++
    readsMarks (compressDeco progOf addrOf p) (readEnd (compressDeco progOf addrOf p)) v.2
      (nVars (nodeExpr NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p) v)) (startPieces progOf addrOf p),
    [])

variable (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
  (rail : Letter → Bool) (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (rr : MacroState → ℕ × Bool → ℕ → ℕ) (rdOf : MacroState → ℕ × Bool → List Bool)
  {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (D : DecoReading R)

/-- **The start variables of a coupon node read letters of the sort of their labels** (Lemma 14.34), when every letter
of the decorated program has the sort of its label and a letter and its dual have one sort. -/
theorem kinds_couponNode (p : MacroState) (starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length)
    (inWord : ∀ s ∈ labelStarts p, s.2 < ((eraseDecorated (progOf p)).word (addrOf p s.1)).length)
    (hlabel : LabelSorts X (compressDeco progOf addrOf p))
    (hsort : ∀ a : Letter, R.letterSort (X.letterOf (dualLetter a)) = R.letterSort (X.letterOf a))
    (hribbons : ∀ v ∈ p.1.2.2, ∀ q ∈ v.2, segDecoWord (compressDeco progOf addrOf p) (segsAt p (addrOf p q.1)) =
      (compressDeco progOf addrOf p).word (addrOf p q.1))
    (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false ∧
      ∃ k, NT.occNode l (rowWord (compressWords progOf addrOf p) (addrOf p) v.2) = some k ∧ R.signature.input k = [] ∧
        R.signature.output k = (rowWord (compressWords progOf addrOf p) (addrOf p) v.2).map X.letterOf ∧
        carries k = false)
    (v : MacroVertex) (hv : v ∈ p.1.2.2) (nd : v.2.Nodup) (l : ℕ) (hl : v.1 = .inl l) :
    MarksKinds (labelSort X (compressDeco progOf addrOf p))
      (nodeExprReadsC X NT T progOf addrOf raOf (cutCapsOf NT progOf addrOf raOf cutsAtOf) p v)
      (couponNodeMarks NT T progOf addrOf raOf segsAt p v) := by
  obtain ⟨kind, row⟩ := v
  simp only at hl
  subst hl
  obtain ⟨hl1, k, hk, hin, hout, -⟩ := hcoupon _ hv l rfl
  have hc : nodeExpr NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p) (.inl l, row) = occExpr k := by
    simp [nodeExpr, hl1, hk]
  have hx : nodeExprReadsC X NT T progOf addrOf raOf (cutCapsOf NT progOf addrOf raOf cutsAtOf) p (.inl l, row) =
      withReads (readLetterOf X progOf addrOf p) (readEnd (compressDeco progOf addrOf p)) (progOf p).length
        (addrOf p) row (startPieces progOf addrOf p) (occExpr k) := by
    rw [nodeExprReadsC, show nodeExprC NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p)
      (cutCapsOf NT progOf addrOf raOf cutsAtOf p) (.inl l, row) =
        nodeExpr NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p) (.inl l, row) from rfl, hc]
    rfl
  have hws : ∀ a, ((compressDeco progOf addrOf p).word a).map Prod.fst = (compressWords progOf addrOf p).word a :=
    fun a => word_eraseDecorated _ a
  refine marksKinds_reads X NT T progOf addrOf raOf (cutCapsOf NT progOf addrOf raOf cutsAtOf)
    (labelSort X (compressDeco progOf addrOf p)) p starts inWord
    hlabel hsort (.inl l, row) nd _ [] ?_
  rw [hx]
  refine marksKinds_coupon X (compressDeco progOf addrOf p) _ k hin _ _ _ _ row _ _
    (by rw [hout, segDecoWord_ports X (compressDeco progOf addrOf p) (compressWords progOf addrOf p) (segsAt p)
      (addrOf p) hws row (hribbons _ hv)]) fun j t ht => ?_
  obtain ⟨s, hs, hts⟩ : ∃ s ∈ row.flatMap (portSegsAt (segsAt p) (addrOf p)),
      t ∈ decoWordAt (compressDeco progOf addrOf p) s.1 s.2.1 := by
    have hm := List.mem_of_getElem? ht
    simp only [segDecoWord, List.mem_flatten, List.mem_map] at hm
    obtain ⟨_, ⟨s, hs, rfl⟩, hts⟩ := hm
    exact ⟨s, hs, hts⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hts
  exact lab_decoWordAt X (labelSort X (compressDeco progOf addrOf p)) (compressDeco progOf addrOf p) hlabel hsort
    s.1 s.2.1 i t hi

end Nodes

end SymPlGH.Record.Direct
