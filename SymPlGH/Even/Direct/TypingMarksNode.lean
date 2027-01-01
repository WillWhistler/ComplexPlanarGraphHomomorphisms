module

public import SymPlGH.Even.Direct.TypingMarksOwner
public import SymPlGH.Even.Direct.TypingStarts
public import SymPlGH.Even.Direct.NodeStartedMarks

/-!
# The starts that type a node read off its carried positions

Lemma 14.34 (of several starts of a strand one is chosen
and every further start equals its transported slot).

The starts that type a node of the decorated replay (`decoTypingNodeMarks`) are its own starts, then its reads of the
labels no node starts (`typingMarks_eq_own_reads`). Both are read off the carried positions of the node with their
variables and member reads: its own starts are the positions of its recipe or ports selected by a test on their ends
(`marksOfData`), its reads are the variables of its read layers, one per strand start read at a port of its row, with
the labels of the letter pieces (`readsMarks_eq_zipIdx`, `readsCarried_vars_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CutGraph (MemberRead CEnd)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Positions selected by their member reads -/

/-- **The label of the decorated letter at a position.** -/
def posLabel (P : DecoProgram) (pos : ℕ × ℕ × Bool) : ℕ × ℕ :=
  ((decoWordAt P pos.1 pos.2.2).getD pos.2.1 ((0, false), (0, 0), [])).2.1

/-- **The positions with their variables selected by a test on their member reads**, with labels `lab`. -/
def marksOfData (lab : ℕ × ℕ × Bool → ℕ × ℕ) (own : MemberRead → Bool) (C : List ((ℕ × ℕ × Bool) × ℕ))
    (M : List MemberRead) : List ((ℕ × ℕ) × ℕ) :=
  (C.zip M).filterMap fun cm => if own cm.2 then some (lab cm.1.1, cm.1.2) else none

/-- The marks read off the carried positions are the marks of the data. -/
theorem marksByReads_eq_marksOfData (P : DecoProgram) (own : MemberRead → Bool)
    (E : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) (M : List MemberRead) :
    marksByReads P own E M = marksOfData (posLabel P) own (E.map Prod.snd) M := by
  unfold marksByReads marksOfData
  rw [List.zip_map_left, List.filterMap_map]
  rfl

/-- The selected positions read only the labels of the selected ones. -/
theorem marksOfData_congr {lab lab' : ℕ × ℕ × Bool → ℕ × ℕ} {own : MemberRead → Bool}
    {C : List ((ℕ × ℕ × Bool) × ℕ)} {M : List MemberRead}
    (h : ∀ cm ∈ C.zip M, own cm.2 = true → lab cm.1.1 = lab' cm.1.1) :
    marksOfData lab own C M = marksOfData lab' own C M := by
  unfold marksOfData
  refine List.filterMap_congr rfl fun cm hcm => ?_
  by_cases ho : own cm.2 = true
  · simp [ho, h cm hcm ho]
  · simp [ho]

/-- **The reads of a vertex read off the variables of its read entries**: the strand starts read at its row in
order, each with its label `lab`, kept by `keep`. -/
def readsOfData (lab : StrandStart × (ℕ × ℕ × ℕ) → ℕ × ℕ) (keep : ℕ × ℕ → Bool)
    (S : List (StrandStart × (ℕ × ℕ × ℕ))) (C : List ((ℕ × ℕ × Bool) × ℕ)) : List ((ℕ × ℕ) × ℕ) :=
  (S.zip C).filterMap fun sc => if keep (lab sc.1) then some (lab sc.1, sc.2.2) else none

/-! ## The read layers -/

section Reads

/-- **The reads of a row in order**: the strand starts read at a port of the row, each with the label of its letter
piece, from the variable `n` on. -/
theorem readsMarks_eq_zipIdx (P : DecoProgram) (endOf : ℕ → Bool) (row : List (ℕ × Bool)) (n : ℕ) :
    ∀ (k : ℕ) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))),
      readsMarks P endOf row (n + k) pieces =
        ((pieces.filter fun st => decide (readPort endOf st ∈ row)).zipIdx k).map fun si =>
          (((P.word si.1.2.2.1).headD ((0, false), (0, 0), [])).2.1, n + si.2)
  | _, [] => rfl
  | k, st :: rest => by
      by_cases h : readPort endOf st ∈ row
      · have ih := readsMarks_eq_zipIdx P endOf row n (k + 1) rest
        rw [show n + (k + 1) = n + k + 1 by omega] at ih
        simp only [readsMarks, h, ↓reduceIte, List.filter_cons, decide_true, List.zipIdx_cons, List.map_cons, ih]
      · have ih := readsMarks_eq_zipIdx P endOf row n k rest
        simp only [readsMarks, h, ↓reduceIte, List.filter_cons, decide_false, Bool.false_eq_true, ih]

variable (P : DecoProgram) (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ))

/-- **A read layer carries one position, at the base**, when the row holds its port once. -/
theorem layerCarried_vars_eq (q0 : ℕ × Bool) (n : ℕ) :
    ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)), row.Nodup → mss.length = row.length →
      (layerCarried P segsQ q0 n base row mss).map (fun e => e.2.2) = if q0 ∈ row then [base] else []
  | _, [], _, _, _ => by simp [layerCarried]
  | _, _ :: _, [], _, hl => by simp at hl
  | base, q :: row, ms :: mss, hnd, hl => by
      have hnd' := List.nodup_cons.mp hnd
      have hl' : mss.length = row.length := by simpa using hl
      have ih := layerCarried_vars_eq q0 n (base + if q = q0 then 1 else 0) row mss hnd'.2 hl'
      simp only [layerCarried, List.map_append, ih]
      by_cases h : q = q0
      · subst h
        simp [hnd'.1]
      · have hne : q0 ≠ q := fun e => h e.symm
        simp [h, hne]

variable (ws : WordProgram)

/-- **The read layers of a row carry one position each, at consecutive variables** from the variables of the
expression before them, when the row holds each port once. -/
theorem readsCarried_vars_eq (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (mss : List (List AccTerm)) (hnd : row.Nodup) (hl : mss.length = row.length) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      (readsCarried P segsQ ws letter endOf e0 addr row mss pieces c).map (fun e => e.2.2) =
        (List.range (pieces.filter fun st => decide (readPort endOf st ∈ row)).length).map (nVars c + ·)
  | [], _ => rfl
  | st :: rest, c => by
      by_cases h : readPort endOf st ∈ row
      · have hlay := layerCarried_vars_eq P segsQ (readPort endOf st)
          (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length (nVars c) row mss hnd hl
        have ih := readsCarried_vars_eq letter endOf e0 addr row mss hnd hl rest
          (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row))
        have hnv : nVars (CExpr.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)) =
            nVars c + 1 := by
          have hc := nVars_readLayer_count (R := R) e0 addr (readPort endOf st)
            (letter (st.2.2.1, endOf st.2.2.1)) (readPorts st.2 (endOf st.2.2.1)) row
          rw [List.count_eq_one_of_mem hnd h] at hc
          simp only [nVars, CExpr.varKinds, List.length_append] at hc ⊢
          rw [show readPieceOf letter endOf st = readPiece (letter (st.2.2.1, endOf st.2.2.1))
            (readPorts st.2 (endOf st.2.2.1)) from rfl, hc]
        simp only [readsCarried, h, ↓reduceIte, List.map_append, hlay, ih, hnv, List.filter_cons, decide_true,
          List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [List.singleton_append, Nat.add_zero, List.cons.injEq, true_and]
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply]
        omega
      · have ih := readsCarried_vars_eq letter endOf e0 addr row mss hnd hl rest c
        simp only [readsCarried, h, ↓reduceIte, ih, List.filter_cons, decide_false, Bool.false_eq_true]

end Reads

/-! ## The starts of a coupon node -/

section Coupon

variable (P : DecoProgram)

/-- **The starts of the leaving letters on segments of one letter**, segment by segment. -/
theorem couponMarks_one : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (base : ℕ), (∀ σ ∈ l, P.len σ.1 = 1) →
    couponMarks P base l = (List.range l.length).filterMap fun j =>
      if (l.getD j (0, false, false, 0)).2.2.1 then
        some (posLabel P ((l.getD j (0, false, false, 0)).1, 0, (l.getD j (0, false, false, 0)).2.1), base + j)
      else none
  | [], _, _ => rfl
  | σ :: l, base, h => by
      have h1 : P.len σ.1 = 1 := h σ List.mem_cons_self
      have ih := couponMarks_one l (base + P.len σ.1) fun τ hτ => h τ (List.mem_cons_of_mem _ hτ)
      have hw : (decoWordAt P σ.1 σ.2.1).length = 1 := by rw [length_decoWordAt, h1]
      obtain ⟨t, ht⟩ : ∃ t, decoWordAt P σ.1 σ.2.1 = [t] := List.length_eq_one_iff.mp hw
      rw [couponMarks, ih, h1, List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
      have hhead : posLabel P (σ.1, 0, σ.2.1) = t.2.1 := by simp [posLabel, ht]
      cases hd : σ.2.2.1
      · simp only [Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, hd, List.nil_append]
        refine List.filterMap_congr rfl fun j _ => ?_
        simp only [Function.comp_apply, List.getD_cons_succ, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 j]
      · simp only [↓reduceIte, ht, List.mapIdx_cons, List.mapIdx_nil, Nat.add_zero, List.getD_cons_zero, hd,
          hhead, List.singleton_append, List.cons.injEq, true_and]
        refine List.filterMap_congr rfl fun j _ => ?_
        simp only [Function.comp_apply, List.getD_cons_succ, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 j]

/-- **The starts of the leaving letters split along an append**, on segments of one letter. -/
theorem couponMarks_append_one (A B : List (ℕ × Bool × Bool × ℕ)) (hA : ∀ σ ∈ A, P.len σ.1 = 1) :
    ∀ base : ℕ, couponMarks P base (A ++ B) = couponMarks P base A ++ couponMarks P (base + A.length) B := by
  induction A with
  | nil => intro base; simp [couponMarks]
  | cons σ A ih =>
      intro base
      have h1 : P.len σ.1 = 1 := hA σ List.mem_cons_self
      simp only [List.cons_append, couponMarks, h1, List.append_assoc, List.length_cons]
      rw [ih (fun τ hτ => hA τ (List.mem_cons_of_mem _ hτ)), show base + 1 + A.length = base + (A.length + 1) by omega]

/-- **A reader layer split along an append**, on segments of one letter. -/
theorem carriedAt_append_one (base : ℕ) (A B : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm)
    (hone : ∀ σ ∈ A ++ B, P.len σ.1 = 1) (hms : (A ++ B).length ≤ ms.length) :
    carriedAt P base (A ++ B) ms = carriedAt P base A ms ++ carriedAt P (base + A.length) B (ms.drop A.length) := by
  have hA : ∀ σ ∈ A, P.len σ.1 = 1 := fun σ hσ => hone σ (List.mem_append_left _ hσ)
  have hB : ∀ σ ∈ B, P.len σ.1 = 1 := fun σ hσ => hone σ (List.mem_append_right _ hσ)
  have hl : (A ++ B).length = A.length + B.length := List.length_append
  rw [carriedAt_one P base (A ++ B) ms hone hms, carriedAt_one P base A ms hA (by omega),
    carriedAt_one P (base + A.length) B (ms.drop A.length) hB (by simp; omega), hl, List.range_add, List.map_append,
    List.map_map]
  congr 1
  · refine List.map_congr_left fun j hj => ?_
    have hj' : j < A.length := List.mem_range.mp hj
    rw [List.getD_append _ _ _ _ hj']
  · refine List.map_congr_left fun j hj => ?_
    simp only [Function.comp_apply]
    rw [List.getD_append_right _ _ _ _ (by omega), show A.length + j - A.length = j by omega]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

variable (own : MemberRead → Bool) (vi : ℕ) (S : ℕ × Bool → List (ℕ × Bool × Bool × ℕ))

/-- **The starts of one port of a coupon node are its positions selected by their ends**, on segments of one letter,
when the end of every position is selected exactly when its segment leaves the node. -/
theorem couponMarks_block (base k : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm)
    (hone : ∀ σ ∈ l, P.len σ.1 = 1) (hms : l.length ≤ ms.length)
    (hdir : ∀ i < l.length, own (.at (.term vi k i) .one) = (l.getD i (0, false, false, 0)).2.2.1) :
    couponMarks P base l = marksByReads P own (carriedAt P base l ms)
      ((List.range l.length).map fun i => MemberRead.at (.term vi k i) .one) := by
  rw [couponMarks_one P l base hone, carriedAt_one P base l ms hone hms]
  unfold marksByReads
  rw [zip_map_self, List.filterMap_map]
  refine List.filterMap_congr rfl fun j hj => ?_
  have hj' : j < l.length := List.mem_range.mp hj
  simp only [Function.comp_apply, hdir j hj']
  rfl

/-- **The starts of the ports of a coupon node are its positions selected by their ends**, port by port from the
index `k0` and the variable `base`. -/
theorem couponMarks_ports :
    ∀ (Q : List (ℕ × Bool)) (base k0 : ℕ) (ms : List AccTerm), (∀ q ∈ Q, ∀ σ ∈ S q, P.len σ.1 = 1) →
      (Q.flatMap S).length ≤ ms.length →
      (∀ qk ∈ Q.zipIdx k0, ∀ i < (S qk.1).length,
        own (.at (.term vi qk.2 i) .one) = ((S qk.1).getD i (0, false, false, 0)).2.2.1) →
      couponMarks P base (Q.flatMap S) = marksByReads P own (carriedAt P base (Q.flatMap S) ms)
        ((Q.zipIdx k0).flatMap fun qk => (List.range (S qk.1).length).map fun i => MemberRead.at (.term vi qk.2 i) .one)
  | [], _, _, _, _, _, _ => rfl
  | q :: Q, base, k0, ms, hone, hms, hdir => by
      have hq : ∀ σ ∈ S q, P.len σ.1 = 1 := hone q List.mem_cons_self
      have hQ : ∀ q' ∈ Q, ∀ σ ∈ S q', P.len σ.1 = 1 := fun q' hq' => hone q' (List.mem_cons_of_mem _ hq')
      have hlen : (S q ++ Q.flatMap S).length ≤ ms.length := by simpa using hms
      rw [List.flatMap_cons, List.zipIdx_cons, List.flatMap_cons,
        couponMarks_append_one P (S q) _ hq base,
        carriedAt_append_one P base (S q) _ ms (fun σ hσ => by
          rcases List.mem_append.mp hσ with h | h
          · exact hq σ h
          · obtain ⟨q', hq', h'⟩ := List.mem_flatMap.mp h
            exact hQ q' hq' σ h') hlen]
      have hb := couponMarks_block P own vi base k0 (S q) ms hq (by simp at hlen; omega)
        (hdir (q, k0) List.mem_cons_self)
      have hbl : (carriedAt P base (S q) ms).length =
          ((List.range (S q).length).map fun i => MemberRead.at (.term vi k0 i) .one).length := by
        rw [carriedAt_one P base (S q) ms hq (by simp at hlen; omega)]
        simp
      rw [marksByReads_append P own hbl, ← hb]
      congr 1
      refine couponMarks_ports Q (base + (S q).length) (k0 + 1) (ms.drop (S q).length) hQ
        (by simp at hlen ⊢; omega) fun qk hqk => hdir qk (List.mem_cons_of_mem _ hqk)

end Coupon

/-! ## The starts that type a node -/

section Typing

variable {K : Type} [Field K] [StarRing K] (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)

open Classical in
/-- **The starts that type a node of the decorated replay** (Lemma 14.34, of several starts of a strand one being
chosen): its starts at its own variables, below the variables of the node before its reads, and the reads of the
labels no node starts. -/
def decoTypingNodeMarks (p : MacroState) (v : MacroVertex) : StartMarks :=
  typingMarks (fun lab => !decide (Dd.NodeStarted NT p lab))
    (nodeReadsBaseF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p v)
    (nodeMarksOfF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)

/-- **The typing starts filter the starts of a node**, keeping its own starts and the reads `keep` admits, when the
own starts lie below the variables of the node before its reads. -/
theorem typingMarks_eq_own_reads (keep : ℕ × ℕ → Bool) (p : MacroState) (v : MacroVertex)
    (hown : ∀ m ∈ nodeStartMarksF NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v,
      m.2 < nodeReadsBaseF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p v) :
    (typingMarks keep (nodeReadsBaseF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p v)
        (nodeMarksOfF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)).1 =
      nodeStartMarksF NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v ++
        (readsMarks (Dd.prog p) (readEnd (Dd.prog p)) v.2
          (nodeReadsBaseF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p v)
          (startPieces Dd.progOf Dd.addrOf p)).filter fun m => keep m.1 := by
  have hsplit := nodeMarksOfF_split NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v
  have hturn := nodeMarksOfF_turns NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v
  have hmk : nodeMarksOfF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v =
      (nodeStartMarksF NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v ++
        readsMarks (Dd.prog p) (readEnd (Dd.prog p)) v.2
          (nodeReadsBaseF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p v) (startPieces Dd.progOf Dd.addrOf p),
        []) := Prod.ext hsplit hturn
  rw [hmk, typingMarks_append keep _ _ _ hown (fun m hm => by
    have := readsMarks_eq_zipIdx (Dd.prog p) (readEnd (Dd.prog p)) v.2
      (nodeReadsBaseF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p v) 0 (startPieces Dd.progOf Dd.addrOf p)
    rw [Nat.add_zero] at this
    rw [this] at hm
    obtain ⟨si, -, rfl⟩ := List.mem_map.mp hm
    exact Nat.le_add_right _ _) []]

end Typing

/-! ## The starts that type a vertex from its carried positions -/

/-- **The starts that type a vertex read off its carried positions**: its own entries, the first ones, selected by
`own` and labelled by `lab`; then its read entries, one per strand start of `S`, labelled by `rlab` and kept by
`keep`. -/
def vertexMarksData (lab : ℕ × ℕ × Bool → ℕ × ℕ) (own : MemberRead → Bool)
    (rlab : StrandStart × (ℕ × ℕ × ℕ) → ℕ × ℕ) (keep : ℕ × ℕ → Bool) (C : List ((ℕ × ℕ × Bool) × ℕ))
    (M : List MemberRead) (S : List (StrandStart × (ℕ × ℕ × ℕ))) : List ((ℕ × ℕ) × ℕ) :=
  marksOfData lab own (C.take (C.length - S.length)) (M.take (C.length - S.length)) ++
    readsOfData rlab keep S (C.drop (C.length - S.length))

/-- **The starts read off the carried positions read only the labels of the own entries and of the reads.** -/
theorem vertexMarksData_congr {lab lab' : ℕ × ℕ × Bool → ℕ × ℕ} {own : MemberRead → Bool}
    {rlab rlab' : StrandStart × (ℕ × ℕ × ℕ) → ℕ × ℕ} {keep keep' : ℕ × ℕ → Bool}
    {C : List ((ℕ × ℕ × Bool) × ℕ)} {M : List MemberRead} {S : List (StrandStart × (ℕ × ℕ × ℕ))}
    (hlab : ∀ c ∈ C.take (C.length - S.length), lab c.1 = lab' c.1)
    (hrlab : ∀ s ∈ S, rlab s = rlab' s) (hkeep : ∀ s ∈ S, keep (rlab s) = keep' (rlab s)) :
    vertexMarksData lab own rlab keep C M S = vertexMarksData lab' own rlab' keep' C M S := by
  unfold vertexMarksData
  congr 1
  · exact marksOfData_congr fun cm hcm _ => hlab cm.1 (List.of_mem_zip hcm).1
  · unfold readsOfData
    refine List.filterMap_congr rfl fun sc hsc => ?_
    have hs := (List.of_mem_zip hsc).1
    rw [hkeep sc.1 hs, hrlab sc.1 hs]

/-- **The member lists of a row, one per port.** -/
theorem length_enterFrames_eq (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (rd : ℕ × Bool → List Bool) :
    ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)), mss.length = row.length →
      (enterFrames segsQ rd base row mss).length = row.length
  | _, [], _, _ => rfl
  | _, _ :: _, [], h => by simp at h
  | base, _ :: row, _ :: mss, h => by
      simp only [enterFrames, List.length_cons]
      rw [length_enterFrames_eq segsQ rd _ row mss (by simpa using h)]

/-- **The reads kept by a test, from their variables**: the reads in order from the variable `n + k` are those of the
read entries with these variables. -/
theorem reads_filter_eq {α : Type} (lab : α → ℕ × ℕ) (keep : ℕ × ℕ → Bool) (n : ℕ) :
    ∀ (S : List α) (C : List ((ℕ × ℕ × Bool) × ℕ)) (k : ℕ),
      C.map Prod.snd = (List.range S.length).map (n + k + ·) →
      ((S.zipIdx k).map fun si => (lab si.1, n + si.2)).filter (fun m => keep m.1) =
        (S.zip C).filterMap fun sc => if keep (lab sc.1) then some (lab sc.1, sc.2.2) else none
  | [], C, _, h => by
      have : C = [] := List.eq_nil_of_length_eq_zero (by simpa using congrArg List.length h)
      subst this
      rfl
  | _ :: _, [], _, h => by simp at h
  | s :: S, c :: C, k, h => by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map] at h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      have ih := reads_filter_eq lab keep n S C (k + 1) (by
        rw [h2]
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply]
        omega)
      rw [List.zipIdx_cons, List.map_cons, List.filter_cons, List.zip_cons_cons, List.filterMap_cons, ih]
      simp only [Nat.add_zero] at h1
      rw [show c.2 = n + k by simpa using h1]
      by_cases hk : keep (lab s) = true <;> simp [hk]

section Vertex

variable {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature) (NT : NodeTables R.signature)
  (T : ReplayTable K) (Dd : ReplayDeco)

/-- **The own carried positions of a node**: those of its ports at a coupon node, of its recipe at an owner. -/
def ownCarriedOf (p : MacroState) (v : MacroVertex) : List (AccTerm × (ℕ × ℕ × Bool) × ℕ) :=
  match v.1 with
  | .inl _ => carriedAt (Dd.prog p) 1 (v.2.flatMap (portSegsAt (Dd.segsAt p) (Dd.addrOf p)))
      (nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p v).flatten
  | .inr recipe => passCarried NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v) (Dd.prog p) recipe 0 0 []

/-- **The member reads of the own carried positions of a node.** -/
def ownReadsOf (p : MacroState) (vi : ℕ) : List MemberRead :=
  match (CutGraph.vertexAt p vi).1 with
  | .inl _ => (List.range (CutGraph.vertexAt p vi).2.length).flatMap fun k =>
      (List.range (CutGraph.portLen p (CutGraph.portOf p vi k))).map fun i =>
        MemberRead.at (CutGraph.exposedEnd p vi k i) .one
  | .inr r => CutGraph.passCarriedReads NT Dd p r

/-- The strand starts read at the row of a vertex, in order. -/
def readStartsOf (p : MacroState) (v : MacroVertex) : List (StrandStart × (ℕ × ℕ × ℕ)) :=
  (startPieces Dd.progOf Dd.addrOf p).filter fun st => decide (readPort (readEnd (Dd.prog p)) st ∈ v.2)

/-- The label of the letter piece of a strand start. -/
def pieceLabel (P : DecoProgram) (st : StrandStart × (ℕ × ℕ × ℕ)) : ℕ × ℕ :=
  ((P.word st.2.2.1).headD ((0, false), (0, 0), [])).2.1

/-- **The reads of a row in order** from the variable `n`, labelled by their letter pieces. -/
theorem readsMarks_eq_zipIdx' (P : DecoProgram) (endOf : ℕ → Bool) (row : List (ℕ × Bool)) (n : ℕ)
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) :
    readsMarks P endOf row n pieces =
      ((pieces.filter fun st => decide (readPort endOf st ∈ row)).zipIdx 0).map fun si =>
        (pieceLabel P si.1, n + si.2) := by
  have h := readsMarks_eq_zipIdx P endOf row n 0 pieces
  rw [Nat.add_zero] at h
  exact h

/-- The variables of a node before its reads are those of its expression with compiled caps. -/
theorem nodeReadsBaseF_eq (p : MacroState) (v : MacroVertex) :
    nodeReadsBaseF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p v =
      nVars (nodeExprC NT T p.1.1 (Dd.words p) (Dd.addrOf p) (Dd.raOf p)
        (cutCapsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p) v) := by
  obtain ⟨kind, row⟩ := v
  cases kind <;> rfl

/-- **The carried positions of a node are its own ones, then those of its reads.** -/
theorem decoCarriedOf_split (p : MacroState) (v : MacroVertex) :
    CutGraph.decoCarriedOf X NT T Dd p v = ownCarriedOf NT Dd p v ++
      readsCarried (Dd.prog p) (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (Dd.words p)
        (readLetterOf X Dd.progOf Dd.addrOf p) (readEnd (Dd.prog p)) (Dd.progOf p).length (Dd.addrOf p) v.2
        (nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
          (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
          (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p v)
        (startPieces Dd.progOf Dd.addrOf p)
        (nodeExprC NT T p.1.1 (Dd.words p) (Dd.addrOf p) (Dd.raOf p)
          (cutCapsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p) v) := by
  obtain ⟨kind, row⟩ := v
  cases kind <;> rfl

/-- **The member reads of a node are those of its own positions, then those of its reads.** -/
theorem nodeCarriedReads_split (p : MacroState) (vi : ℕ) :
    CutGraph.nodeCarriedReads NT Dd p vi = ownReadsOf NT Dd p vi ++
      (readStartsOf Dd p (CutGraph.vertexAt p vi)).map fun st =>
        MemberRead.at (CutGraph.exposedEnd p vi ((CutGraph.vertexAt p vi).2.idxOf (readPort (readEnd (Dd.prog p)) st))
          (portWordAt (Dd.words p) (readPorts st.2 (readEnd (Dd.prog p) st.2.2.1)).1).length) .one := rfl

/-- **One read entry per strand start read at the row**, when the row holds each port once with one member list per
port. -/
theorem length_readsCarried_readStarts (p : MacroState) (vi : ℕ) (hnd : (CutGraph.vertexAt p vi).2.Nodup)
    (hmss : (nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p
        (CutGraph.vertexAt p vi)).length = (CutGraph.vertexAt p vi).2.length) :
    (readsCarried (Dd.prog p) (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (Dd.words p)
      (readLetterOf X Dd.progOf Dd.addrOf p) (readEnd (Dd.prog p)) (Dd.progOf p).length (Dd.addrOf p)
      (CutGraph.vertexAt p vi).2
      (nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p
        (CutGraph.vertexAt p vi)) (startPieces Dd.progOf Dd.addrOf p)
      (nodeExprC NT T p.1.1 (Dd.words p) (Dd.addrOf p) (Dd.raOf p)
        (cutCapsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p) (CutGraph.vertexAt p vi))).length =
      (readStartsOf Dd p (CutGraph.vertexAt p vi)).length := by
  have hvars := readsCarried_vars_eq (Dd.prog p) (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (Dd.words p)
    (readLetterOf X Dd.progOf Dd.addrOf p) (readEnd (Dd.prog p)) (Dd.progOf p).length (Dd.addrOf p)
    (CutGraph.vertexAt p vi).2 _ hnd hmss (startPieces Dd.progOf Dd.addrOf p)
    (nodeExprC NT T p.1.1 (Dd.words p) (Dd.addrOf p) (Dd.raOf p)
      (cutCapsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p) (CutGraph.vertexAt p vi))
  have hrdlen := congrArg List.length hvars
  simp only [List.length_map, List.length_range] at hrdlen
  rw [hrdlen]
  rfl

/-- **The own carried positions of a vertex come first**, before one read entry per strand start read at its row. -/
theorem take_decoCarried_own (p : MacroState) (vi : ℕ) (hnd : (CutGraph.vertexAt p vi).2.Nodup)
    (hmss : (nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p
        (CutGraph.vertexAt p vi)).length = (CutGraph.vertexAt p vi).2.length) :
    ((CutGraph.decoCarriedOf X NT T Dd p (CutGraph.vertexAt p vi)).map Prod.snd).take
      (((CutGraph.decoCarriedOf X NT T Dd p (CutGraph.vertexAt p vi)).map Prod.snd).length -
        (readStartsOf Dd p (CutGraph.vertexAt p vi)).length) =
      (ownCarriedOf NT Dd p (CutGraph.vertexAt p vi)).map Prod.snd := by
  rw [decoCarriedOf_split X NT T Dd p, List.map_append, List.length_append, List.length_map, List.length_map,
    length_readsCarried_readStarts X NT T Dd p vi hnd hmss, Nat.add_sub_cancel]
  exact List.take_left' (by rw [List.length_map])

/-- **The member lists of the ports of a node are one per port.** -/
theorem length_nodePortsOf (p : MacroState) (v : MacroVertex) :
    (nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p v).length =
          v.2.length := by
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      exact length_enterFrames_eq _ _ _ row _ (by simp)
  | inr r =>
      exact length_enterFrames_eq _ _ _ row _ (length_splitRuns _ row _)

/-- **The starts that type a vertex are read off its carried positions** (Lemma 14.34): when its own starts
are its own positions selected by their ends, in step with their member reads, and lie below the variables of the node
before its reads, and the row holds each port once with one member list per port, the typing starts of the vertex
are its own positions selected by their ends, then its reads of the labels `keep` admits at the variables of its read
entries. -/
theorem typingMarks_eq_vertexMarksData (keep : ℕ × ℕ → Bool) (own : MemberRead → Bool) (p : MacroState) (vi : ℕ)
    (hown : nodeStartMarksF NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p vi) =
      marksByReads (Dd.prog p) own (ownCarriedOf NT Dd p (CutGraph.vertexAt p vi)) (ownReadsOf NT Dd p vi))
    (hownlen : (ownCarriedOf NT Dd p (CutGraph.vertexAt p vi)).length = (ownReadsOf NT Dd p vi).length)
    (hbound : ∀ m ∈ nodeStartMarksF NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p
      (CutGraph.vertexAt p vi), m.2 < nodeReadsBaseF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p
        (CutGraph.vertexAt p vi))
    (hnd : (CutGraph.vertexAt p vi).2.Nodup)
    (hmss : (nodePortsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p
        (CutGraph.vertexAt p vi)).length = (CutGraph.vertexAt p vi).2.length) :
    (typingMarks keep (nodeReadsBaseF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p (CutGraph.vertexAt p vi))
        (nodeMarksOfF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (CutGraph.vertexAt p vi))).1 =
      vertexMarksData (posLabel (Dd.prog p)) own (pieceLabel (Dd.prog p)) keep
        ((CutGraph.decoCarriedOf X NT T Dd p (CutGraph.vertexAt p vi)).map Prod.snd)
        (CutGraph.nodeCarriedReads NT Dd p vi) (readStartsOf Dd p (CutGraph.vertexAt p vi)) := by
  rw [typingMarks_eq_own_reads NT T Dd keep p _ hbound, hown, marksByReads_eq_marksOfData]
  have hvars := readsCarried_vars_eq (Dd.prog p) (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (Dd.words p)
    (readLetterOf X Dd.progOf Dd.addrOf p) (readEnd (Dd.prog p)) (Dd.progOf p).length (Dd.addrOf p)
    (CutGraph.vertexAt p vi).2 _ hnd hmss (startPieces Dd.progOf Dd.addrOf p)
    (nodeExprC NT T p.1.1 (Dd.words p) (Dd.addrOf p) (Dd.raOf p)
      (cutCapsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p) (CutGraph.vertexAt p vi))
  rw [← nodeReadsBaseF_eq NT T Dd p] at hvars
  unfold vertexMarksData
  rw [decoCarriedOf_split X NT T Dd p, nodeCarriedReads_split NT Dd p vi, List.map_append, List.length_append,
    List.length_map, List.length_map]
  change _ = marksOfData _ _ _ _ ++ readsOfData _ _ (readStartsOf Dd p (CutGraph.vertexAt p vi)) _
  rw [length_readsCarried_readStarts X NT T Dd p vi hnd hmss, Nat.add_sub_cancel,
    List.take_left' (by rw [List.length_map]), List.drop_left' (by rw [List.length_map]),
    List.take_left' hownlen.symm]
  congr 1
  rw [readsMarks_eq_zipIdx' (Dd.prog p) (readEnd (Dd.prog p)) (CutGraph.vertexAt p vi).2
    (nodeReadsBaseF NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt p (CutGraph.vertexAt p vi))]
  exact reads_filter_eq (pieceLabel (Dd.prog p)) keep _ _ _ 0 (by rw [List.map_map, Nat.add_zero]; exact hvars)

end Vertex

end SymPlGH.Record.Direct
