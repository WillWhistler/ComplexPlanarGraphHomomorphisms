module

public import SymPlGH.Even.Direct.OwnerReads
public import SymPlGH.Even.Direct.Replay.ReplayLiveStarts
public import SymPlGH.Even.Direct.NodeReadsFlow
public import SymPlGH.Even.Direct.OwnerLive
public import SymPlGH.Even.Direct.Typed.TypedNodeStrands

/-!
# The read letters of a node are linked to their read variables

Lemma 14.34 (the read starts its strand at the value it reads).
In a read layer the letter read at its port has the read variable as its origin (`outOrigins_readLayer_read`). So at a
node with its reads, of distinct ports, the letter of every strand start read at a port of the row, at its place in
the word of the row (`offsetOf`), is linked in the strand graph off any pairs to the read variable of the start
(`withReads_readLinks`), which carries the label of the letter piece of the start (`readsMarks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section ReadLinks

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- **The letter of every read strand start is linked to its read variable** (Lemma 14.34): at a node with its reads,
of distinct ports, whose output is the word of its row, the letter of every strand start read at a port of the row, at
its place in the word of the row, is linked to a read variable carrying the label of the letter piece of the start. -/
theorem withReads_readLinks (free : List ℕ) (P : DecoProgram) (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool)
    (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool)) (hnd : row.Nodup) (he0 : portWordAt ws (e0, false) = []) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      (∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st) →
      outLettersC X ws c = (rowWord ws addr row).map X.letterOf →
      ∀ st ∈ pieces, readPort endOf st ∈ row → ∃ v,
        (((P.word st.2.2.1).headD ((0, false), (0, 0), [])).2.1, v) ∈ readsMarks P endOf row (nVars c) pieces ∧
        Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free
          (withReads letter endOf e0 addr row pieces c))
          (.inr (offsetOf ws addr (readPort endOf st) row +
            (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length))
          (.inl (.var v))
  | [], _, _, _, _, hst, _ => absurd hst List.not_mem_nil
  | st' :: rest, c, hpieces, hout, st, hst, hin => by
      by_cases h' : readPort endOf st' ∈ row
      · set M := readLayer e0 addr (readPort endOf st') (readPieceOf letter endOf st') row with hMdef
        have hW : withReads letter endOf e0 addr row (st' :: rest) c = withReads letter endOf e0 addr row rest
            (.comp c M) := by
          simp only [withReads, List.foldl_cons, h', ite_true, hMdef]
        have hW1 : withReads letter endOf e0 addr row [st'] c = .comp c M := by
          simp only [withReads, List.foldl_cons, List.foldl_nil, h', ite_true, hMdef]
        have hout1 := (withReads_linksF X ws letterCup carries tabOrig tabSteps free letter endOf e0 addr row he0
          [st'] c (fun s hs hs' => hpieces s (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hs))) hs') hout).1
        rw [hW1] at hout1
        have hnv : nVars (CExpr.comp c M) = nVars c + 1 := by
          have h1 := nVars_readLayer_count (R := R) e0 addr (readPort endOf st') (letter (st'.2.2.1, endOf st'.2.2.1))
            (readPorts st'.2 (endOf st'.2.2.1)) row
          rw [List.count_eq_one_of_mem hnd h'] at h1
          simp only [nVars, CExpr.varKinds, List.length_append, hMdef, readPieceOf] at h1 ⊢
          omega
        have hrm : readsMarks P endOf row (nVars c) (st' :: rest) =
            (((P.word st'.2.2.1).headD ((0, false), (0, 0), [])).2.1, nVars c) ::
              readsMarks P endOf row (nVars c + 1) rest := by
          simp only [readsMarks, h', ite_true]
        have htr := (withReads_linksF X ws letterCup carries tabOrig tabSteps free letter endOf e0 addr row he0 rest
          (.comp c M) (fun s hs hs' => hpieces s (List.mem_cons_of_mem _ hs) hs') (by rw [hout1, hout])).2.1
        rw [hW, hrm]
        rcases List.mem_cons.mp hst with rfl | hst
        · refine ⟨nVars c, List.mem_cons_self, htr _ _ (.rel _ _ ?_)⟩
          obtain ⟨x, hx, -, hw⟩ := hpieces st List.mem_cons_self hin
          have h1 : (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).2.1).length = 1 := by rw [hx]; rfl
          have hor := outOrigins_readLayer_read X ws letterCup tabOrig e0 addr (readPort endOf st)
            (letter (st.2.2.1, endOf st.2.2.1)) (readPorts st.2 (endOf st.2.2.1)) h1 row
            (0 + nVars c) (0 + nTurns X ws letterCup c) hin
          refine ⟨?_, by simp, ?_⟩
          · rw [hout1, hout, List.length_map]
            have hle := offsetOf_add_le ws addr (readPort endOf st) row hin
            have hlt : (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length <
                (portWordAt ws (portAt addr (readPort endOf st))).length := by
              rw [← hw]
              simp
            omega
          · simp only [outOrigins]
            rw [getD_map_occOut _ rfl]
            simp only [hMdef, readPieceOf] at hor ⊢
            rw [hor]
            simp [PosSrc.through]
        · obtain ⟨v, hv, hp⟩ := withReads_readLinks free P letter endOf e0 addr row hnd he0 rest (.comp c M)
            (fun s hs hs' => hpieces s (List.mem_cons_of_mem _ hs) hs') (by rw [hout1, hout]) st hst hin
          rw [hnv] at hv
          exact ⟨v, List.mem_cons_of_mem _ hv, hp⟩
      · have hW : withReads letter endOf e0 addr row (st' :: rest) c = withReads letter endOf e0 addr row rest c := by
          simp only [withReads, List.foldl_cons, h', ite_false]
        have hrm : readsMarks P endOf row (nVars c) (st' :: rest) = readsMarks P endOf row (nVars c) rest := by
          simp only [readsMarks, h', ite_false]
        rw [hW, hrm]
        rcases List.mem_cons.mp hst with rfl | hst
        · exact absurd hin h'
        · exact withReads_readLinks free P letter endOf e0 addr row hnd he0 rest c
            (fun s hs hs' => hpieces s (List.mem_cons_of_mem _ hs) hs') hout st hst hin

end ReadLinks

/-! ## The places of the letters of a row -/

section Places

variable (P : DecoProgram)

/-- There is one run letter per letter of the segments. -/
theorem length_runLetters : ∀ (i0 : ℕ) (S : List (ℕ × Bool)) (ms : List AccTerm), ms.length = S.length →
    (runLetters P i0 S ms).length = (S.map fun s => P.len s.1).sum
  | _, [], [], _ => rfl
  | i0, s :: S, m :: ms, h => by
      simp only [runLetters, List.length_append, List.length_map, length_decoWordAt, List.map_cons, List.sum_cons,
        length_runLetters (i0 + 1) S ms (by simpa using h)]
  | _, [], _ :: _, h => absurd h (by simp)
  | _, _ :: _, [], h => absurd h (by simp)

/-- **The place of a letter of a list of runs**: the letters of the runs before its run, then its place in its run. -/
theorem runLetters_index : ∀ (i0 : ℕ) (S : List (ℕ × Bool)) (ms : List AccTerm), ms.length = S.length →
    ∀ m (hm : m < (runLetters P i0 S ms).length),
      ∃ j < P.len (S.getD ((runLetters P i0 S ms)[m].1 - i0) (0, false)).1,
        m = ((S.take ((runLetters P i0 S ms)[m].1 - i0)).map fun s => P.len s.1).sum + j
  | _, [], [], _, _, hm => absurd hm (by simp [runLetters])
  | i0, s :: S, m' :: ms, h, m, hm => by
      have hA : ((decoWordAt P s.1 s.2).map fun t => (i0, m', t)).length = P.len s.1 := by simp
      have e : runLetters P i0 (s :: S) (m' :: ms) =
          (decoWordAt P s.1 s.2).map (fun t => (i0, m', t)) ++ runLetters P (i0 + 1) S ms := rfl
      by_cases hmA : m < P.len s.1
      · have hx : (runLetters P i0 (s :: S) (m' :: ms))[m].1 = i0 := by
          simp only [e]
          rw [List.getElem_append_left (by rw [hA]; exact hmA)]
          simp
        rw [hx, Nat.sub_self]
        exact ⟨m, by simpa using hmA, by simp⟩
      · have hm' : m - P.len s.1 < (runLetters P (i0 + 1) S ms).length := by
          have : m < (runLetters P i0 (s :: S) (m' :: ms)).length := hm
          rw [e, List.length_append, hA] at this
          omega
        have hx : (runLetters P i0 (s :: S) (m' :: ms))[m] = (runLetters P (i0 + 1) S ms)[m - P.len s.1] := by
          simp only [e]
          rw [List.getElem_append_right (by rw [hA]; omega)]
          simp only [hA]
        obtain ⟨j, hj, hmj⟩ := runLetters_index (i0 + 1) S ms (by simpa using h) _ hm'
        have hge := (mem_runLetters P (i0 + 1) S ms _ (List.getElem_mem hm')).1
        rw [hx, show (runLetters P (i0 + 1) S ms)[m - P.len s.1].1 - i0 =
          (runLetters P (i0 + 1) S ms)[m - P.len s.1].1 - (i0 + 1) + 1 by omega]
        refine ⟨j, by simpa using hj, ?_⟩
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega
  | _, [], _ :: _, h, _, _ => absurd h (by simp)
  | _, _ :: _, [], h, _, _ => absurd h (by simp)

variable (segs : ℕ → List (ℕ × Bool))

/-- The number of letters of a port, from its runs. -/
def portLenW (q : ℕ × Bool) : ℕ := ((portSegsW segs q).map fun s => P.len s.1).sum

/-- **The place of a letter of a row**: the letters of the ports before its port, of the runs before its run, then its
place in its run. -/
theorem rowLetters_index : ∀ (kp : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
    List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row mss →
    ∀ m (hm : m < (rowLetters P segs kp row mss).length),
      ∃ j < P.len ((portSegsW segs (rowLetters P segs kp row mss)[m].1.2.1).getD
          (rowLetters P segs kp row mss)[m].1.2.2 (0, false)).1,
        m = ((row.take ((rowLetters P segs kp row mss)[m].1.1 - kp)).map (portLenW P segs)).sum +
          (((portSegsW segs (rowLetters P segs kp row mss)[m].1.2.1).take
            (rowLetters P segs kp row mss)[m].1.2.2).map fun s => P.len s.1).sum + j
  | _, [], [], .nil, _, hm => absurd hm (by simp [rowLetters])
  | kp, q :: row, ms :: mss, .cons h t, m, hm => by
      have hS : ms.length = (portSegsW segs q).length := by rw [h, length_portSegsW]
      have hA : ((runLetters P 0 (portSegsW segs q) ms).map fun x => ((kp, q, x.1), x.2.1, x.2.2)).length =
          portLenW P segs q := by
        rw [List.length_map, length_runLetters P 0 _ ms hS]
        rfl
      have e : rowLetters P segs kp (q :: row) (ms :: mss) =
          (runLetters P 0 (portSegsW segs q) ms).map (fun x => ((kp, q, x.1), x.2.1, x.2.2)) ++
            rowLetters P segs (kp + 1) row mss := rfl
      by_cases hmA : m < portLenW P segs q
      · have hm0 : m < (runLetters P 0 (portSegsW segs q) ms).length := by
          rw [length_runLetters P 0 _ ms hS]; exact hmA
        have hx : (rowLetters P segs kp (q :: row) (ms :: mss))[m] =
            ((kp, q, (runLetters P 0 (portSegsW segs q) ms)[m].1), (runLetters P 0 (portSegsW segs q) ms)[m].2.1,
              (runLetters P 0 (portSegsW segs q) ms)[m].2.2) := by
          simp only [e]
          rw [List.getElem_append_left (by rw [hA]; exact hmA)]
          simp
        obtain ⟨j, hj, hmj⟩ := runLetters_index P 0 _ ms hS m hm0
        rw [hx]
        simp only [Nat.sub_self, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, Nat.sub_zero] at hj hmj ⊢
        exact ⟨j, hj, hmj⟩
      · have hm' : m - portLenW P segs q < (rowLetters P segs (kp + 1) row mss).length := by
          have : m < (rowLetters P segs kp (q :: row) (ms :: mss)).length := hm
          rw [e, List.length_append, hA] at this
          omega
        have hx : (rowLetters P segs kp (q :: row) (ms :: mss))[m] =
            (rowLetters P segs (kp + 1) row mss)[m - portLenW P segs q] := by
          simp only [e]
          rw [List.getElem_append_right (by rw [hA]; omega)]
          simp only [hA]
        obtain ⟨j, hj, hmj⟩ := rowLetters_index (kp + 1) row mss t _ hm'
        have hge := (mem_rowLetters P segs (kp + 1) row mss t _ (List.getElem_mem hm')).1
        rw [hx, show (rowLetters P segs (kp + 1) row mss)[m - portLenW P segs q].1.1 - kp =
          (rowLetters P segs (kp + 1) row mss)[m - portLenW P segs q].1.1 - (kp + 1) + 1 by omega]
        refine ⟨j, hj, ?_⟩
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega

variable (ws : WordProgram)

/-- **The letters of the ports before the first place of a port are its place in the word of the row**, when every
port has the letters of its word. -/
theorem offsetOf_eq_portLens (addr : ℕ → ℕ)
    (hW : ∀ q, portLenW P segs q = (portWordAt ws (portAt addr q)).length) :
    ∀ (row : List (ℕ × Bool)) (k : ℕ) (q : ℕ × Bool), row.Nodup → row[k]? = some q →
      ((row.take k).map (portLenW P segs)).sum = offsetOf ws addr q row
  | [], _, _, _, h => by simp at h
  | q' :: row, 0, q, _, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [offsetOf]
  | q' :: row, k + 1, q, hnd, h => by
      simp only [List.getElem?_cons_succ] at h
      have hq : q ∈ row := List.mem_of_getElem? h
      have hne : q' ≠ q := fun e => (List.nodup_cons.mp hnd).1 (e ▸ hq)
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, offsetOf, hne, ↓reduceIte, hW]
      rw [offsetOf_eq_portLens addr hW row k q (List.nodup_cons.mp hnd).2 h]

end Places

/-! ## The letters entering at read runs are linked to starts -/

section ReadRuns

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (P : DecoProgram) (segs : ℕ → List (ℕ × Bool)) (ent rd : ℕ × Bool → List Bool)

/-- **Every letter entering at a read run is linked to a start variable** (Lemma 14.34): at a node with its reads, of
distinct ports with the letters of their words, whose output is the word of its row, when every read run is one letter
read by a strand start at its port, at its place in the word of the port, whose read variable is a start variable. -/
theorem readRuns_conn (free : List ℕ) (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ)
    (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (hnd : row.Nodup) (he0 : portWordAt ws (e0, false) = [])
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature)
    (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (hout : outLettersC X ws c = (rowWord ws addr row).map X.letterOf) (mss : List (List AccTerm))
    (hlen : List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row mss)
    (hW : ∀ q, portLenW P segs q = (portWordAt ws (portAt addr q)).length) (starts : List ℕ)
    (hrd : ∀ q ∈ row, ∀ i < (segs q.1).length, (ent q).getD i false = true → (rd q).getD i false = true →
      ∃ st ∈ pieces, readPort endOf st = q ∧
        (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length =
          (((portSegsW segs q).take i).map fun s => P.len s.1).sum ∧
        P.len ((portSegsW segs q).getD i (0, false)).1 = 1 ∧
        ∀ v, (((P.word st.2.2.1).headD ((0, false), (0, 0), [])).2.1, v) ∈
          readsMarks P endOf row (nVars c) pieces → v ∈ starts) :
    ∀ m (hm : m < (rowTags P segs (entRd ent rd) (fun _ _ => 0) row).length),
      ((rowTags P segs (entRd ent rd) (fun _ _ => 0) row)[m]'hm).1 = true →
      ∃ v ∈ starts, Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free
        (withReads letter endOf e0 addr row pieces c)) (.inr m) (.inl (.var v)) := by
  intro m hm hp
  have hT := rowTags_eq_letters P segs (entRd ent rd) (fun _ _ => 0) 0 row mss hlen
  have hLm : m < (rowLetters P segs 0 row mss).length := by have := hm; rw [hT] at this; simpa using this
  set x := (rowLetters P segs 0 row mss)[m] with hx
  obtain ⟨-, hq, hi, -⟩ := mem_rowLetters P segs 0 row mss hlen _ (List.getElem_mem hLm)
  simp only [Nat.sub_zero] at hq
  have htag : ((rowTags P segs (entRd ent rd) (fun _ _ => 0) row)[m]'hm).1 =
      (entRd ent rd x.1.2.1).getD x.1.2.2 false := by
    simp only [hT, List.getElem_map, hx]
  rw [htag, entRd_getD, Bool.and_eq_true] at hp
  obtain ⟨st, hst, hport, hn, h1, hstart⟩ := hrd x.1.2.1 (List.mem_of_getElem? hq) x.1.2.2 hi hp.1 hp.2
  obtain ⟨j, hj, hmj⟩ := rowLetters_index P segs 0 row mss hlen m hLm
  rw [← hx, h1] at hj
  have hj0 : j = 0 := by omega
  rw [← hx, hj0, Nat.add_zero, Nat.sub_zero, offsetOf_eq_portLens P segs ws addr hW row x.1.1 x.1.2.1 hnd hq, ← hn,
    ← hport] at hmj
  have hin : readPort endOf st ∈ row := hport ▸ List.mem_of_getElem? hq
  obtain ⟨v, hv, hpath⟩ := withReads_readLinks X ws letterCup carries tabOrig tabSteps free P letter endOf e0 addr row
    hnd he0 pieces c hpieces hout st hst hin
  exact ⟨v, hstart v hv, by rw [hmj]; exact hpath⟩

end ReadRuns

end SymPlGH.Record.Direct
