module

public import SymPlGH.Even.Direct.FirstOccProgram
public import SymPlGH.Even.Direct.RReduceProgram
public import SymPlGH.Algorithm.Bands.RunWord

/-!
# The mark word of a marked band system

See Section 14: the positions are computed from the finished diagram, without scanning the expanded list.

The reconstruction of the identifier word from the records of the marked reduction is rebuilt with every isolated
interval written as copies of its mark (`markPart`, `markRecM`): one at a marked interval, zero at an unmarked one,
both by doubling (`WProg.rep`), so the reconstruction needs no bound on the number of orbits. Its word is the
identifier word read through `0 ↦ 1`, `k + 1 ↦ 0` (`map_mrecPart`, `foldl_markRecM_ids`), so by operation 1 it is the
indicator of the marked orbits (`markWordR_spec`). A system marked at one coordinate has the orbit of that coordinate as
its only marked orbit, and its mark word is the indicator of that orbit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## The appended words -/

/-- The mark read off an identifier: `1` at a marked coordinate (identifier `0`), `0` elsewhere. -/
def markOfId (i : ℕ) : ℕ := if i = 0 then 1 else 0

/-- **The word appended to the mark word by a record**: an isolated interval writes its mark, a deleted interval and a
batch their slices of the word. -/
def markPart (u : List ℕ) : MRecord → List ℕ
  | .iso w _ m => List.replicate w (if m then 1 else 0)
  | r => mrecPart 0 u r

/-- Marking identifiers commutes with taking a slice. -/
theorem map_sliceOf (u : List ℕ) (sl : ℕ × ℕ × Bool) : (sliceOf u sl).map markOfId = sliceOf (u.map markOfId) sl := by
  unfold sliceOf
  split_ifs <;> simp [List.map_reverse, List.map_take, List.map_drop]

/-- **The appended words correspond**: the word appended to the identifier word, read through the marks, is the word
appended to the mark word. -/
theorem map_mrecPart (c : ℕ) (u : List ℕ) (r : MRecord) :
    (mrecPart c u r).map markOfId = markPart (u.map markOfId) r := by
  cases r with
  | iso w ρ m =>
      cases m
      · simp only [mrecPart, Bool.false_eq_true, ↓reduceIte, markPart]
        refine List.ext_getElem (by simp [length_isoIds]) fun i h1 h2 => ?_
        simp only [List.getElem_map, List.getElem_replicate, markOfId]
        have hi : i < w := by simpa [length_isoIds] using h1
        unfold isoIds
        simp only [List.getElem_map, List.getElem_range]
        split_ifs <;> omega
      · simp [mrecPart, markPart, markOfId]
  | move l s ρ => simp only [mrecPart, markPart, map_sliceOf]
  | batch k sl =>
      simp only [mrecPart, markPart, List.map_flatten, List.map_replicate, List.map_flatMap, map_sliceOf]

/-- One record of the expansion of the mark word. -/
def markExpand (u : List ℕ) (r : MRecord) : List ℕ := u ++ markPart u r

/-- **The expansion of the mark word is the expansion of the identifier word read through the marks.** -/
theorem foldl_markExpand : ∀ (rs : List MRecord) (st : List ℕ × ℕ),
    (rs.foldl mexpand st).1.map markOfId = rs.foldl markExpand (st.1.map markOfId)
  | [], _ => rfl
  | r :: rs, st => by
      rw [List.foldl_cons, List.foldl_cons, foldl_markExpand rs]
      simp only [mexpand, markExpand, List.map_append, map_mrecPart]

/-! ## The reconstruction on word programs -/

/-- **One record of the reconstruction of the mark word**: an isolated interval repeats its mark by doubling, a deleted
interval or a batch as for the identifier word. -/
def markRecM (st : WProg × ℕ) : MRecord → WProg × ℕ
  | .iso w _ m =>
      let u := WProg.push st.1 (.unit (if m then 1 else 0))
      let q := WProg.rep u.1 u.2 w
      let r := WProg.push q.1 (.cat st.2 q.2)
      (r.1, r.2)
  | r => ((idRecM (st.1, st.2, 0) r).1, (idRecM (st.1, st.2, 0) r).2.1)

/-- One mark step keeps the cursor in range, extends the program, and appends the mark part of the
current identifiers. -/
theorem markRecM_spec (st : WProg × ℕ) (hst : st.2 < st.1.length) (r : MRecord) :
    (markRecM st r).2 < (markRecM st r).1.length ∧ (∃ e, (markRecM st r).1 = st.1 ++ e) ∧
      WProg.ids (markRecM st r).1 (markRecM st r).2 = WProg.ids st.1 st.2 ++ markPart (WProg.ids st.1 st.2) r := by
  obtain ⟨wp, root⟩ := st
  simp only at hst
  cases r with
  | iso w ρ m =>
      simp only [markRecM, markPart]
      obtain ⟨he, hlt, hw⟩ := WProg.rep_spec (WProg.push wp (.unit (if m then 1 else 0))).1
        (WProg.push_lt wp (.unit (if m then 1 else 0))) w
      have he' : ∃ e, (WProg.rep (WProg.push wp (.unit (if m then 1 else 0))).1
          (WProg.push wp (.unit (if m then 1 else 0))).2 w).1 = wp ++ e := by
        obtain ⟨e, he⟩ := he
        exact ⟨[.unit (if m then 1 else 0)] ++ e, by rw [he]; simp [WProg.push]⟩
      refine ⟨WProg.push_lt _ _, WProg.ext_push he' _, ?_⟩
      unfold WProg.ids
      rw [WProg.word_push_last]
      simp only [WNode.read]
      rw [hw, WProg.word_ext _ _ he' hst, WProg.word_push_last]
      simp [WNode.read]
  | move l s ρ =>
      obtain ⟨h1, h2, h3, -⟩ := idRecM_spec (wp, root, 0) hst (.move l s ρ)
      exact ⟨h1, h2, h3⟩
  | batch k sl =>
      obtain ⟨h1, h2, h3, -⟩ := idRecM_spec (wp, root, 0) hst (.batch k sl)
      exact ⟨h1, h2, h3⟩

/-- Folding the mark step over records keeps the cursor in range and computes the folded mark
expansion of the identifiers. -/
theorem foldl_markRecM_ids : ∀ (rs : List MRecord) (st : WProg × ℕ), st.2 < st.1.length →
    (rs.foldl markRecM st).2 < (rs.foldl markRecM st).1.length ∧
      WProg.ids (rs.foldl markRecM st).1 (rs.foldl markRecM st).2 = rs.foldl markExpand (WProg.ids st.1 st.2)
  | [], _, hst => ⟨hst, rfl⟩
  | r :: rs, st, hst => by
      obtain ⟨h1, -, h3⟩ := markRecM_spec st hst r
      obtain ⟨g1, g2⟩ := foldl_markRecM_ids rs (markRecM st r) h1
      rw [List.foldl_cons, List.foldl_cons]
      exact ⟨g1, by rw [g2, h3]; rfl⟩

/-- **The mark word from the run steps**: a word program and its root. -/
def markWordR (S : System Bool) : WProg × ℕ := (runRecords S).foldl markRecM ([.nil], 0)

/-- The cursor of the mark word program of a band system lies inside the program. -/
theorem markWordR_lt (S : System Bool) : (markWordR S).2 < (markWordR S).1.length :=
  (foldl_markRecM_ids (runRecords S) ([.nil], 0) (by simp)).1

/-- **The mark word is the identifier word read through the marks.** -/
theorem markWordR_ids {S : System Bool} (hS : S.WF) :
    WProg.ids (markWordR S).1 (markWordR S).2 = (WProg.ids (idWord S).1 (idWord S).2).map markOfId := by
  have h0 : WProg.ids [WNode.nil] 0 = [] := by
    unfold WProg.ids WProg.word WProg.wordsFrom
    simp [WProg.wordsFrom, WNode.read]
  have hm := (foldl_markRecM_ids (runRecords S) ([.nil], 0) (by simp)).2
  have hi := foldl_idRecM_expand (runRecords S) ([.nil], 0, 0) (by simp)
  have he := idStateR_expand hS
  simp only [h0] at hm hi
  unfold markWordR
  rw [hm]
  have h1 := foldl_markExpand (runRecords S) ([], 0)
  simp only [List.map_nil] at h1
  rw [← h1, ← hi]
  have e2 := congrArg Prod.fst he
  simp only at e2 ⊢
  exact congrArg (List.map markOfId) e2

open Classical in
/-- **The mark word is the indicator of the marked orbits** (operation 1 with the identifiers read through the marks):
one entry per coordinate, `1` exactly at the coordinates of the marked orbits. -/
theorem markWordR_spec {S : System Bool} (hS : S.WF) :
    (WProg.ids (markWordR S).1 (markWordR S).2).length = S.size ∧
      ∀ x < S.size, (WProg.ids (markWordR S).1 (markWordR S).2).getD x 0 = if S.Marked x then 1 else 0 := by
  obtain ⟨hlen, hzero, -⟩ := idWord_spec hS
  rw [markWordR_ids hS, List.length_map]
  refine ⟨hlen, fun x hx => ?_⟩
  have hx' : x < (WProg.ids (idWord S).1 (idWord S).2).length := by rw [hlen]; exact hx
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hx'), List.getElem_map]
  have hid : (WProg.ids (idWord S).1 (idWord S).2)[x]'hx' = idAt S x := by
    unfold idAt
    rw [List.getD_eq_getElem _ _ hx']
  rw [hid]
  unfold markOfId
  by_cases hm : S.Marked x
  · rw [ite_eq_left ((hzero x hx).mpr hm), ite_eq_left hm]
  · rw [ite_eq_right (fun h => hm ((hzero x hx).mp h)), ite_eq_right hm]

/-! ## The reconstruction on the decorated program -/

section Deco

open SymPlGH.Record.Direct SymPlGH.Record.Direct.CompileProg DecoProgram

/-- **One record of the reconstruction of the mark word on the decorated program**: an isolated interval repeats the
letter of its mark by the bits of its width, a deleted interval or a batch as for the identifier word. -/
def markRecD (st : IdStD) : MRecord → IdStD
  | .iso w _ m =>
      let u := DecoProgram.push st.1 (idLetter (if m then 1 else 0))
      let q := repD u.1 u.2 w
      let r := DecoProgram.push q.1 (.cat st.2.1 q.2)
      (r.1, r.2, st.2.2)
  | .move l s ρ => idRecD 0 st (.move l s ρ)
  | .batch k sl => idRecD 0 st (.batch k sl)

/-- The identifier step on a move ignores the third component of the state and leaves it unchanged. -/
theorem idRecM_move_fst (st : IdState) (l s : ℕ) (ρ : Bool) :
    (idRecM st (.move l s ρ)).1 = (idRecM (st.1, st.2.1, 0) (.move l s ρ)).1 ∧
      (idRecM st (.move l s ρ)).2.1 = (idRecM (st.1, st.2.1, 0) (.move l s ρ)).2.1 ∧
      (idRecM st (.move l s ρ)).2.2 = st.2.2 := by
  obtain ⟨wp, root, c⟩ := st
  refine ⟨rfl, rfl, ?_⟩
  simp only [idRecM, idRec]

/-- The identifier step on a batch ignores the third component of the state and leaves it unchanged. -/
theorem idRecM_batch_fst (st : IdState) (k : ℕ) (sl : List (ℕ × ℕ × Bool)) :
    (idRecM st (.batch k sl)).1 = (idRecM (st.1, st.2.1, 0) (.batch k sl)).1 ∧
      (idRecM st (.batch k sl)).2.1 = (idRecM (st.1, st.2.1, 0) (.batch k sl)).2.1 ∧
      (idRecM st (.batch k sl)).2.2 = st.2.2 :=
  ⟨rfl, rfl, rfl⟩

/-- **On the image of a word program, a record of the mark word on the decorated program is the record.** -/
theorem markRecD_toDeco (st : IdState) (x : MRecord) :
    markRecD (stToDeco st) x =
      (WProg.toDeco (markRecM (st.1, st.2.1) x).1, (markRecM (st.1, st.2.1) x).2, st.2.2) := by
  obtain ⟨wp, root, c⟩ := st
  cases x with
  | iso w ρ m =>
      simp only [markRecD, markRecM, stToDeco]
      rw [idLetter_eq, WProg.push_toDeco, repD_toDeco, show DecoNode.cat root
        (WProg.rep (WProg.push wp (.unit (if m then 1 else 0))).1 (WProg.push wp (.unit (if m then 1 else 0))).2 w).2 =
          (WNode.cat root (WProg.rep (WProg.push wp (.unit (if m then 1 else 0))).1
            (WProg.push wp (.unit (if m then 1 else 0))).2 w).2).toDeco from rfl, WProg.push_toDeco]
  | move l s ρ =>
      have h := idRecD_toDeco 0 (wp, root, c) (.move l s ρ)
      obtain ⟨e1, e2, e3⟩ := idRecM_move_fst (wp, root, c) l s ρ
      simp only [markRecD, markRecM, clampW] at h ⊢
      rw [h]
      simp only [stToDeco, e1, e2, e3]
  | batch k sl =>
      have h := idRecD_toDeco 0 (wp, root, c) (.batch k sl)
      obtain ⟨e1, e2, e3⟩ := idRecM_batch_fst (wp, root, c) k sl
      simp only [markRecD, markRecM, clampW] at h ⊢
      rw [h]
      simp only [stToDeco, e1, e2, e3]

/-- Folding the decoded mark step agrees with decoding the folded mark step. -/
theorem foldl_markRecD_toDeco : ∀ (rs : List MRecord) (st : WProg × ℕ) (c : ℕ),
    rs.foldl markRecD (WProg.toDeco st.1, st.2, c) =
      (WProg.toDeco (rs.foldl markRecM st).1, (rs.foldl markRecM st).2, c)
  | [], _, _ => rfl
  | x :: rs, st, c => by
      rw [List.foldl_cons, List.foldl_cons]
      have h := markRecD_toDeco (st.1, st.2, c) x
      simp only [stToDeco] at h
      rw [h]
      exact foldl_markRecD_toDeco rs (markRecM st x) c

/-- The bit size of `1` is at most any `m ≥ 8`. -/
theorem nsz_one_le {m : ℕ} (h : 8 ≤ m) : natBitEncoding.size 1 ≤ m := by
  have : natBitEncoding.size 1 = 1 := rfl
  omega

/-- **One record of the mark word on the decorated program** writes at most `recNodesD` nodes and raises the depth
bound by at most `recDepthD`, as a record of the identifier word without a bound. -/
theorem markRecD_props (st : IdStD) (x : MRecord) {H m E : ℕ} (hH : DepthLE st.1 H) (hF : FOK m st.1)
    (hr : natBitEncoding.size st.2.1 ≤ m) (hc : natBitEncoding.size st.2.2 ≤ m) (hx : RecBitsOK m E x)
    (hm : st.1.length + recNodesD H E 0 + 2 * (H + recDepthD E 0) + 8 ≤ m) :
    (markRecD st x).1.length ≤ st.1.length + recNodesD H E 0 ∧ DepthLE (markRecD st x).1 (H + recDepthD E 0) ∧
      FOK m (markRecD st x).1 ∧ natBitEncoding.size (markRecD st x).2.1 ≤ m ∧ (markRecD st x).2.2 ≤ st.2.2 := by
  cases x with
  | iso w ρ b =>
      obtain ⟨ps, root, c⟩ := st
      simp only at hH hF hr hc hm ⊢
      unfold recNodesD recDepthD at hm ⊢
      have hw : w.bits.length ≤ E := hx
      have hb : natBitEncoding.size (if b then 1 else 0) ≤ m := by
        split_ifs
        · exact nsz_one_le (by omega)
        · exact nsz_zero m
      obtain ⟨u1, u2, -, u4, u5⟩ := push_props_leaf hH hF (Or.inr ⟨_, rfl⟩) (nodeOK_letter hb) (by omega)
      obtain ⟨-, q1, q2, q4, q5⟩ := repD_props (DecoProgram.push ps (idLetter (if b then 1 else 0))).1
        (DecoProgram.push ps (idLetter (if b then 1 else 0))).2 w u2 u4 (by omega) u5
      obtain ⟨r1, r2, -, r4, r5⟩ := push_props_cat q2 q4 root (repD (DecoProgram.push ps
        (idLetter (if b then 1 else 0))).1 (DecoProgram.push ps (idLetter (if b then 1 else 0))).2 w).2 hr q5
        (by omega)
      simp only [markRecD]
      refine ⟨by omega, r2.mono (by omega), r4, r5, le_rfl⟩
  | move l s ρ =>
      have hc' : natBitEncoding.size (st.2.2 + 0) ≤ m := by simpa using hc
      obtain ⟨h1, h2, h3, h4, h5⟩ := idRecD_props 0 st (.move l s ρ) hH hF hr hc' hx hm
      simp only [markRecD]
      exact ⟨h1, h2, h3, h4, by simpa using h5⟩
  | batch k sl =>
      have hc' : natBitEncoding.size (st.2.2 + 0) ≤ m := by simpa using hc
      obtain ⟨h1, h2, h3, h4, h5⟩ := idRecD_props 0 st (.batch k sl) hH hF hr hc' hx hm
      simp only [markRecD]
      exact ⟨h1, h2, h3, h4, by simpa using h5⟩

/-- **The mark word over records**: after `j` records with numbers bounded by `E`, depths at most `H + j recDepthD`
and at most `j recNodesD` new nodes. -/
theorem foldl_markRecD_props (E : ℕ) {m : ℕ} : ∀ (rs : List MRecord) (st : IdStD) (H : ℕ), DepthLE st.1 H →
    FOK m st.1 → natBitEncoding.size st.2.1 ≤ m → natBitEncoding.size st.2.2 ≤ m → (∀ x ∈ rs, RecBitsOK m E x) →
    st.1.length + rs.length * recNodesD (H + rs.length * recDepthD E 0) E 0 +
      2 * (H + (rs.length + 1) * recDepthD E 0) + 8 ≤ m →
    (rs.foldl markRecD st).1.length ≤ st.1.length + rs.length * recNodesD (H + rs.length * recDepthD E 0) E 0 ∧
      DepthLE (rs.foldl markRecD st).1 (H + rs.length * recDepthD E 0) ∧ FOK m (rs.foldl markRecD st).1 ∧
      natBitEncoding.size (rs.foldl markRecD st).2.1 ≤ m
  | [], st, H, hH, hF, hr, _, _, _ => ⟨by simp, by simpa using hH, hF, hr⟩
  | x :: rs, st, H, hH, hF, hr, hc, hx, hm => by
      simp only [List.length_cons] at hm ⊢
      have hmono : recNodesD H E 0 ≤ recNodesD (H + (rs.length + 1) * recDepthD E 0) E 0 := by
        unfold recNodesD
        have : E * (2 * (H + 2 * E) + 4) ≤ E * (2 * (H + (rs.length + 1) * recDepthD E 0 + 2 * E) + 4) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have hmul : (rs.length + 1) * recNodesD (H + (rs.length + 1) * recDepthD E 0) E 0 =
          rs.length * recNodesD (H + (rs.length + 1) * recDepthD E 0) E 0 +
            recNodesD (H + (rs.length + 1) * recDepthD E 0) E 0 := by ring
      have hmulD : (rs.length + 1 + 1) * recDepthD E 0 = (rs.length + 1) * recDepthD E 0 + recDepthD E 0 := by ring
      have hD1 : recDepthD E 0 ≤ (rs.length + 1) * recDepthD E 0 := Nat.le_mul_of_pos_left _ (by omega)
      obtain ⟨l1, d1, f1, s1, c1⟩ := markRecD_props st x hH hF hr hc (hx x List.mem_cons_self) (by omega)
      have hHH : H + recDepthD E 0 + rs.length * recDepthD E 0 = H + (rs.length + 1) * recDepthD E 0 := by ring
      have hHH2 : H + recDepthD E 0 + (rs.length + 1) * recDepthD E 0 = H + (rs.length + 1 + 1) * recDepthD E 0 := by
        ring
      have hc1 : natBitEncoding.size (markRecD st x).2.2 ≤ m := (natBitEncoding_size_mono c1).trans hc
      have hm1 : (markRecD st x).1.length + rs.length * recNodesD (H + recDepthD E 0 + rs.length * recDepthD E 0) E 0 +
          2 * (H + recDepthD E 0 + (rs.length + 1) * recDepthD E 0) + 8 ≤ m := by
        rw [hHH, hHH2]
        omega
      obtain ⟨g1, g2, g3, g4⟩ := foldl_markRecD_props E rs (markRecD st x) (H + recDepthD E 0) d1 f1 s1 hc1
        (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hm1
      rw [List.foldl_cons]
      rw [hHH] at g1 g2
      refine ⟨by omega, g2.mono (by omega), g3, g4⟩

end Deco

end SymPlGH.Algorithm.Bands

/-! ## The mark word as a program -/

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram
open SymPlGH.Algorithm.Bands

/-- The step of the fold of the mark word. -/
def markRecS (x : IdStD × MRecord) : IdStD := markRecD x.1 x.2

/-- **One record of the mark word**, as a program. -/
def markClient0 : Program (IdStD × MRecord) IdStD (prodBitEncoding idStB mrecBits) idStB :=
  let I := prodBitEncoding idStB mrecBits
  let st : Program _ IdStD I idStB := projectFirst _ _
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp st
  let root : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond _ _).comp st)
  let c : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond _ _).comp st)
  let code : Program _ (ℕ × ℕ × ℕ × Bool × Bool × List (ℕ × ℕ × Bool)) I mRCB :=
    mrecCodeProgram.comp (projectSecond _ _)
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let a : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp code)
  let b : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let ρ : Program _ Bool I BB := (projectFirst BB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp code)))
  let mk : Program _ Bool I BB := (projectFirst BB _).comp ((projectSecond BB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp ((projectSecond NB _).comp code))))
  let sl : Program _ (List (ℕ × ℕ × Bool)) I (listBitEncoding SlB) := (projectSecond BB _).comp
    ((projectSecond BB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))))
  let fin (q : Program _ (DecoProgram × ℕ) I pNB) : Program _ IdStD I idStB :=
    let r : Program _ (DecoProgram × ℕ) I pNB :=
      pushCopyProgram.comp ((((projectFirst _ NB).comp q).fanout root).fanout ((projectSecond _ NB).comp q))
    ((projectFirst _ NB).comp r).fanout (((projectSecond _ NB).comp r).fanout c)
  let u : Program _ (DecoProgram × ℕ) I pNB :=
    pushIdProgram.comp (ps.fanout (ifProgram mk (constant I NB 1) (constant I NB 0)))
  let isoT : Program _ IdStD I idStB := fin (repProgram.comp (u.fanout a))
  let mv : Program _ IdStD I idStB := fin (sliceNodeProgram.comp (ps.fanout (root.fanout (b.fanout (a.fanout ρ)))))
  let e : Program _ (DecoProgram × ℕ) I pNB := pushEmptyProgram.comp ps
  let bs : Program _ (DecoProgram × ℕ) I pNB := slicesNodeProgram.comp ((e.fanout root).fanout sl)
  let bt : Program _ IdStD I idStB := fin (repProgram.comp (bs.fanout a))
  ifProgram (eqP tag (constant I NB 0)) isoT (ifProgram (eqP tag (constant I NB 1)) mv bt)

/-- Running the program `markClient0` on `x` returns `markRecS x`. -/
theorem markClient0_run (x : IdStD × MRecord) : markClient0.run x = markRecS x := by
  obtain ⟨⟨ps, root, c⟩, r⟩ := x
  cases r with
  | iso w ρ m =>
      simp only [markClient0, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, ifProgram_run,
        eqP_run, constant_run, mrecCodeProgram_run, mrecCode, pushIdProgram_run, repProgram_run,
        pushCopyProgram_run']
      unfold markRecS markRecD
      cases m <;> rfl
  | move l s ρ =>
      simp only [markClient0, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, ifProgram_run,
        eqP_run, constant_run, mrecCodeProgram_run, mrecCode, sliceNodeProgram_run, pushCopyProgram_run']
      rfl
  | batch k sl =>
      simp only [markClient0, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, ifProgram_run,
        eqP_run, constant_run, mrecCodeProgram_run, mrecCode, pushEmptyProgram_run, slicesNodeProgram_run,
        repProgram_run, pushCopyProgram_run']
      rfl

/-- **One record of the mark word**, its run the step. -/
def markClient : Program (IdStD × MRecord) IdStD (prodBitEncoding idStB mrecBits) idStB :=
  markClient0.transport markRecS markClient0_run

/-- The bit size of an identifier state is the sum of the sizes of its three components with their
framing bits. -/
theorem idStB_size (st : IdStD) :
    idStB.size st = 2 * decoProgramBits.size st.1 + 1 + (2 * natBitEncoding.size st.2.1 + 1 +
      natBitEncoding.size st.2.2) := by
  simp only [prodBitEncoding_size]

/-- The constant of the prefix bound of the mark word. -/
def markConstant : ℕ := 520000

/-- The intermediate states of the mark fold are bounded by a monomial in the input size. -/
theorem markRec_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound idStB mrecBits markRecS (monomialMajorant markConstant 8) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding idStB mrecBits).size (st, entries) =
      2 * idStB.size st + 1 + (listBitEncoding mrecBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding idStB mrecBits).size (st, entries) = n at hin ⊢
  obtain ⟨ps, root, c⟩ := st
  have run : TM2ThreadedListFold.stateAfter markRecS (ps, root, c) consumed =
      consumed.foldl markRecD (ps, root, c) := rfl
  rw [run]
  have hst := idStB_size (ps, root, c)
  simp only at hst
  have hL0 : ps.length ≤ n := by have := decoLength_le_size ps; omega
  have hc : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize mrecBits entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  obtain ⟨m, hmdef⟩ : ∃ m, m = 100 * (n + 1) ^ 4 := ⟨_, rfl⟩
  have hsq : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hnm : n ≤ m := by omega
  have hF : FOK m ps := fOK_mono (fOK_of_size ps) (by omega)
  have hrec : ∀ x ∈ consumed, RecBitsOK m n x := by
    intro x hx
    have hx' : x ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hx
    have h1 : mrecBits.size x ≤ (listBitEncoding mrecBits).size entries :=
      elementSize_le_listBitEncodingSize mrecBits hx'
    exact RecBitsOK.mono hnm (recBitsOK_of_size x (by omega))
  have hδ : recDepthD n 0 ≤ 5 * n + 2 := by unfold recDepthD; omega
  have hH' : ps.length + consumed.length * recDepthD n 0 ≤ 5 * n ^ 2 + 3 * n := by
    have : consumed.length * recDepthD n 0 ≤ n * (5 * n + 2) := Nat.mul_le_mul hc hδ
    nlinarith
  have hN : recNodesD (ps.length + consumed.length * recDepthD n 0) n 0 ≤ recNodesD (5 * n ^ 2 + 3 * n) n n :=
    recNodesD_mono hH' le_rfl (Nat.zero_le _)
  have hN' := idRec_poly3 n
  have hcN : consumed.length * recNodesD (ps.length + consumed.length * recDepthD n 0) n 0 ≤
      n * (10 * n ^ 3 + 20 * n ^ 2 + 14 * n + 6) := Nat.mul_le_mul hc (le_trans hN hN')
  have hD2 : (consumed.length + 1) * recDepthD n 0 ≤ (n + 1) * (5 * n + 2) := Nat.mul_le_mul (by omega) hδ
  have hpoly := idRec_poly1 n
  obtain ⟨g1, -, g3, g4⟩ := foldl_markRecD_props n consumed (ps, root, c) ps.length (depthLE_length _) hF
    (by simp only; omega) (by simp only; omega) hrec (by simp only; omega)
  simp only at g1
  have hcfin : natBitEncoding.size (consumed.foldl markRecD (ps, root, c)).2.2 ≤ m := by
    have e : ∀ (rs : List MRecord) (s : IdStD), (rs.foldl markRecD s).2.2 ≤ s.2.2 := by
      intro rs
      induction rs with
      | nil => intro s; exact le_rfl
      | cons y rs ih =>
          intro s
          rw [List.foldl_cons]
          refine (ih _).trans ?_
          cases y with
          | iso w ρ b => exact le_rfl
          | move l s' ρ =>
              show (idRecD 0 s (.move l s' ρ)).2.2 ≤ s.2.2
              simp only [idRecD, le_refl]
          | batch k sl =>
              show (idRecD 0 s (.batch k sl)).2.2 ≤ s.2.2
              simp only [idRecD, le_refl]
    have h1 := natBitEncoding_size_mono (e consumed (ps, root, c))
    simp only at h1
    omega
  generalize consumed.foldl markRecD (ps, root, c) = fin at g1 g3 g4 hcfin ⊢
  have hLf : fin.1.length ≤ m := by omega
  have p1 := decoProgram_size_le g3
  have hfin := idStB_size fin
  have q1 : fin.1.length * (6 * m + 13) ≤ m * (6 * m + 13) := Nat.mul_le_mul hLf (le_refl _)
  have q4 : m + 1 ≤ 101 * (n + 1) ^ 4 := by
    have : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  have q5 : 50 * (m + 1) ^ 2 ≤ 520000 * (n + 1) ^ 8 := by
    have := Nat.pow_le_pow_left q4 2
    have e : (101 * (n + 1) ^ 4) ^ 2 = 10201 * (n + 1) ^ 8 := by ring
    omega
  have q6 : 2 * (2 * (m * (6 * m + 13) + 1)) + 1 + (2 * m + 1 + m) ≤ 50 * (m + 1) ^ 2 := by nlinarith
  calc idStB.size fin ≤ 50 * (m + 1) ^ 2 := by omega
    _ ≤ 520000 * (n + 1) ^ 8 := q5
    _ = (monomialMajorant markConstant 8).eval n := by rw [monomialMajorant_eval, markConstant]

/-- **The mark word of a list of records as a program**: the word program and its root. -/
def markWordProgram : Program (List MRecord) (DecoProgram × ℕ) (listBitEncoding mrecBits) pNB :=
  let I := listBitEncoding mrecBits
  let init : Program _ IdStD I idStB := constant I idStB ([DecoNode.empty], 0, 0)
  let fold : Program _ IdStD I idStB :=
    (threadedListFold idStB mrecBits markClient markConstant 8 markRec_prefixBound).comp
      (init.fanout (Program.identity I))
  ((projectFirst _ _).comp fold).fanout ((projectFirst NB NB).comp ((projectSecond _ _).comp fold))

/-- Running the mark word program on records returns the decoded result of folding the mark step
from the empty program. -/
theorem markWordProgram_run (rs : List MRecord) :
    markWordProgram.run rs = (WProg.toDeco (rs.foldl markRecM ([.nil], 0)).1, (rs.foldl markRecM ([.nil], 0)).2) := by
  have h := foldl_markRecD_toDeco rs ([.nil], 0) 0
  simp only at h
  simp only [markWordProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    Program.identity_run]
  change ((rs.foldl (fun s e => markRecS (s, e)) ([DecoNode.empty], 0, 0)).1,
    (rs.foldl (fun s e => markRecS (s, e)) ([DecoNode.empty], 0, 0)).2.1) = _
  have e : (fun s e => markRecS (s, e)) = markRecD := rfl
  rw [e, show ([DecoNode.empty] : DecoProgram) = WProg.toDeco [.nil] from rfl, h]

/-- **The mark word of a marked band system**: the records of its reduction by run steps, rebuilt with the marks. -/
def markWordSysProgram : Program (System Bool) (DecoProgram × ℕ) sysB pNB := markWordProgram.comp runRecordsProgram

/-- Under `hS`, running the program `markWordSysProgram` on `S` returns `(WProg.toDeco (markWordR
S).1, (markWordR S).2)`. -/
theorem markWordSysProgram_run {S : System Bool} (hS : S.WF) :
    markWordSysProgram.run S = (WProg.toDeco (markWordR S).1, (markWordR S).2) := by
  simp only [markWordSysProgram, Program.comp_run, runRecordsProgram_run hS, markWordProgram_run]
  rfl

/-- **The first marked coordinate over blocks**, input `(S, blocks)`. -/
def firstMarkedProgram : Program (System Bool × List (ℕ × ℕ × Bool)) (Option ℕ)
    (prodBitEncoding sysB (listBitEncoding SlB)) (optionBitEncoding NB) :=
  let I := prodBitEncoding sysB (listBitEncoding SlB)
  let w : Program _ (DecoProgram × ℕ) I pNB := markWordSysProgram.comp (projectFirst _ _)
  let fo : Program _ (List (Option ℕ)) I (listBitEncoding (optionBitEncoding NB)) :=
    firstOccProgram.comp (w.fanout ((projectSecond _ _).fanout (constant I UnitsB [()])))
  (selectFramedListGetD (optionBitEncoding NB) none).comp ((constant I NB 0).fanout fo)

open Classical in
/-- **On a well-formed marked system the program finds the first coordinate of a marked orbit in the blocks.** -/
theorem firstMarkedProgram_run {S : System Bool} (hS : S.WF) (blocks : List (ℕ × ℕ × Bool)) :
    firstMarkedProgram.run (S, blocks) = (blockCoords blocks).find? fun x => decide (x < S.size ∧ S.Marked x) := by
  obtain ⟨hlen, hval⟩ := markWordR_spec hS
  simp only [firstMarkedProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, markWordSysProgram_run hS, selectFramedListGetD_run]
  rw [firstOccProgram_run_toDeco _ (markWordR_lt S), firstOcc_spec]
  simp only [List.length_singleton, List.range_one, List.map_cons, List.map_nil, List.getElem?_cons_zero,
    Option.getD_some, Nat.zero_add]
  congr 1
  funext x
  by_cases hx : x < S.size
  · rw [hval x hx]
    by_cases hm : S.Marked x <;> simp [hm, hx]
  · have hge : (WProg.ids (markWordR S).1 (markWordR S).2).length ≤ x := by omega
    rw [List.getD_eq_default _ _ hge]
    simp [hx]

end SymPlGH.Record.Direct.CompileProg
