module

public import SymPlGH.Algorithm.Bands.FnReduce
public import SymPlGH.Algorithm.Bands.FnGeo
public import SymPlGH.Algorithm.Bands.WordSlices
public import SymPlGH.Algorithm.Bands.Values

/-!
# The value word from the run steps on addresses

Section 14, operation 2 by run steps, a complete turn repeated `k` times reconstructed at once: the
records of the reduction by run steps on addresses are written on a word program, one record after the other
(`valRecF`): an isolation or a move as in `valRec`, a batch of whole turns as its blocks of powers by doubling
(`geoWord`) over the word it repeats (`batchBase`). The word of each record is the value it appends (`valRecF_word`), so
the word of the reconstruction (`valueWordF`) is the value word of operation 2 (`valueWordF_word`): both are the values
of the one run of single steps of the coded system of functions (`valueWord_expand`, `crruns_expand`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

variable {B : Type}

/-! ## The reduction of band codes read through the functions -/

/-- A step of the band algorithm on a well-formed system with valid function addresses gives a
    well-formed system. -/
theorem step_wfF {S S' : System ℕ} {fp fp' : List (FnNode B)} {r : Record} (hS : S.WF) (hfn : FnAll S fp)
    (h : step S fp = some (S', fp', r)) : S'.WF := by
  have hne : S.src ≠ [] := fun he => by rw [System.step_nil he] at h; exact absurd h (by simp)
  obtain ⟨S'', fp'', r', h', hcase⟩ := System.step_cases hS (fun i hi => fnAt_lt' hS hfn hi) hne
  rw [h] at h'
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl, rfl⟩ := h'
  rcases hcase with ⟨w, ρ, f, -, -, -, hiso⟩ | ⟨l, s, ρ, f, -, hsp⟩
  · exact hiso.wf
  · exact hsp.wf

/-- The initial function program carries every function code of the initial system. -/
theorem fnAll_initSys (S : System B) : FnAll (initSys S) (initFp S) := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  simp only [initSys, initFp, System.bands, List.getElem_mapIdx, List.length_map]
  simpa [initSys, System.bands] using hi

section Eval

variable {V : Type} (ι : B → V → V)

/-- **A run of the reduction of band codes, read through the functions, is the run of the coded system of
functions.** -/
theorem runs_fnView {S : System ℕ} {fp : List (FnNode B)} {rs : List Record} {fpf : List (FnNode B)}
    (h : Runs S fp rs fpf) (hS : S.WF) (hfn : FnAll S fp) :
    CRuns (fnView ι S fp) (rs.map (toCRec fun f => endOf (fnEval ι fpf f))) := by
  induction h with
  | done S fp hnil => exact CRuns.done _ hnil
  | step S S' fp fp' r rs fpf hst hrun ih =>
      obtain ⟨hfn', hext, hr⟩ := step_facts hS hfn hst
      have hrec : toCRec (fun f => endOf (fnEval ι fpf f)) r = toCRec (fun f => endOf (fnEval ι fp' f)) r := by
        rw [toCRec_eq_map, toCRec_eq_map]
        exact CRecord.map_ext ι (hr.mono (le_length_of_ext hext)) (Runs.ext hrun)
      rw [List.map_append, List.map_singleton, hrec]
      refine CRuns.step _ _ _ _ ?_ (ih (step_wfF hS hfn hst) hfn')
      rw [step_fnView ι hS hfn, hst]
      rfl

/-- The value part of a record under the evaluated function program equals the coded value part of
    the record whose functions are replaced by their end values. -/
theorem valPart_eq (val : ℕ → V) (fp : List (FnNode B)) (u : List V) (r : Record) :
    valPart val (fnEval ι fp) u r = valPartC (val 0) u (toCRec (fun f => endOf (fnEval ι fp f)) r) := by
  cases r <;> rfl

/-- Folding the value records over a list of records computes the expected word. -/
theorem foldl_valRec_word (val : ℕ → V) (act : ℕ → V → V) : ∀ (rs : List Record) (st : ValState),
    st.2 < st.1.length → WProg.word val act (rs.foldl valRec st).1 (rs.foldl valRec st).2 =
      rs.foldl (fun u r => u ++ valPart val act u r) (WProg.word val act st.1 st.2)
  | [], _, _ => rfl
  | r :: rs, st, hst => by
      obtain ⟨h1, -, h3⟩ := valRec_spec st hst r
      rw [List.foldl_cons, List.foldl_cons, foldl_valRec_word val act rs _ h1, h3 val act]

/-- **The value word of operation 2 is the expansion of the run of the coded system of functions.** -/
theorem valueWord_expand {S : System B} (hS : S.WF) (val : ℕ → V) {crs : List (CRecord (Function.End V))}
    (hc : CRuns (fnView ι (initSys S) (initFp S)) crs) :
    WProg.word val (fnEval ι (valueWord S).2.2) (valueWord S).1 (valueWord S).2.1 =
      crs.foldl (cexpand (val 0)) [] := by
  rw [hc.unique (runs_fnView ι (runs_reduce hS) hS.initSys (fnAll_initSys S))]
  unfold valueWord
  rw [foldl_valRec_word val _ _ ([.nil], 0) (by simp), List.foldl_map]
  have h0 : WProg.word val (fnEval ι (reduce S).2) [WNode.nil] 0 = [] := rfl
  rw [h0]
  congr 1
  funext u r
  rw [valPart_eq]
  rfl

end Eval

/-! ## The reconstruction of the values on addresses -/

/-- **One slice of a batch of a source winner**: the slice of the word `root`, reversed when flagged, under its code,
joined after the word at `q.2`. -/
def sliceWordF (root : ℕ) (q : WProg × ℕ) (x : ℕ × ℕ × Bool × ℕ) : WProg × ℕ :=
  WProg.push (WProg.push (if x.2.2.1 then WProg.push (WProg.slice q.1 root x.1 x.2.1).1
        (.rev (WProg.slice q.1 root x.1 x.2.1).2) else WProg.slice q.1 root x.1 x.2.1).1
      (.app x.2.2.2 (if x.2.2.1 then WProg.push (WProg.slice q.1 root x.1 x.2.1).1
        (.rev (WProg.slice q.1 root x.1 x.2.1).2) else WProg.slice q.1 root x.1 x.2.1).2)).1
    (.cat q.2 (WProg.push (if x.2.2.1 then WProg.push (WProg.slice q.1 root x.1 x.2.1).1
        (.rev (WProg.slice q.1 root x.1 x.2.1).2) else WProg.slice q.1 root x.1 x.2.1).1
      (.app x.2.2.2 (if x.2.2.1 then WProg.push (WProg.slice q.1 root x.1 x.2.1).1
        (.rev (WProg.slice q.1 root x.1 x.2.1).2) else WProg.slice q.1 root x.1 x.2.1).2)).2)

/-- The slice of a word program read reversed when flagged. -/
def sliceRevF (wp : WProg) (root s l : ℕ) (ρ : Bool) : WProg × ℕ :=
  if ρ then WProg.push (WProg.slice wp root s l).1 (.rev (WProg.slice wp root s l).2) else WProg.slice wp root s l

/-- The addressed slice word pushes onto the word program the application node of the reversed
    slice and then the concatenation of `q.2` with that node. -/
theorem sliceWordF_eq (root : ℕ) (q : WProg × ℕ) (x : ℕ × ℕ × Bool × ℕ) : sliceWordF root q x =
    WProg.push (WProg.push (sliceRevF q.1 root x.1 x.2.1 x.2.2.1).1
      (.app x.2.2.2 (sliceRevF q.1 root x.1 x.2.1 x.2.2.1).2)).1
      (.cat q.2 (WProg.push (sliceRevF q.1 root x.1 x.2.1 x.2.2.1).1
        (.app x.2.2.2 (sliceRevF q.1 root x.1 x.2.1 x.2.2.1).2)).2) := rfl

/-- **The word repeated by a batch**: for an image winner the last values of the total length of the slices under the
code `t` of the winner, else the slices under their codes. -/
def batchBase (wp : WProg) (root t : ℕ) (sl : List (ℕ × ℕ × Bool × ℕ)) (img : Bool) : WProg × ℕ :=
  if img then
    WProg.push (WProg.slice wp root (WProg.wlen wp root - (sl.map fun x => x.2.1).sum) (sl.map fun x => x.2.1).sum).1
      (.app t (WProg.slice wp root (WProg.wlen wp root - (sl.map fun x => x.2.1).sum)
        (sl.map fun x => x.2.1).sum).2)
  else sl.foldl (sliceWordF root) (WProg.push wp .nil)

/-- The blocks of powers of a batch, on the word it repeats. -/
def batchGeo (st : WProg × ℕ × List (FnNode B)) (k t : ℕ) (sl : List (ℕ × ℕ × Bool × ℕ)) (img : Bool) :
    (WProg × ℕ) × (List (FnNode B) × Option ℕ) :=
  geoWord (batchBase st.1 st.2.1 t sl img).1 st.2.2 t (batchBase st.1 st.2.1 t sl img).2 k !img

/-- **One record of the reconstruction of the values on addresses**, on the word program, the address of the current
word and the function program: an isolation or a move as in `valRec`, a batch as its blocks of powers. -/
def valRecF (st : WProg × ℕ × List (FnNode B)) : CRecord ℕ → WProg × ℕ × List (FnNode B)
  | .iso w ρ f => ((valRec (st.1, st.2.1) (.iso w ρ f)).1, (valRec (st.1, st.2.1) (.iso w ρ f)).2, st.2.2)
  | .move l s ρ f => ((valRec (st.1, st.2.1) (.move l s ρ f)).1, (valRec (st.1, st.2.1) (.move l s ρ f)).2, st.2.2)
  | .batch k t sl img =>
      ((WProg.push (batchGeo st k t sl img).1.1 (.cat st.2.1 (batchGeo st k t sl img).1.2)).1,
        (WProg.push (batchGeo st k t sl img).1.1 (.cat st.2.1 (batchGeo st k t sl img).1.2)).2,
        (batchGeo st k t sl img).2.1)

/-- The reversed slice step only appends nodes to the word program. -/
theorem sliceRevF_ext (wp : WProg) (root s l : ℕ) (ρ : Bool) : ∃ e, (sliceRevF wp root s l ρ).1 = wp ++ e := by
  unfold sliceRevF
  split_ifs
  · exact WProg.ext_trans (WProg.slice_spec wp root s l).1 (push_ext _ _)
  · exact (WProg.slice_spec wp root s l).1

/-- One slice-word step only appends nodes to the word program. -/
theorem sliceWordF_ext (root : ℕ) (q : WProg × ℕ) (x : ℕ × ℕ × Bool × ℕ) :
    ∃ e, (sliceWordF root q x).1 = q.1 ++ e := by
  rw [sliceWordF_eq]
  exact WProg.ext_trans (WProg.ext_trans (sliceRevF_ext _ _ _ _ _) (push_ext _ _)) (push_ext _ _)

/-- The slice-word steps together only append nodes to the word program. -/
theorem foldl_sliceWordF_ext (root : ℕ) : ∀ (sl : List (ℕ × ℕ × Bool × ℕ)) (q : WProg × ℕ),
    ∃ e, (sl.foldl (sliceWordF root) q).1 = q.1 ++ e
  | [], q => ⟨[], by simp⟩
  | x :: sl, q => WProg.ext_trans (sliceWordF_ext root q x) (foldl_sliceWordF_ext root sl _)

/-- The batch base step only appends nodes to the word program. -/
theorem batchBase_ext (wp : WProg) (root t : ℕ) (sl : List (ℕ × ℕ × Bool × ℕ)) (img : Bool) :
    ∃ e, (batchBase wp root t sl img).1 = wp ++ e := by
  unfold batchBase
  split_ifs
  · exact WProg.ext_trans (WProg.slice_spec _ _ _ _).1 (push_ext _ _)
  · exact WProg.ext_trans (push_ext wp .nil) (foldl_sliceWordF_ext root sl _)

/-- The result address of the slice-word steps lies within the extended word program. -/
theorem foldl_sliceWordF_lt (root : ℕ) : ∀ (sl : List (ℕ × ℕ × Bool × ℕ)) (q : WProg × ℕ), q.2 < q.1.length →
    (sl.foldl (sliceWordF root) q).2 < (sl.foldl (sliceWordF root) q).1.length
  | [], _, h => h
  | x :: sl, q, _ => by
      rw [List.foldl_cons]
      refine foldl_sliceWordF_lt root sl _ ?_
      rw [sliceWordF_eq]
      exact WProg.push_lt _ _

/-- The result address of the batch base step lies within the extended word program. -/
theorem batchBase_lt (wp : WProg) (root t : ℕ) (sl : List (ℕ × ℕ × Bool × ℕ)) (img : Bool) :
    (batchBase wp root t sl img).2 < (batchBase wp root t sl img).1.length := by
  unfold batchBase
  split_ifs
  · exact WProg.push_lt _ _
  · exact foldl_sliceWordF_lt root sl _ (WProg.push_lt _ _)

section Eval

variable {V : Type} (ι : B → V → V) (val : ℕ → V)

/-- The word computed by the reversed slice step is `sliceV` of the root word with start `s`,
    length `l` and direction `ρ`. -/
theorem sliceRevF_word (wp : WProg) (root s l : ℕ) (ρ : Bool) (act : ℕ → V → V) :
    WProg.word val act (sliceRevF wp root s l ρ).1 (sliceRevF wp root s l ρ).2 =
      sliceV (WProg.word val act wp root) s l ρ := by
  have hs := (WProg.slice_spec wp root s l).2 val act
  unfold sliceRevF sliceV
  cases ρ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hs
  · simp only [↓reduceIte]
    rw [WProg.word_push_last]
    simp only [WNode.read]
    rw [hs]

/-- The word computed by the slice-word steps. -/
theorem foldl_sliceWordF_word {wp0 : WProg} {root : ℕ} (hroot : root < wp0.length) {fp fpF : List (FnNode B)}
    (hF : ∃ e, fpF = fp ++ e) : ∀ (sl : List (ℕ × ℕ × Bool × ℕ)) (q : WProg × ℕ), (∀ x ∈ sl, x.2.2.2 < fp.length) →
      (∃ e, q.1 = wp0 ++ e) → q.2 < q.1.length →
        WProg.word val (fnEval ι fpF) (sl.foldl (sliceWordF root) q).1 (sl.foldl (sliceWordF root) q).2 =
          WProg.word val (fnEval ι fpF) q.1 q.2 ++ sl.flatMap fun x =>
            (sliceV (WProg.word val (fnEval ι fpF) wp0 root) x.1 x.2.1 x.2.2.1).map
              fun v => endOf (fnEval ι fp x.2.2.2) • v
  | [], q, _, _, _ => by simp
  | x :: sl, q, hsl, hq, hql => by
      have hrq : root < q.1.length := WProg.lt_length_of_ext hq hroot
      have hR := sliceRevF_ext q.1 root x.1 x.2.1 x.2.2.1
      have hql' : q.2 < (sliceRevF q.1 root x.1 x.2.1 x.2.2.1).1.length := WProg.lt_length_of_ext hR hql
      have hstep : WProg.word val (fnEval ι fpF) (sliceWordF root q x).1 (sliceWordF root q x).2 =
          WProg.word val (fnEval ι fpF) q.1 q.2 ++
            (sliceV (WProg.word val (fnEval ι fpF) wp0 root) x.1 x.2.1 x.2.2.1).map
              fun v => endOf (fnEval ι fp x.2.2.2) • v := by
        rw [sliceWordF_eq, WProg.word_push_last]
        simp only [WNode.read]
        rw [WProg.word_push_old val _ _ _ hql', WProg.word_ext val _ hR hql, WProg.word_push_last]
        simp only [WNode.read]
        rw [sliceRevF_word val, WProg.word_ext val _ hq hroot, fnEval_ext ι (hsl x List.mem_cons_self) hF]
        rfl
      rw [List.foldl_cons, foldl_sliceWordF_word hroot hF sl _ (fun y hy => hsl y (List.mem_cons_of_mem _ hy))
        (WProg.ext_trans hq (sliceWordF_ext root q x)) (by rw [sliceWordF_eq]; exact WProg.push_lt _ _), hstep,
        List.flatMap_cons, List.append_assoc]

/-- **The word repeated by a batch.** -/
theorem batchBase_word {wp : WProg} {root : ℕ} (hroot : root < wp.length) {fp fpF : List (FnNode B)}
    (hF : ∃ e, fpF = fp ++ e) (t : ℕ) (ht : t < fp.length) (sl : List (ℕ × ℕ × Bool × ℕ))
    (hsl : ∀ x ∈ sl, x.2.2.2 < fp.length) (img : Bool) :
    WProg.word val (fnEval ι fpF) (batchBase wp root t sl img).1 (batchBase wp root t sl img).2 =
      if img then ((WProg.word val (fnEval ι fpF) wp root).drop
          ((WProg.word val (fnEval ι fpF) wp root).length - (sl.map fun x => x.2.1).sum)).map
            fun v => endOf (fnEval ι fp t) • v
      else sl.flatMap fun x => (sliceV (WProg.word val (fnEval ι fpF) wp root) x.1 x.2.1 x.2.2.1).map
        fun v => endOf (fnEval ι fp x.2.2.2) • v := by
  unfold batchBase
  cases img
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [foldl_sliceWordF_word ι val hroot hF sl _ hsl (push_ext wp .nil) (WProg.push_lt _ _),
      WProg.word_push_last]
    rfl
  · simp only [↓reduceIte]
    rw [WProg.word_push_last]
    simp only [WNode.read]
    have hlenw := WProg.length_word val (fnEval ι fpF) wp root
    rw [(WProg.slice_spec wp root _ _).2 val (fnEval ι fpF), ← hlenw, fnEval_ext ι ht hF,
      List.take_of_length_le (by simp; omega)]
    rfl

end Eval

/-- The facts of one record of the reconstruction: the programs grow, and the current word is in the word program. -/
def RecFactsF (st st' : WProg × ℕ × List (FnNode B)) : Prop :=
  (∃ e, st'.1 = st.1 ++ e) ∧ st'.2.1 < st'.1.length ∧ ∃ e, st'.2.2 = st.2.2 ++ e

/-- The function program produced by the batched geometric step is the power program `fpPow` of the
    input function program at `t` with exponent `k`. -/
theorem batchGeo_fp (st : WProg × ℕ × List (FnNode B)) (k t : ℕ) (sl : List (ℕ × ℕ × Bool × ℕ)) (img : Bool) :
    (batchGeo st k t sl img).2 = fpPow st.2.2 t k :=
  geoWord_fp _ _ _ _ _ _

/-- Invariants of one addressed value reconstruction step. -/
theorem valRecF_facts (st : WProg × ℕ × List (FnNode B)) (hst : st.2.1 < st.1.length) (r : CRecord ℕ) :
    RecFactsF st (valRecF st r) := by
  cases r with
  | iso w ρ f =>
      obtain ⟨h1, h2, -⟩ := valRec_spec (st.1, st.2.1) hst (.iso w ρ f)
      exact ⟨h2, h1, ⟨[], by simp [valRecF]⟩⟩
  | move l s ρ f =>
      obtain ⟨h1, h2, -⟩ := valRec_spec (st.1, st.2.1) hst (.move l s ρ f)
      exact ⟨h2, h1, ⟨[], by simp [valRecF]⟩⟩
  | batch k t sl img =>
      refine ⟨WProg.ext_trans (WProg.ext_trans (batchBase_ext st.1 st.2.1 t sl img) (geoWord_wext _ _ _ _ _ _))
        (push_ext _ _), WProg.push_lt _ _, ?_⟩
      show ∃ e, (batchGeo st k t sl img).2.1 = st.2.2 ++ e
      rw [batchGeo_fp]
      exact fpPow_ext st.2.2 t k

section Eval

variable {V : Type} (ι : B → V → V) (val : ℕ → V)

/-- **The word of one record of the reconstruction is the value it appends**, read in every function program
extending the one it leaves. -/
theorem valRecF_word (st : WProg × ℕ × List (FnNode B)) (hst : st.2.1 < st.1.length) (r : CRecord ℕ)
    (hr : r.AddrsLt st.2.2.length) (fpF : List (FnNode B)) (hF : ∃ e, fpF = (valRecF st r).2.2 ++ e) :
    WProg.word val (fnEval ι fpF) (valRecF st r).1 (valRecF st r).2.1 =
      cexpand (val 0) (WProg.word val (fnEval ι fpF) st.1 st.2.1) (r.map fun f => endOf (fnEval ι fpF f)) := by
  cases r with
  | iso w ρ f =>
      obtain ⟨-, -, h3⟩ := valRec_spec (st.1, st.2.1) hst (.iso w ρ f)
      show WProg.word val (fnEval ι fpF) (valRec (st.1, st.2.1) (.iso w ρ f)).1
        (valRec (st.1, st.2.1) (.iso w ρ f)).2 = _
      rw [h3 val (fnEval ι fpF), valPart_eq]
      rfl
  | move l s ρ f =>
      obtain ⟨-, -, h3⟩ := valRec_spec (st.1, st.2.1) hst (.move l s ρ f)
      show WProg.word val (fnEval ι fpF) (valRec (st.1, st.2.1) (.move l s ρ f)).1
        (valRec (st.1, st.2.1) (.move l s ρ f)).2 = _
      rw [h3 val (fnEval ι fpF), valPart_eq]
      rfl
  | batch k t sl img =>
      obtain ⟨ht, hsl⟩ := hr
      have hbe := batchBase_ext st.1 st.2.1 t sl img
      have hG := geoWord_inv ι val (wp := (batchBase st.1 st.2.1 t sl img).1) ht
        (batchBase_lt st.1 st.2.1 t sl img) k !img
      have hF' : ∃ e, fpF = (batchGeo st k t sl img).2.1 ++ e := hF
      have hFst : ∃ e, fpF = st.2.2 ++ e := ext_trans hG.fext hF'
      have hwe : ∃ e, (batchGeo st k t sl img).1.1 = st.1 ++ e := WProg.ext_trans hbe hG.wext
      show WProg.word val (fnEval ι fpF) (WProg.push (batchGeo st k t sl img).1.1
          (.cat st.2.1 (batchGeo st k t sl img).1.2)).1
        (WProg.push (batchGeo st k t sl img).1.1 (.cat st.2.1 (batchGeo st k t sl img).1.2)).2 = _
      rw [WProg.word_push_last]
      simp only [WNode.read]
      rw [WProg.word_ext val _ hwe hst]
      have hW := hG.word fpF hF'
      simp only [batchGeo] at hW ⊢
      rw [hW, batchBase_word ι val hst hFst t ht sl hsl img]
      simp only [cexpand, CRecord.map, valPartC, batchPart, fnEval_ext ι ht hFst]
      congr 1
      cases img
      · simp only [Bool.not_false, geoV, ↓reduceIte, Bool.false_eq_true, List.flatMap_map, List.map_flatMap,
          List.map_map, Function.comp_def]
        refine List.flatMap_congr fun j _ => List.flatMap_congr fun x hx => List.map_congr_left fun v _ => ?_
        rw [fnEval_ext ι (hsl x hx) hFst, mul_smul]
      · simp only [Bool.not_true, geoV, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
        refine List.flatMap_congr fun j _ => List.map_congr_left fun v _ => ?_
        simp only [smul_smul, ← pow_succ]

end Eval

/-- **The reconstruction keeps its facts along the records.** -/
theorem foldl_valRecF_facts : ∀ (rs : List (CRecord ℕ)) (st : WProg × ℕ × List (FnNode B)), st.2.1 < st.1.length →
    RecFactsF st (rs.foldl valRecF st)
  | [], _, h => ⟨⟨[], by simp⟩, h, ⟨[], by simp⟩⟩
  | r :: rs, st, h => by
      obtain ⟨h1, h2, h3⟩ := valRecF_facts st h r
      obtain ⟨h4, h5, h6⟩ := foldl_valRecF_facts rs (valRecF st r) h2
      exact ⟨WProg.ext_trans h1 h4, h5, ext_trans h3 h6⟩

section Eval

variable {V : Type} (ι : B → V → V) (val : ℕ → V)

/-- **The word of the reconstruction is the values appended by the records.** -/
theorem foldl_valRecF_word : ∀ (rs : List (CRecord ℕ)) (st : WProg × ℕ × List (FnNode B)), st.2.1 < st.1.length →
    (∀ r ∈ rs, r.AddrsLt st.2.2.length) → ∀ fpF : List (FnNode B), (∃ e, fpF = (rs.foldl valRecF st).2.2 ++ e) →
      WProg.word val (fnEval ι fpF) (rs.foldl valRecF st).1 (rs.foldl valRecF st).2.1 =
        (rs.map (CRecord.map fun f => endOf (fnEval ι fpF f))).foldl (cexpand (val 0))
          (WProg.word val (fnEval ι fpF) st.1 st.2.1)
  | [], _, _, _, _, _ => rfl
  | r :: rs, st, h, hrs, fpF, hF => by
      obtain ⟨-, h2, h3⟩ := valRecF_facts st h r
      have hrs' : ∀ r' ∈ rs, r'.AddrsLt (valRecF st r).2.2.length := fun r' hr' =>
        (hrs r' (List.mem_cons_of_mem _ hr')).mono (le_length_of_ext h3)
      rw [List.foldl_cons, foldl_valRecF_word rs _ h2 hrs' fpF hF, List.map_cons, List.foldl_cons]
      congr 1
      exact valRecF_word ι val st h r (hrs r List.mem_cons_self) fpF
        (ext_trans (foldl_valRecF_facts rs (valRecF st r) h2).2.2 hF)

end Eval

/-! ## The value word from the run steps -/

/-- **The records and the function program of the reduction of a system by run steps on addresses.** -/
def runRecordsF (S : System B) : List (CRecord ℕ) × List (FnNode B) :=
  (rreduceF (fuelF (initSys S)) (initSys S) (initFp S)).getD ([], initFp S)

/-- **The value word from the run steps** (operation 2 by run steps): a word program, its root, and the function
program read by its application nodes. -/
def valueWordF (S : System B) : WProg × ℕ × List (FnNode B) :=
  (runRecordsF S).1.foldl valRecF ([.nil], 0, (runRecordsF S).2)

/-- The root address of the value word program lies in the program. -/
theorem valueWordF_root (S : System B) : (valueWordF S).2.1 < (valueWordF S).1.length :=
  (foldl_valRecF_facts _ _ (by simp)).2.1

/-- **The value word from the run steps is the value word of operation 2**, for all functions and values. -/
theorem valueWordF_word {S : System B} (hS : S.WF) {V : Type} (ι : B → V → V) (val : ℕ → V) :
    WProg.word val (fnEval ι (valueWordF S).2.2) (valueWordF S).1 (valueWordF S).2.1 =
      WProg.word val (fnEval ι (valueWord S).2.2) (valueWord S).1 (valueWord S).2.1 := by
  obtain ⟨⟨rs, fpR⟩, hred⟩ := rreduceF_complete (B := B) hS.initSys (fnAll_initSys S)
  have hrr : runRecordsF S = (rs, fpR) := by unfold runRecordsF; rw [hred]; rfl
  obtain ⟨-, haddrs, hCRR⟩ := rreduceF_sound ι _ _ _ rs fpR hS.initSys (fnAll_initSys S) hred
  obtain ⟨crs, hc⟩ := exists_cruns (hS.initSys.fnView (ι := ι) (fp := initFp S))
  rw [valueWord_expand ι hS val hc, ← crruns_expand (val 0) hCRR (hS.initSys.fnView) hc]
  unfold valueWordF
  rw [hrr]
  have hfacts := foldl_valRecF_facts rs ([.nil], 0, fpR) (by simp)
  rw [foldl_valRecF_word ι val rs ([.nil], 0, fpR) (by simp) haddrs _ ⟨[], by simp⟩]
  have h0 : WProg.word val (fnEval ι (rs.foldl valRecF ([.nil], 0, fpR)).2.2) [WNode.nil] 0 = [] := rfl
  simp only at h0 ⊢
  rw [h0]
  congr 1
  exact List.map_congr_left fun r hr => CRecord.map_ext ι (haddrs r hr) hfacts.2.2

end SymPlGH.Algorithm.Bands
