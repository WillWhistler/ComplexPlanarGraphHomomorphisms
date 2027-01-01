module

public import SymPlGH.Algorithm.Bands.IdsRun

/-!
# The reduction of a marked system

Section 14, operation 1 of the interval calculation: for the identifiers of
the orbits only the marks of the bands matter, and a reduced band is marked when either band it is composed of is. So
the reduction runs on the marked system itself (`mstep`), its records (`MRecord`) carrying the mark of an isolated
interval in place of a function address. It is the reduction of the band codes read through the marks
(`step_markView`, `runs_markView`), so the identifier word and the number of unmarked orbits are the expansion of the
records of every run of the marked reduction (`idWord_ids_of_mruns`, `unmarkedCount_of_mruns`). The records include
repeated blocks (`MRecord.batch`), written by the batched reduction for whole turns.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- **A record of the marked reduction**: an isolated final interval with its mark, a deleted final interval read from
a slice, or `k` repetitions of a block read from slices. -/
inductive MRecord where
  | iso (w : ℕ) (rev : Bool) (mark : Bool)
  | move (l s : ℕ) (rev : Bool)
  | batch (k : ℕ) (slices : List (ℕ × ℕ × Bool))

namespace System

/-- The mark of a band (unmarked off the table). -/
def markOf (S : System Bool) (i : ℕ) : Bool := (S.fnOf i).getD false

end System

/-- **One reduction of a marked system**, as `step` with the composite of two bands marked when either is. -/
def mstep (S : System Bool) : Option (System Bool × MRecord) :=
  match S.src.getLast?, S.img.getLast? with
  | some a, some b =>
      if a = b then
        some ((S.bands, S.src.dropLast, S.img.dropLast), .iso (S.lenOf a) (S.revOf a) (S.markOf a))
      else if S.lenOf b < S.lenOf a then
        some ((((S.bands.set a (S.lenOf a - S.lenOf b, S.revOf a, S.markOf a)).set b
            (S.lenOf b, S.revOf a ^^ S.revOf b, S.markOf b || S.markOf a)), S.src,
            if S.revOf a then insertBefore a b S.img.dropLast else insertAfter a b S.img.dropLast),
          .move (S.lenOf b) (S.srcStart b) (S.revOf b))
      else if S.lenOf a < S.lenOf b then
        some ((((S.bands.set b (S.lenOf b - S.lenOf a, S.revOf b, S.markOf b)).set a
            (S.lenOf a, S.revOf a ^^ S.revOf b, S.markOf b || S.markOf a)),
            (if S.revOf b then insertBefore b a S.src.dropLast else insertAfter b a S.src.dropLast), S.img),
          .move (S.lenOf a) (S.srcStart b + if S.revOf b then 0 else S.lenOf b - S.lenOf a) (S.revOf b))
      else
        some (((S.bands.set b (S.lenOf a, S.revOf a ^^ S.revOf b, S.markOf b || S.markOf a)), S.src.dropLast,
            replaceFirst a b S.img.dropLast),
          .move (S.lenOf a) (S.srcStart b) (S.revOf b))
  | _, _ => none

/-- A record of the band codes read through the marks. -/
def toMRec (mark : ℕ → Bool) : Record → MRecord
  | .iso w ρ f => .iso w ρ (mark f)
  | .move l s ρ _ => .move l s ρ

/-- **The marked system of band codes**: every code replaced by the mark of its function. -/
def markView (S : System ℕ) (fp : List (FnNode Bool)) : System Bool :=
  (S.bands.map fun b => (b.1, b.2.1, fpMark fp b.2.2), S.src, S.img)

/-- Every band has a function address in the program. -/
def FnAll {B : Type} (S : System ℕ) (fp : List (FnNode B)) : Prop := ∀ b ∈ S.bands, b.2.2 < fp.length

namespace System

variable {S : System ℕ} {fp : List (FnNode Bool)}

/-- The mark view keeps band lengths. -/
theorem lenOf_markView (i : ℕ) : (markView S fp).lenOf i = S.lenOf i := by
  change ((S.bands.map fun b => (b.1, b.2.1, fpMark fp b.2.2))[i]?.map Prod.fst).getD 0 =
    (S.bands[i]?.map Prod.fst).getD 0
  rw [List.getElem?_map]
  cases S.bands[i]? <;> rfl

/-- The mark view keeps the reversal flags. -/
theorem revOf_markView (i : ℕ) : (markView S fp).revOf i = S.revOf i := by
  change ((S.bands.map fun b => (b.1, b.2.1, fpMark fp b.2.2))[i]?.map fun b => b.2.1).getD false =
    (S.bands[i]?.map fun b => b.2.1).getD false
  rw [List.getElem?_map]
  cases S.bands[i]? <;> rfl

/-- The mark view keeps the source starts. -/
theorem srcStart_markView (i : ℕ) : (markView S fp).srcStart i = S.srcStart i := by
  unfold srcStart
  rw [show (markView S fp).lenOf = S.lenOf from funext lenOf_markView]
  rfl

/-- The mark of band `i` in the mark view is the mark of its function address. -/
theorem markOf_markView {i : ℕ} (hi : i < S.bands.length) : (markView S fp).markOf i = fpMark fp (S.fnAt i) := by
  change ((S.bands.map fun b => (b.1, b.2.1, fpMark fp b.2.2))[i]?.map fun b => b.2.2).getD false =
    fpMark fp ((S.bands[i]?.map fun b => b.2.2).getD 0)
  rw [List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

/-- The mark view of a well-formed system is well formed. -/
theorem WF.markView (hS : S.WF) : (Bands.markView S fp).WF :=
  ⟨hS.nodup, hS.perm, fun i hi => by rw [lenOf_markView]; exact hS.pos i hi⟩

end System

/-- Setting one entry of a list of bands to a band with small function address keeps all function
    addresses small. -/
theorem forall_set {L : List (Band ℕ)} {n : ℕ} (h : ∀ b ∈ L, b.2.2 < n) {k : ℕ} {v : Band ℕ} (hv : v.2.2 < n) :
    ∀ b ∈ L.set k v, b.2.2 < n := by
  intro b hb
  rcases List.mem_or_eq_of_mem_set hb with hb | rfl
  · exact h b hb
  · exact hv

/-- The mark of a new composition node is the disjunction of the marks of its two arguments. -/
theorem fpMark_comp (fp : List (FnNode Bool)) (a c : ℕ) :
    fpMark (fp ++ [.comp a c]) fp.length = (fpMark fp c || fpMark fp a) := by
  unfold fpMark
  rw [fnEval_push_comp, Function.comp_apply, fnEval_or, fnEval_or]
  simp

/-- **The marked reduction of the marked system of band codes is the reduction of the codes, read through the
marks.** -/
theorem step_markView {S : System ℕ} {fp : List (FnNode Bool)} (hS : S.WF) (hfn : FnAll S fp) :
    mstep (markView S fp) = (step S fp).map fun x => (markView x.1 x.2.1, toMRec (fpMark x.2.1) x.2.2) := by
  have hlen : (markView S fp).lenOf = S.lenOf := funext System.lenOf_markView
  have hrev : (markView S fp).revOf = S.revOf := funext System.revOf_markView
  have hst : (markView S fp).srcStart = S.srcStart := funext System.srcStart_markView
  unfold mstep step
  rw [show (markView S fp).src = S.src from rfl, show (markView S fp).img = S.img from rfl, hlen, hrev, hst]
  cases ha : S.src.getLast? with
  | none => rfl
  | some a =>
    cases hb : S.img.getLast? with
    | none => rfl
    | some b =>
      have haS : a ∈ S.src := List.mem_of_getLast? ha
      have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
      have hal : a < S.bands.length := System.lt_length_of_lenOf_pos S (hS.pos a haS)
      have hbl : b < S.bands.length := System.lt_length_of_lenOf_pos S (hS.pos b hbS)
      have hma := System.markOf_markView (fp := fp) hal
      have hmb := System.markOf_markView (fp := fp) hbl
      have hfa : S.fnAt a < fp.length := by
        unfold System.fnAt System.fnOf
        rw [List.getElem?_eq_getElem hal, Option.map_some, Option.getD_some]
        exact hfn _ (List.getElem_mem hal)
      have hfb : S.fnAt b < fp.length := by
        unfold System.fnAt System.fnOf
        rw [List.getElem?_eq_getElem hbl, Option.map_some, Option.getD_some]
        exact hfn _ (List.getElem_mem hbl)
      have e1 : ∀ e : List (FnNode Bool), S.bands.map (fun x => (x.1, x.2.1, fpMark (fp ++ e) x.2.2)) =
          S.bands.map (fun x => (x.1, x.2.1, fpMark fp x.2.2)) := fun e =>
        List.map_congr_left fun x hx => by
          simp only [Prod.mk.injEq, true_and]
          unfold fpMark
          rw [fnEval_append _ _ _ (hfn x hx)]
      have hA : fpMark (fp ++ [FnNode.comp (S.fnAt a) (S.fnAt b)]) (S.fnAt a) = fpMark fp (S.fnAt a) := by
        unfold fpMark
        rw [fnEval_append _ _ _ hfa]
      have hB : fpMark (fp ++ [FnNode.comp (S.fnAt a) (S.fnAt b)]) (S.fnAt b) = fpMark fp (S.fnAt b) := by
        unfold fpMark
        rw [fnEval_append _ _ _ hfb]
      simp only
      rw [hma, hmb]
      by_cases hab : a = b
      · rw [ite_eq_left hab, ite_eq_left hab]
        rfl
      · rw [ite_eq_right hab, ite_eq_right hab]
        by_cases h1 : S.lenOf b < S.lenOf a
        · rw [ite_eq_left h1, ite_eq_left h1, Option.map_some]
          simp only [markView, System.bands, System.src, System.img, List.map_set, e1, hA, fpMark_comp, toMRec]
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : S.lenOf a < S.lenOf b
          · rw [ite_eq_left h2, ite_eq_left h2, Option.map_some]
            simp only [markView, System.bands, System.src, System.img, List.map_set, e1, hB, fpMark_comp, toMRec]
          · rw [ite_eq_right h2, ite_eq_right h2, Option.map_some]
            simp only [markView, System.bands, System.src, System.img, List.map_set, e1, fpMark_comp, toMRec]

/-- The function address of a source band of a well-formed system lies within the function program. -/
theorem fnAt_lt {S : System ℕ} {fp : List (FnNode Bool)} (hS : S.WF) (hfn : FnAll S fp) {i : ℕ} (hi : i ∈ S.src) :
    S.fnAt i < fp.length := by
  have hil : i < S.bands.length := System.lt_length_of_lenOf_pos S (hS.pos i hi)
  unfold System.fnAt System.fnOf
  rw [List.getElem?_eq_getElem hil, Option.map_some, Option.getD_some]
  exact hfn _ (List.getElem_mem hil)

/-- The steps keep every function address in the program, and an isolated interval records an address there. -/
theorem fnAll_step {S S' : System ℕ} {fp fp' : List (FnNode Bool)} {r : Record} (hS : S.WF) (hfn : FnAll S fp)
    (h : step S fp = some (S', fp', r)) :
    FnAll S' fp' ∧ ∃ e, fp' = fp ++ e ∧ ∀ w ρ f, r = .iso w ρ f → f < fp'.length := by
  unfold step at h
  split at h
  · rename_i a b ha hb
    have haS : a ∈ S.src := List.mem_of_getLast? ha
    have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
    have hfa := fnAt_lt hS hfn haS
    have hfb := fnAt_lt hS hfn hbS
    have hmono : ∀ x ∈ S.bands, x.2.2 < (fp ++ [FnNode.comp (S.fnAt a) (S.fnAt b)]).length := fun x hx => by
      have := hfn x hx
      simp only [List.length_append, List.length_singleton]
      omega
    have hlt : ∀ m, m < fp.length + 1 → m < (fp ++ [FnNode.comp (S.fnAt a) (S.fnAt b)]).length := fun m hm => by
      simpa using hm
    by_cases h0 : a = b
    · rw [ite_eq_left h0] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hfn, [], by simp, fun w ρ f hr => by cases hr; exact hfa⟩
    · rw [ite_eq_right h0] at h
      by_cases h1 : S.lenOf b < S.lenOf a
      · rw [ite_eq_left h1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨fun x hx => forall_set (forall_set hmono (hlt (S.fnAt a) (by omega))) (hlt fp.length (by omega)) x hx,
          _, rfl, fun w ρ f hr => by cases hr⟩
      · rw [ite_eq_right h1] at h
        by_cases h2 : S.lenOf a < S.lenOf b
        · rw [ite_eq_left h2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun x hx => forall_set (forall_set hmono (hlt (S.fnAt b) (by omega))) (hlt fp.length (by omega)) x hx,
            _, rfl, fun w ρ f hr => by cases hr⟩
        · rw [ite_eq_right h2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun x hx => forall_set hmono (hlt fp.length (by omega)) x hx, _, rfl, fun w ρ f hr => by cases hr⟩
  · exact absurd h (by simp)

/-- A step of the band algorithm on a well-formed system with valid function addresses gives a
    well-formed system. -/
theorem step_wf {S S' : System ℕ} {fp fp' : List (FnNode Bool)} {r : Record} (hS : S.WF) (hfn : FnAll S fp)
    (h : step S fp = some (S', fp', r)) : S'.WF := by
  have hne : S.src ≠ [] := fun he => by rw [System.step_nil he] at h; exact absurd h (by simp)
  obtain ⟨S'', fp'', r', h', hcase⟩ := System.step_cases hS (fun i hi => fnAt_lt hS hfn hi) hne
  rw [h] at h'
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl, rfl⟩ := h'
  rcases hcase with ⟨w, ρ, f, -, -, -, hiso⟩ | ⟨l, s, ρ, f, -, hsp⟩
  · exact hiso.wf
  · exact hsp.wf

/-! ## Runs of the marked reduction -/

/-- **A run of the marked reduction**: from a marked system, the records, newest first. -/
inductive MRuns : System Bool → List MRecord → Prop
  | done (S : System Bool) : S.src = [] → MRuns S []
  | step (S S' : System Bool) (r : MRecord) (rs : List MRecord) : mstep S = some (S', r) → MRuns S' rs →
      MRuns S (rs ++ [r])

/-- The marked step does nothing on a system with empty source line. -/
theorem mstep_nil {S : System Bool} (h : S.src = []) : mstep S = none := by
  unfold mstep
  rw [h]
  rfl

/-- **The run of the marked reduction is unique.** -/
theorem MRuns.unique {S : System Bool} {rs : List MRecord} (h : MRuns S rs) : ∀ {rs'}, MRuns S rs' → rs = rs' := by
  induction h with
  | done S hS =>
      intro rs' h'
      cases h' with
      | done => rfl
      | step _ S' r rs hst _ => rw [mstep_nil hS] at hst; exact absurd hst (by simp)
  | step S S' r rs hst _ ih =>
      intro rs' h'
      cases h' with
      | done _ hS => rw [mstep_nil hS] at hst; exact absurd hst (by simp)
      | step _ S'' r' rs' hst' hrun' =>
          rw [hst] at hst'
          simp only [Option.some.injEq, Prod.mk.injEq] at hst'
          obtain ⟨rfl, rfl⟩ := hst'
          rw [ih hrun']

/-- **The run of the band codes, read through the marks, is the run of the marked reduction.** -/
theorem runs_markView {S : System ℕ} {fp : List (FnNode Bool)} {rs : List Record} {fpf : List (FnNode Bool)}
    (h : Runs S fp rs fpf) (hS : S.WF) (hfn : FnAll S fp) : MRuns (markView S fp) (rs.map (toMRec (fpMark fpf))) := by
  induction h with
  | done S fp hnil => exact MRuns.done _ hnil
  | step S S' fp fp' r rs fpf hst hrun ih =>
      obtain ⟨hfn', -, -, hiso⟩ := fnAll_step hS hfn hst
      have hrec : toMRec (fpMark fpf) r = toMRec (fpMark fp') r := by
        obtain ⟨e, rfl⟩ := Runs.ext hrun
        cases hr : r with
        | iso w ρ f =>
            simp only [toMRec, MRecord.iso.injEq, true_and]
            unfold fpMark
            rw [fnEval_append _ _ _ (hiso w ρ f hr)]
        | move l s ρ f => rfl
      rw [List.map_append, List.map_singleton, hrec]
      refine MRuns.step _ _ _ _ ?_ (ih (step_wf hS hfn hst) hfn')
      rw [step_markView hS hfn, hst]
      rfl

/-- The mark view of the initial addressed system is the original system. -/
theorem markView_init (S : System Bool) : markView (initSys S) (initFp S) = S := by
  unfold markView initSys
  simp only [System.bands, System.src, System.img]
  refine Prod.ext ?_ rfl
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_mapIdx]
  unfold fpMark
  rw [System.fnEval_initFp _ h2]
  simp

/-- Every band of the initial system has an address in the initial function program. -/
theorem fnAll_init (S : System Bool) : FnAll (initSys S) (initFp S) := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  simp only [initSys, initFp, System.bands, List.getElem_mapIdx, List.length_map]
  simpa [initSys, System.bands] using hi

/-! ## The expansion of the records -/

/-- The slice `(s, l, ρ)` of a word: `l` entries from `s`, reversed when `ρ`. -/
def sliceOf (u : List ℕ) (sl : ℕ × ℕ × Bool) : List ℕ :=
  if sl.2.2 then ((u.drop sl.1).take sl.2.1).reverse else (u.drop sl.1).take sl.2.1

/-- **The word appended by a record of the marked reduction** to a word `u`, with `c` identifiers used. -/
def mrecPart (c : ℕ) (u : List ℕ) : MRecord → List ℕ
  | .iso w ρ m => if m then List.replicate w 0 else isoIds c w ρ
  | .move l s ρ => sliceOf u (s, l, ρ)
  | .batch k sl => (List.replicate k (sl.flatMap (sliceOf u))).flatten

/-- The identifiers used after a record. -/
def mrecCount (c : ℕ) : MRecord → ℕ
  | .iso w ρ m => if m then c else c + isoCount w ρ
  | _ => c

/-- **One record of the expansion**: the word extended, the identifiers counted. -/
def mexpand (st : List ℕ × ℕ) (r : MRecord) : List ℕ × ℕ := (st.1 ++ mrecPart st.2 st.1 r, mrecCount st.2 r)

/-- Folding the identifier records over a list of records computes the expected identifier lists. -/
theorem foldl_idRec_expand (mark : ℕ → Bool) : ∀ (rs : List Record) (st : IdState), st.2.1 < st.1.length →
    (WProg.ids (rs.foldl (idRec mark) st).1 (rs.foldl (idRec mark) st).2.1, (rs.foldl (idRec mark) st).2.2) =
      (rs.map (toMRec mark)).foldl mexpand (WProg.ids st.1 st.2.1, st.2.2)
  | [], _, _ => rfl
  | r :: rs, st, hst => by
      obtain ⟨h1, -, h3, h4⟩ := idRec_spec mark st hst r
      rw [List.foldl_cons, List.map_cons, List.foldl_cons, foldl_idRec_expand mark rs _ h1, h3, h4]
      congr 1
      unfold mexpand
      cases r <;> rfl

/-- **The identifier word and the number of unmarked orbits are the expansion of the records of the marked
reduction.** -/
theorem idWord_of_mruns {S : System Bool} (hS : S.WF) {mrs : List MRecord} (h : MRuns S mrs) :
    (WProg.ids (idWord S).1 (idWord S).2, unmarkedCount S) = mrs.foldl mexpand ([], 0) := by
  have hrun := runs_reduce hS
  have hm := runs_markView hrun hS.initSys (fnAll_init S)
  rw [markView_init] at hm
  rw [h.unique hm]
  have hcount : (idState S).2.2 = unmarkedCount S :=
    (foldl_idRec_count _ (reduce S).1 ([.nil], 0, 0) (by simp)).1
  have hex := foldl_idRec_expand (fpMark (reduce S).2) (reduce S).1 ([.nil], 0, 0) (by simp)
  have h0 : WProg.ids [WNode.nil] 0 = [] := by
    unfold WProg.ids WProg.word WProg.wordsFrom
    simp [WProg.wordsFrom, WNode.read]
  rw [h0] at hex
  rw [← hex, ← hcount]
  rfl


/-! ## Lists, sizes and runs -/

/-- The part of a list after the first occurrence of an element. -/
def afterOf (l : List ℕ) (a : ℕ) : List ℕ := l.drop (l.idxOf a + 1)

/-- A list containing `a` splits as the part before the first `a`, then `a`, then the part after
    it. -/
theorem eq_take_idxOf {l : List ℕ} {a : ℕ} (ha : a ∈ l) : l = l.take (l.idxOf a) ++ a :: afterOf l a := by
  have hlt := List.idxOf_lt_length_iff.mpr ha
  conv_lhs => rw [← List.take_append_drop (l.idxOf a) l]
  rw [List.drop_eq_getElem_cons hlt, List.getElem_idxOf hlt]
  rfl

/-- The last element of `P ++ a :: C`, when different from `a`, lies after `a`. -/
theorem mem_after_of_getLast {P C : List ℕ} {a b : ℕ} (h : (P ++ a :: C).getLast? = some b) (hab : a ≠ b) :
    b ∈ C := by
  obtain rfl | ⟨C', x, rfl⟩ := List.eq_nil_or_concat C
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    exact absurd h hab
  · rw [List.concat_eq_append] at h ⊢
    rw [show P ++ a :: (C' ++ [x]) = (P ++ a :: C') ++ [x] by simp, List.getLast?_concat] at h
    simp only [Option.some.injEq] at h
    subst h
    simp

/-- Each member of a list of naturals is at most the list sum. -/
theorem le_sum_of_mem' {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons y l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h
        omega

/-- In a well-formed system, the last band of the source line ends at the size of the system: its
    source start plus its length is the size. -/
theorem srcStart_last_gen {B : Type} {S : System B} (hS : S.WF) {a : ℕ} (h : S.src.getLast? = some a) :
    S.srcStart a + S.lenOf a = S.size := by
  have e := eq_dropLast_append h
  have ha : a ∉ S.src.dropLast := by
    have := hS.nodup
    rw [e] at this
    exact fun hm => (List.nodup_append.mp this).2.2 a hm a (List.mem_singleton_self a) rfl
  unfold System.srcStart System.size
  rw [e, startOn_mid S.lenOf [] ha, List.map_append, List.sum_append]
  simp

/-- The marked step preserves well-formedness. -/
theorem mstep_wf {S S' : System Bool} {r : MRecord} (hS : S.WF) (h : mstep S = some (S', r)) : S'.WF := by
  have e := step_markView hS.initSys (fnAll_init S)
  rw [markView_init] at e
  rw [e] at h
  cases hst : step (initSys S) (initFp S) with
  | none => rw [hst] at h; exact absurd h (by simp)
  | some x =>
      obtain ⟨S'', fp'', r''⟩ := x
      rw [hst] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact (step_wf hS.initSys (fnAll_init S) hst).markView

/-- Every well-formed marked system has a complete run sequence. -/
theorem exists_mruns {S : System Bool} (hS : S.WF) : ∃ mrs, MRuns S mrs := by
  have hm := runs_markView (runs_reduce hS) hS.initSys (fnAll_init S)
  rw [markView_init] at hm
  exact ⟨_, hm⟩

/-- The word of a run has the size of its system. -/
theorem length_expand {S : System Bool} (hS : S.WF) {mrs : List MRecord} (h : MRuns S mrs) :
    (mrs.foldl mexpand ([], 0)).1.length = S.size := by
  rw [← idWord_of_mruns hS h]
  exact (idWord_spec hS).1

end SymPlGH.Algorithm.Bands
