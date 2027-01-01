module

public import SymPlGH.Algorithm.Bands.Runs

/-!
# The laws of the run steps

Section 14, the binary lengths of the interval calculation: a run step is a
sequence of steps of the marked reduction whose records expand as the records of the run step (`rstep_rel`): the whole
turns of a winner keeping its order expand as their repeated block (`foldl_turns`, `foldl_turnRecsI`), the other
records are those of the steps. So the records of a run of run steps expand to the identifier word and the number of
unmarked orbits (`rruns_expand`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- Steps of the marked reduction preserve well-formedness. -/
theorem MSteps.wf {S S' : System Bool} {R : List MRecord} (h : MSteps S R S') (hS : S.WF) : S'.WF := by
  induction h with
  | refl => exact hS
  | step S S₁ S₂ r rs h1 _ ih => exact ih (mstep_wf hS h1)

/-- **A step and its records relate to the marked reduction**: steps of the marked reduction reach the same system,
and their records expand as the given records after every run from it. -/
def RunRel (S S' : System Bool) (R : List MRecord) : Prop :=
  ∃ R', MSteps S R' S' ∧ ∀ mrs', MRuns S' mrs' →
    R'.foldl mexpand (mrs'.foldl mexpand ([], 0)) = R.foldl mexpand (mrs'.foldl mexpand ([], 0))

/-- Marked steps satisfy the run relation. -/
theorem RunRel.of_steps {S S' : System Bool} {R : List MRecord} (h : MSteps S R S') : RunRel S S' R :=
  ⟨R, h, fun _ _ => rfl⟩

/-- **A source run of a band keeping its order.** -/
theorem srcRunPos_rel {S : System Bool} (hS : S.WF) {a b : ℕ} (ha : S.src.getLast? = some a)
    (hb : S.img.getLast? = some b) (hab : a ≠ b) (hra : S.revOf a = false) :
    RunRel S (srcRunPos S a).1 (srcRunPos S a).2 := by
  have haS : a ∈ S.src := List.mem_of_getLast? ha
  have hapos := hS.pos a haS
  have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
  have himg := eq_take_idxOf (hS.mem_img.mpr haS)
  have hbC : b ∈ afterOf S.img a := by
    have h := hb
    rw [himg] at h
    exact mem_after_of_getLast h hab
  have hsm : 0 < sufLen S S.img a := by
    unfold sufLen
    have := le_sum_of_mem' (List.mem_map_of_mem (f := S.lenOf) hbC)
    have := hS.pos b hbS
    omega
  have hk : batchK (sufLen S S.img a) (S.lenOf a) * sufLen S S.img a < S.lenOf a :=
    (batchK_spec hsm).resolve_right (by omega)
  have hL : 0 < posLen S S.img a := by unfold posLen; omega
  obtain ⟨hsplit, hsum, -⟩ := trailSplit_spec S.lenOf hL (afterOf S.img a)
  have hsplit' : afterOf S.img a = (posSplit S S.img a).1 ++ (posSplit S S.img a).2 := hsplit
  have hsum' : ((posSplit S S.img a).2.map S.lenOf).sum < posLen S S.img a := hsum
  have hsteps1 := msteps_turns hS ha hra himg _ hk
  have hnd : (S.img.take (S.img.idxOf a) ++ a :: ((posSplit S S.img a).1 ++ (posSplit S S.img a).2)).Nodup := by
    rw [← hsplit', ← himg]
    exact hS.img_nodup
  have hmem : ∀ x, x ∈ S.img.take (S.img.idxOf a) ++ a :: ((posSplit S S.img a).1 ++ (posSplit S S.img a).2) ↔
      x ∈ S.src := fun x => by
    rw [← hsplit', ← himg]
    exact hS.mem_img
  have hsteps2 := msteps_turn hS ha (P := S.img.take (S.img.idxOf a)) (posSplit S S.img a).2 (posSplit S S.img a).1
    (posLen S S.img a) (fun i => decide (0 < batchK (sufLen S S.img a) (S.lenOf a)) &&
      decide (i ∈ afterOf S.img a)) hnd hmem hsum'
  have e : turnSys S a (posLen S S.img a) (fun i => decide (0 < batchK (sufLen S S.img a) (S.lenOf a)) &&
      decide (i ∈ afterOf S.img a)) S.img =
      turnSys S a (posLen S S.img a) (fun i => decide (0 < batchK (sufLen S S.img a) (S.lenOf a)) &&
        decide (i ∈ afterOf S.img a))
        (S.img.take (S.img.idxOf a) ++ a :: ((posSplit S S.img a).1 ++ (posSplit S S.img a).2)) := by
    rw [← hsplit', ← himg]
  have hs1 : MSteps S ((List.replicate (batchK (sufLen S S.img a) (S.lenOf a))
      ((afterOf S.img a).map (turnRec S))).flatten)
      (turnSys S a (posLen S S.img a) (fun i => decide (0 < batchK (sufLen S S.img a) (S.lenOf a)) &&
        decide (i ∈ afterOf S.img a))
        (S.img.take (S.img.idxOf a) ++ a :: ((posSplit S S.img a).1 ++ (posSplit S S.img a).2))) := by
    rw [← e]
    exact hsteps1
  refine ⟨_, hs1.trans hsteps2, fun mrs' hm => ?_⟩
  -- the system after the whole turns has a run
  have hSb := hs1.wf hS
  have hmb := MRuns.of_steps hsteps2 hm
  have hlen := length_expand hSb hmb
  rw [List.foldl_append] at hlen
  show List.foldl mexpand (List.foldl mexpand ([], 0) mrs') ((posSplit S S.img a).2.map (turnRec S) ++
      (List.replicate (batchK (sufLen S S.img a) (S.lenOf a)) ((afterOf S.img a).map (turnRec S))).flatten) =
    List.foldl mexpand (List.foldl mexpand ([], 0) mrs') ((posSplit S S.img a).2.map (turnRec S) ++
      if 0 < batchK (sufLen S S.img a) (S.lenOf a) then
        [MRecord.batch (batchK (sufLen S S.img a) (S.lenOf a))
          ((afterOf S.img a).map fun c => (S.srcStart c, S.lenOf c, S.revOf c))] else [])
  rw [List.foldl_append, List.foldl_append]
  generalize List.foldl mexpand (List.foldl mexpand ([], 0) mrs') ((posSplit S S.img a).2.map (turnRec S)) = W1
    at hlen ⊢
  obtain ⟨W, c⟩ := W1
  simp only at hlen
  by_cases hk0 : 0 < batchK (sufLen S S.img a) (S.lenOf a)
  · rw [ite_eq_left hk0, turnRecs_eq, ← List.append_nil W, foldl_turns W c _ _ _ [], List.append_nil]
    · rfl
    · intro x hx
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx
      have hcS : c' ∈ S.src := hS.mem_img.mp (by rw [himg]; simp [hc'])
      have hca : c' ≠ a := by
        intro e
        subst e
        have hnd := hS.img_nodup
        rw [himg] at hnd
        exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 hc'
      have h1 := srcStart_add_le_last hS ha hcS hca
      have h2 := srcStart_last_gen hS ha
      have h3 := size_turnSys hS ha (posLen S S.img a) (fun i => decide (0 < batchK (sufLen S S.img a) (S.lenOf a)) &&
        decide (i ∈ afterOf S.img a))
        (S.img.take (S.img.idxOf a) ++ a :: ((posSplit S S.img a).1 ++ (posSplit S S.img a).2))
      simp only
      omega
  · have hk00 : batchK (sufLen S S.img a) (S.lenOf a) = 0 := by omega
    rw [ite_eq_right hk0, hk00]
    rfl

/-- **A source run of a reversing band.** -/
theorem srcRunNeg_rel {S : System Bool} (hS : S.WF) {a : ℕ} (ha : S.src.getLast? = some a) (hra : S.revOf a = true) :
    RunRel S (srcRunNeg S a).1 (srcRunNeg S a).2 := by
  have haS : a ∈ S.src := List.mem_of_getLast? ha
  have hapos := hS.pos a haS
  have himg := eq_take_idxOf (hS.mem_img.mpr haS)
  obtain ⟨hsplit, hsum, -⟩ := trailSplit_spec S.lenOf hapos (afterOf S.img a)
  have hsplit' : afterOf S.img a = (negSplit S S.img a).1 ++ (negSplit S S.img a).2 := hsplit
  have hsum' : ((negSplit S S.img a).2.map S.lenOf).sum < S.lenOf a := hsum
  have hnd : (S.img.take (S.img.idxOf a) ++ a :: ((negSplit S S.img a).1 ++ (negSplit S S.img a).2)).Nodup := by
    rw [← hsplit', ← himg]
    exact hS.img_nodup
  have hmem : ∀ x, x ∈ S.img.take (S.img.idxOf a) ++ a :: ((negSplit S S.img a).1 ++ (negSplit S S.img a).2) ↔
      x ∈ S.src := fun x => by
    rw [← hsplit', ← himg]
    exact hS.mem_img
  have hsteps := msteps_negturn hS ha (negSplit S S.img a).2 (S.img.take (S.img.idxOf a)) (negSplit S S.img a).1
    (S.lenOf a) (fun _ => false) (fun _ _ => rfl) hnd hmem hsum'
  have e : turnSysN S a (S.lenOf a) (fun _ => false)
      (S.img.take (S.img.idxOf a) ++ a :: ((negSplit S S.img a).1 ++ (negSplit S S.img a).2)) = S := by
    rw [← hsplit', ← himg]
    exact turnSysN_self hra
  rw [e] at hsteps
  have hfun : (fun i => false || decide (i ∈ (negSplit S S.img a).2)) =
      fun i => decide (i ∈ (negSplit S S.img a).2) := by
    funext i
    simp
  rw [hfun] at hsteps
  exact RunRel.of_steps hsteps

/-- **An image run of a band keeping its order.** -/
theorem imgRunPos_rel {S : System Bool} (hS : S.WF) {a b : ℕ} (ha : S.src.getLast? = some a)
    (hb : S.img.getLast? = some b) (hab : a ≠ b) (hrb : S.revOf b = false) :
    RunRel S (imgRunPos S b).1 (imgRunPos S b).2 := by
  have haS : a ∈ S.src := List.mem_of_getLast? ha
  have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
  have hbpos := hS.pos b hbS
  have hsrc := eq_take_idxOf hbS
  have haD : a ∈ afterOf S.src b := by
    have h := ha
    rw [hsrc] at h
    exact mem_after_of_getLast h (Ne.symm hab)
  have hsm : 0 < sufLen S S.src b := by
    unfold sufLen
    have := le_sum_of_mem' (List.mem_map_of_mem (f := S.lenOf) haD)
    have := hS.pos a haS
    omega
  have hk : batchK (sufLen S S.src b) (S.lenOf b) * sufLen S S.src b < S.lenOf b :=
    (batchK_spec hsm).resolve_right (by omega)
  have hL : 0 < posLen S S.src b := by unfold posLen; omega
  obtain ⟨hsplit, hsum, -⟩ := trailSplit_spec S.lenOf hL (afterOf S.src b)
  have hsplit' : afterOf S.src b = (posSplit S S.src b).1 ++ (posSplit S S.src b).2 := hsplit
  have hsum' : ((posSplit S S.src b).2.map S.lenOf).sum < posLen S S.src b := hsum
  have hsteps1 := msteps_turnsI hS hb hrb hsrc _ hk
  have hnd : (S.src.take (S.src.idxOf b) ++ b :: ((posSplit S S.src b).1 ++ (posSplit S S.src b).2)).Nodup := by
    rw [← hsplit', ← hsrc]
    exact hS.nodup
  have hmem : ∀ x, x ∈ S.src.take (S.src.idxOf b) ++ b :: ((posSplit S S.src b).1 ++ (posSplit S S.src b).2) ↔
      x ∈ S.src := fun x => by
    rw [← hsplit', ← hsrc]
  have hsteps2 := msteps_turnI hS hb (P := S.src.take (S.src.idxOf b)) (posSplit S S.src b).2 (posSplit S S.src b).1
    (posLen S S.src b) (fun i => decide (0 < batchK (sufLen S S.src b) (S.lenOf b)) &&
      decide (i ∈ afterOf S.src b)) hnd hmem hsum'
  have e : turnSysI S b (posLen S S.src b) (fun i => decide (0 < batchK (sufLen S S.src b) (S.lenOf b)) &&
      decide (i ∈ afterOf S.src b)) S.src =
      turnSysI S b (posLen S S.src b) (fun i => decide (0 < batchK (sufLen S S.src b) (S.lenOf b)) &&
        decide (i ∈ afterOf S.src b))
        (S.src.take (S.src.idxOf b) ++ b :: ((posSplit S S.src b).1 ++ (posSplit S S.src b).2)) := by
    rw [← hsplit', ← hsrc]
  have hs1 : MSteps S (turnRecsI S ((S.src.take (S.src.idxOf b)).map S.lenOf).sum (S.lenOf b) (sufLen S S.src b)
      (afterOf S.src b) (batchK (sufLen S S.src b) (S.lenOf b)))
      (turnSysI S b (posLen S S.src b) (fun i => decide (0 < batchK (sufLen S S.src b) (S.lenOf b)) &&
        decide (i ∈ afterOf S.src b))
        (S.src.take (S.src.idxOf b) ++ b :: ((posSplit S S.src b).1 ++ (posSplit S S.src b).2))) := by
    rw [← e]
    exact hsteps1
  refine ⟨_, hs1.trans hsteps2, fun mrs' hm => ?_⟩
  have hSb := hs1.wf hS
  have hmb := MRuns.of_steps hsteps2 hm
  have hlen := length_expand hSb hmb
  rw [List.foldl_append] at hlen
  show List.foldl mexpand (List.foldl mexpand ([], 0) mrs') (consecMoves S
      (((S.src.take (S.src.idxOf b)).map S.lenOf).sum + (posLen S S.src b - ((posSplit S S.src b).2.map S.lenOf).sum))
      (posSplit S S.src b).2 ++ turnRecsI S ((S.src.take (S.src.idxOf b)).map S.lenOf).sum (S.lenOf b)
      (sufLen S S.src b) (afterOf S.src b) (batchK (sufLen S S.src b) (S.lenOf b))) =
    List.foldl mexpand (List.foldl mexpand ([], 0) mrs') (consecMoves S
      (((S.src.take (S.src.idxOf b)).map S.lenOf).sum + (posLen S S.src b - ((posSplit S S.src b).2.map S.lenOf).sum))
      (posSplit S S.src b).2 ++
      if 0 < batchK (sufLen S S.src b) (S.lenOf b) then
        [MRecord.batch (batchK (sufLen S S.src b) (S.lenOf b))
          [(S.srcStart b + posLen S S.src b, sufLen S S.src b, false)]] else [])
  rw [List.foldl_append, List.foldl_append]
  generalize List.foldl mexpand (List.foldl mexpand ([], 0) mrs') (consecMoves S
      (((S.src.take (S.src.idxOf b)).map S.lenOf).sum + (posLen S S.src b - ((posSplit S S.src b).2.map S.lenOf).sum))
      (posSplit S S.src b).2) = W1 at hlen ⊢
  obtain ⟨W, c⟩ := W1
  simp only at hlen
  have hbP : b ∉ S.src.take (S.src.idxOf b) := by
    intro hm
    have hnd := hS.nodup
    rw [hsrc] at hnd
    exact (List.nodup_append.mp hnd).2.2 b hm b List.mem_cons_self rfl
  have hstart : S.srcStart b = ((S.src.take (S.src.idxOf b)).map S.lenOf).sum := by
    unfold System.srcStart
    conv_lhs => rw [hsrc]
    rw [startOn_mid _ _ hbP]
  have htot : S.size = ((S.src.take (S.src.idxOf b)).map S.lenOf).sum + S.lenOf b + sufLen S S.src b := by
    unfold System.size
    conv_lhs => rw [hsrc]
    unfold sufLen
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  have hsize := size_turnSysI hS hbS (posLen S S.src b) (fun i => decide (0 < batchK (sufLen S S.src b) (S.lenOf b)) &&
    decide (i ∈ afterOf S.src b))
  have hsrcb : (turnSysI S b (posLen S S.src b) (fun i => decide (0 < batchK (sufLen S S.src b) (S.lenOf b)) &&
      decide (i ∈ afterOf S.src b))
        (S.src.take (S.src.idxOf b) ++ b :: ((posSplit S S.src b).1 ++ (posSplit S S.src b).2))).size =
      (turnSysI S b (posLen S S.src b) (fun i => decide (0 < batchK (sufLen S S.src b) (S.lenOf b)) &&
        decide (i ∈ afterOf S.src b)) S.src).size := by
    rw [← e]
  rw [hsrcb] at hlen
  have hposL : posLen S S.src b = S.lenOf b - batchK (sufLen S S.src b) (S.lenOf b) * sufLen S S.src b := rfl
  have hW : W.length = ((S.src.take (S.src.idxOf b)).map S.lenOf).sum +
      (S.lenOf b - batchK (sufLen S S.src b) (S.lenOf b) * sufLen S S.src b) + sufLen S S.src b := by
    omega
  by_cases hk0 : 0 < batchK (sufLen S S.src b) (S.lenOf b)
  · have hsl : [(S.srcStart b + posLen S S.src b, sufLen S S.src b, false)].flatMap (sliceOf W) =
        W.drop (W.length - sufLen S S.src b) := by
      rw [List.flatMap_singleton]
      unfold sliceOf
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show S.srcStart b + posLen S S.src b = W.length - sufLen S S.src b by omega,
        List.take_of_length_le (by simp; omega)]
    rw [ite_eq_left hk0, List.foldl_cons, List.foldl_nil]
    simp only [mexpand, mrecPart, mrecCount]
    rw [hsl]
    unfold sufLen at hW hk ⊢
    rw [foldl_turnRecsI S _ _ (afterOf S.src b) c _ W (by omega) hW]
  · have hk00 : batchK (sufLen S S.src b) (S.lenOf b) = 0 := by omega
    rw [ite_eq_right hk0, hk00]
    rfl

/-- **An image run of a reversing band.** -/
theorem imgRunNeg_rel {S : System Bool} (hS : S.WF) {b : ℕ} (hb : S.img.getLast? = some b)
    (hrb : S.revOf b = true) : RunRel S (imgRunNeg S b).1 (imgRunNeg S b).2 := by
  have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
  have hbpos := hS.pos b hbS
  have hsrc := eq_take_idxOf hbS
  obtain ⟨hsplit, hsum, -⟩ := trailSplit_spec S.lenOf hbpos (afterOf S.src b)
  have hsplit' : afterOf S.src b = (negSplit S S.src b).1 ++ (negSplit S S.src b).2 := hsplit
  have hsum' : ((negSplit S S.src b).2.map S.lenOf).sum < S.lenOf b := hsum
  have hnd : (S.src.take (S.src.idxOf b) ++ b :: ((negSplit S S.src b).1 ++ (negSplit S S.src b).2)).Nodup := by
    rw [← hsplit', ← hsrc]
    exact hS.nodup
  have hmem : ∀ x, x ∈ S.src.take (S.src.idxOf b) ++ b :: ((negSplit S S.src b).1 ++ (negSplit S S.src b).2) ↔
      x ∈ S.src := fun x => by
    rw [← hsplit', ← hsrc]
  have hsteps := msteps_negturnI hS hb (negSplit S S.src b).2 (S.src.take (S.src.idxOf b)) (negSplit S S.src b).1
    (S.lenOf b) (fun _ => false) (fun _ _ => rfl) hnd hmem hsum'
  have e : turnSysNI S b (S.lenOf b) (fun _ => false)
      (S.src.take (S.src.idxOf b) ++ b :: ((negSplit S S.src b).1 ++ (negSplit S S.src b).2)) = S := by
    rw [← hsplit', ← hsrc]
    exact turnSysNI_self hrb
  rw [e] at hsteps
  have hfun : (fun i => false || decide (i ∈ (negSplit S S.src b).2)) =
      fun i => decide (i ∈ (negSplit S S.src b).2) := by
    funext i
    simp
  rw [hfun] at hsteps
  exact RunRel.of_steps hsteps

/-- **Every run step is a sequence of steps of the marked reduction with the same expansion.** -/
theorem rstep_rel {S S' : System Bool} {R : List MRecord} (hS : S.WF) (h : rstep S = some (S', R)) :
    RunRel S S' R := by
  have hsingle : ∀ x : System Bool × MRecord, mstep S = some x → (x.1, [x.2]) = (S', R) → RunRel S S' R := by
    intro x hx he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact RunRel.of_steps (MSteps.step S x.1 x.1 x.2 [] hx (MSteps.refl _))
  unfold rstep at h
  split at h
  · rename_i a b ha hb
    by_cases h1 : a ≠ b ∧ S.lenOf b < S.lenOf a
    · rw [ite_eq_left h1, Option.some.injEq] at h
      by_cases hra : S.revOf a = true
      · rw [ite_eq_left hra] at h
        have := srcRunNeg_rel hS ha hra
        rw [h] at this
        exact this
      · rw [ite_eq_right hra] at h
        have := srcRunPos_rel hS ha hb h1.1 (by simpa using hra)
        rw [h] at this
        exact this
    · rw [ite_eq_right h1] at h
      by_cases h2 : a ≠ b ∧ S.lenOf a < S.lenOf b
      · rw [ite_eq_left h2, Option.some.injEq] at h
        by_cases hrb : S.revOf b = true
        · rw [ite_eq_left hrb] at h
          have := imgRunNeg_rel hS hb hrb
          rw [h] at this
          exact this
        · rw [ite_eq_right hrb] at h
          have := imgRunPos_rel hS ha hb h2.1 (by simpa using hrb)
          rw [h] at this
          exact this
      · rw [ite_eq_right h2] at h
        obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
        exact hsingle x hx he
  · obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
    exact hsingle x hx he

/-! ## Runs of run steps -/

/-- **A run of run steps**: from a marked system, the records, newest first. -/
inductive RRuns : System Bool → List MRecord → Prop
  | done (S : System Bool) : S.src = [] → RRuns S []
  | step (S S' : System Bool) (R rs : List MRecord) : rstep S = some (S', R) → RRuns S' rs → RRuns S (rs ++ R)

/-- **The records of a run of run steps expand to the identifier word and the number of unmarked orbits.** -/
theorem rruns_expand {S : System Bool} {rs : List MRecord} (h : RRuns S rs) (hS : S.WF) :
    rs.foldl mexpand ([], 0) = (WProg.ids (idWord S).1 (idWord S).2, unmarkedCount S) := by
  induction h with
  | done S hnil => rw [← idWord_of_mruns hS (MRuns.done S hnil)]
  | step S S' R rs hst hrun ih =>
      obtain ⟨R', hsteps, hfold⟩ := rstep_rel hS hst
      have hS' := hsteps.wf hS
      obtain ⟨mrs', hm'⟩ := exists_mruns hS'
      rw [List.foldl_append, ih hS', idWord_of_mruns hS' hm', ← hfold mrs' hm', ← List.foldl_append,
        ← idWord_of_mruns hS (MRuns.of_steps hsteps hm')]

end SymPlGH.Algorithm.Bands
