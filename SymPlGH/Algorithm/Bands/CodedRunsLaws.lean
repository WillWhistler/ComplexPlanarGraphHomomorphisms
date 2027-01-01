module

public import SymPlGH.Algorithm.Bands.CodedValues
public import SymPlGH.Algorithm.Bands.RunsLaws

/-!
# The laws of the run steps of the coded reduction

Section 14, a complete turn repeated `k` times reconstructed at once: a run step of the coded reduction
is a sequence of single steps whose records append the values the records of the run step append (`rstepG_rel`): the
records of whole turns append the blocks of their batch (`foldl_turnRecsG`, `foldl_turnRecsGI`), the other records are
those of the steps. A coded system has one run of single steps (`CRuns.unique`, `exists_cruns`), and the records of a
run of run steps append the values of its single steps (`crruns_expandG`), for every isolation writer of the length of
its interval; operation 2 is the constant writer (`rstepC_rel`, `crruns_expand`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## Steps and runs through the codes forgotten -/

section Forget

variable {N : Type}

/-- A coded system is well formed when its Boolean view is. -/
theorem System.WF.of_boolView {S : System N} (h : (Bands.boolView S).WF) : S.WF :=
  ⟨h.nodup, h.perm, fun i hi => by rw [← System.lenOf_boolView]; exact h.pos i hi⟩

/-- The Boolean view of a system has the same size as the system. -/
theorem size_boolView (S : System N) : (boolView S).size = S.size := by
  unfold System.size
  rw [show (boolView S).lenOf = S.lenOf from funext System.lenOf_boolView]
  rfl

end Forget

variable {M V : Type} [Monoid M]

/-- A coded step sequence maps to a step sequence of the Boolean view with the Boolean records. -/
theorem CSteps.msteps {S S' : System M} {R : List (CRecord M)} (h : CSteps S R S') :
    MSteps (boolView S) (R.map toMRecB) (boolView S') := by
  induction h with
  | refl S => exact MSteps.refl _
  | step S S₁ S₂ r rs h1 _ ih =>
      have hm : mstep (boolView S) = some (boolView S₁, toMRecB r) := by rw [cstep_boolView, h1]; rfl
      rw [List.map_append, List.map_singleton]
      exact MSteps.step _ _ _ _ _ hm ih

/-- Coded reduction steps preserve well-formedness of a system. -/
theorem CSteps.wf {S S' : System M} {R : List (CRecord M)} (h : CSteps S R S') (hS : S.WF) : S'.WF :=
  System.WF.of_boolView (h.msteps.wf hS.boolView)

/-- Coded run sequences compose with preceding coded steps. -/
theorem CRuns.of_steps {S S' : System M} {rs rs' : List (CRecord M)} (h : CSteps S rs S') (h' : CRuns S' rs') :
    CRuns S (rs' ++ rs) := by
  induction h with
  | refl S => simpa using h'
  | step S S₁ S₂ r rs₁ h1 _ ih =>
      have := CRuns.step S S₁ r (rs' ++ rs₁) h1 (ih h')
      simpa [List.append_assoc] using this

/-- A coded system with empty source has no further step. -/
theorem cstep_of_nil {S : System M} (h : S.src = []) : cstep S = none := by
  unfold cstep
  rw [h]
  rfl

/-- **A coded system has at most one run of single steps.** -/
theorem CRuns.unique {S : System M} {rs rs' : List (CRecord M)} (h : CRuns S rs) (h' : CRuns S rs') : rs = rs' := by
  induction h generalizing rs' with
  | done S hnil =>
      cases h' with
      | done => rfl
      | step S S₁ r rs₁ hst _ => rw [cstep_of_nil hnil] at hst; exact absurd hst (by simp)
  | step S S₁ r rs hst _ ih =>
      cases h' with
      | done _ hnil => rw [cstep_of_nil hnil] at hst; exact absurd hst (by simp)
      | step S S₂ r₂ rs₂ hst₂ hrun₂ =>
          rw [hst] at hst₂
          simp only [Option.some.injEq, Prod.mk.injEq] at hst₂
          obtain ⟨rfl, rfl⟩ := hst₂
          rw [ih hrun₂]

/-- Every step of the Boolean view lifts to a coded step. -/
theorem cstep_of_mstep {S : System M} {S'' : System Bool} {r : MRecord} (h : mstep (boolView S) = some (S'', r)) :
    ∃ S' r', cstep S = some (S', r') ∧ boolView S' = S'' := by
  rw [cstep_boolView] at h
  obtain ⟨⟨S', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at h2
  exact ⟨S', r', h1, h2.1⟩

/-- Every run of a Boolean system lifts to a coded run of each coded system with that Boolean view. -/
theorem exists_cruns_aux : ∀ (X : System Bool) (mrs : List MRecord), MRuns X mrs →
    ∀ S : System M, boolView S = X → ∃ rs, CRuns S rs := by
  intro X mrs h
  induction h with
  | done X hnil =>
      intro S hS
      exact ⟨[], CRuns.done S (by rw [← hS] at hnil; exact hnil)⟩
  | step X X' r rs hst _ ih =>
      intro S hS
      rw [← hS] at hst
      obtain ⟨S', r', h1, h2⟩ := cstep_of_mstep hst
      obtain ⟨rs', hrs'⟩ := ih S' h2
      exact ⟨rs' ++ [r'], CRuns.step S S' r' rs' h1 hrs'⟩

/-- **A well-formed coded system has a run of single steps.** -/
theorem exists_cruns {S : System M} (hS : S.WF) : ∃ rs, CRuns S rs := by
  obtain ⟨mrs, hm⟩ := exists_mruns hS.boolView
  exact exists_cruns_aux _ mrs hm S rfl

/-- The size of a coded system during a source turn. -/
theorem size_turnSysC {S : System M} (hS : S.WF) {a : ℕ} (ha : S.src.getLast? = some a) (L : ℕ) (cnt : ℕ → ℕ)
    (img : List ℕ) : (turnSysC S a L cnt img).size + S.lenOf a = S.size + L := by
  have h := size_turnSys hS.boolView ha L (fun _ => false) img
  rw [← boolView_turnSysC S a L cnt img (fun _ => false), size_boolView, size_boolView,
    System.lenOf_boolView] at h
  exact h

/-! ## The relation of a run step -/

variable [MulAction M V]

/-- **A run step and its records relate to the single steps**: single steps reach the same system, and their records
append the values the given records append, after every run from it. -/
def RunRelC (d : V) (S S' : System M) (R : List (CRecord M)) : Prop :=
  ∃ R', CSteps S R' S' ∧ ∀ crs', CRuns S' crs' →
    R'.foldl (cexpand d) (crs'.foldl (cexpand d) []) = R.foldl (cexpand d) (crs'.foldl (cexpand d) [])

/-- Coded steps satisfy the constant run relation. -/
theorem RunRelC.of_steps (d : V) {S S' : System M} {R : List (CRecord M)} (h : CSteps S R S') :
    RunRelC d S S' R :=
  ⟨R, h, fun _ _ => rfl⟩

/-- **A run step and its records relate to the single steps** for an isolation writer `iw`: single steps reach the same
system, and their records append the values the given records append, after every run from it. -/
def RunRelG (iw : ℕ → ℕ → Bool → M → List V) (S S' : System M) (R : List (CRecord M)) : Prop :=
  ∃ R', CSteps S R' S' ∧ ∀ crs', CRuns S' crs' →
    R'.foldl (cexpandG iw) (crs'.foldl (cexpandG iw) []) = R.foldl (cexpandG iw) (crs'.foldl (cexpandG iw) [])

/-- Coded steps satisfy the general run relation. -/
theorem RunRelG.of_steps (iw : ℕ → ℕ → Bool → M → List V) {S S' : System M} {R : List (CRecord M)}
    (h : CSteps S R S') : RunRelG iw S S' R :=
  ⟨R, h, fun _ _ => rfl⟩

/-- **A source run of a band keeping its order.** -/
theorem srcRunPosG_rel (iw : ℕ → ℕ → Bool → M → List V) (hiw : ∀ P w ρ c, (iw P w ρ c).length = w)
    {S : System M} (hS : S.WF) {a b : ℕ} (ha : S.src.getLast? = some a) (hb : S.img.getLast? = some b) (hab : a ≠ b)
    (hra : S.revOf a = false) :
    RunRelG iw S (srcRunPosC S a).1 (srcRunPosC S a).2 := by
  have haS : a ∈ S.src := List.mem_of_getLast? ha
  have hapos := hS.pos a haS
  have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
  have himg := eq_take_idxOf (hS.mem_img.mpr haS)
  have hbC : b ∈ afterOf S.img a := by
    have h := hb
    rw [himg] at h
    exact mem_after_of_getLast h hab
  have hsm : 0 < sufLenC S S.img a := by
    unfold sufLenC
    have := le_sum_of_mem' (List.mem_map_of_mem (f := S.lenOf) hbC)
    have := hS.pos b hbS
    omega
  have hk : batchK (sufLenC S S.img a) (S.lenOf a) * sufLenC S S.img a < S.lenOf a :=
    (batchK_spec hsm).resolve_right (by omega)
  have hL : 0 < posLenC S S.img a := by unfold posLenC; omega
  obtain ⟨hsplit, hsum, -⟩ := trailSplit_spec S.lenOf hL (afterOf S.img a)
  have hsplit' : afterOf S.img a = (posSplitC S S.img a).1 ++ (posSplitC S S.img a).2 := hsplit
  have hsum' : ((posSplitC S S.img a).2.map S.lenOf).sum < posLenC S S.img a := hsum
  have hsteps1 := csteps_turns hS ha hra himg _ hk
  have hnd : (S.img.take (S.img.idxOf a) ++ a :: ((posSplitC S S.img a).1 ++ (posSplitC S S.img a).2)).Nodup := by
    rw [← hsplit', ← himg]
    exact hS.img_nodup
  have hmem : ∀ x, x ∈ S.img.take (S.img.idxOf a) ++ a :: ((posSplitC S S.img a).1 ++ (posSplitC S S.img a).2) ↔
      x ∈ S.src := fun x => by
    rw [← hsplit', ← himg]
    exact hS.mem_img
  have hsteps2 := csteps_turn hS ha (P := S.img.take (S.img.idxOf a)) (posSplitC S S.img a).2
    (posSplitC S S.img a).1 (posLenC S S.img a)
    (fun i => if i ∈ afterOf S.img a then batchK (sufLenC S S.img a) (S.lenOf a) else 0) hnd hmem hsum'
  have hrecs : ((posSplitC S S.img a).2.map fun c => turnRecC S a
      ((fun i => if i ∈ afterOf S.img a then batchK (sufLenC S S.img a) (S.lenOf a) else 0) c) c) =
      (posSplitC S S.img a).2.map fun c => turnRecC S a (batchK (sufLenC S S.img a) (S.lenOf a)) c := by
    refine List.map_congr_left fun c hc => ?_
    have hcC : c ∈ afterOf S.img a := by rw [hsplit']; exact List.mem_append_right _ hc
    simp only [hcC, ↓reduceIte]
  rw [hrecs] at hsteps2
  have e : turnSysC S a (posLenC S S.img a)
      (fun i => if i ∈ afterOf S.img a then batchK (sufLenC S S.img a) (S.lenOf a) else 0) S.img =
      turnSysC S a (posLenC S S.img a)
        (fun i => if i ∈ afterOf S.img a then batchK (sufLenC S S.img a) (S.lenOf a) else 0)
        (S.img.take (S.img.idxOf a) ++ a :: ((posSplitC S S.img a).1 ++ (posSplitC S S.img a).2)) := by
    rw [← hsplit', ← himg]
  have hs1 : CSteps S (turnRecsC S a (afterOf S.img a) (batchK (sufLenC S S.img a) (S.lenOf a)))
      (turnSysC S a (posLenC S S.img a)
        (fun i => if i ∈ afterOf S.img a then batchK (sufLenC S S.img a) (S.lenOf a) else 0)
        (S.img.take (S.img.idxOf a) ++ a :: ((posSplitC S S.img a).1 ++ (posSplitC S S.img a).2))) := by
    rw [← e]
    exact hsteps1
  refine ⟨_, hs1.trans hsteps2, fun crs' hm => ?_⟩
  have hSb := hs1.wf hS
  have hmb := CRuns.of_steps hsteps2 hm
  have hlen := length_crunsG iw hiw hSb hmb
  rw [List.foldl_append] at hlen
  show List.foldl (cexpandG iw) (List.foldl (cexpandG iw) [] crs')
      (((posSplitC S S.img a).2.map fun c => turnRecC S a (batchK (sufLenC S S.img a) (S.lenOf a)) c) ++
        turnRecsC S a (afterOf S.img a) (batchK (sufLenC S S.img a) (S.lenOf a))) =
    List.foldl (cexpandG iw) (List.foldl (cexpandG iw) [] crs')
      (((posSplitC S S.img a).2.map fun c => turnRecC S a (batchK (sufLenC S S.img a) (S.lenOf a)) c) ++
        if 0 < batchK (sufLenC S S.img a) (S.lenOf a) then
          [CRecord.batch (batchK (sufLenC S S.img a) (S.lenOf a)) (S.codeOf a)
            ((afterOf S.img a).map fun c => (S.srcStart c, S.lenOf c, S.revOf c, S.codeOf c)) false]
        else [])
  rw [List.foldl_append, List.foldl_append]
  generalize List.foldl (cexpandG iw) (List.foldl (cexpandG iw) [] crs')
      ((posSplitC S S.img a).2.map fun c => turnRecC S a (batchK (sufLenC S S.img a) (S.lenOf a)) c) = W at hlen ⊢
  by_cases hk0 : 0 < batchK (sufLenC S S.img a) (S.lenOf a)
  · rw [ite_eq_left hk0, ← List.append_nil W, foldl_turnRecsG iw S a (afterOf S.img a) W, List.append_nil]
    · rfl
    · intro c hc
      have hcS : c ∈ S.src := hS.mem_img.mp (by rw [himg]; simp [hc])
      have hca : c ≠ a := by
        intro e
        subst e
        have hnd := hS.img_nodup
        rw [himg] at hnd
        exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 hc
      have h1 := srcStart_add_le_last hS.boolView ha hcS hca
      rw [System.srcStart_boolView, System.lenOf_boolView, System.srcStart_boolView] at h1
      have h2 := srcStart_last_gen hS ha
      have h3 := size_turnSysC hS ha (posLenC S S.img a)
        (fun i => if i ∈ afterOf S.img a then batchK (sufLenC S S.img a) (S.lenOf a) else 0)
        (S.img.take (S.img.idxOf a) ++ a :: ((posSplitC S S.img a).1 ++ (posSplitC S S.img a).2))
      omega
  · have hk00 : batchK (sufLenC S S.img a) (S.lenOf a) = 0 := by omega
    rw [ite_eq_right hk0, hk00]
    rfl

/-- **A source run of a reversing band.** -/
theorem srcRunNegG_rel (iw : ℕ → ℕ → Bool → M → List V) {S : System M} (hS : S.WF) {a : ℕ}
    (ha : S.src.getLast? = some a) (hra : S.revOf a = true) : RunRelG iw S (srcRunNegC S a).1 (srcRunNegC S a).2 := by
  have haS : a ∈ S.src := List.mem_of_getLast? ha
  have hapos := hS.pos a haS
  have himg := eq_take_idxOf (hS.mem_img.mpr haS)
  obtain ⟨hsplit, hsum, -⟩ := trailSplit_spec S.lenOf hapos (afterOf S.img a)
  have hsplit' : afterOf S.img a = (negSplitC S S.img a).1 ++ (negSplitC S S.img a).2 := hsplit
  have hsum' : ((negSplitC S S.img a).2.map S.lenOf).sum < S.lenOf a := hsum
  have hnd : (S.img.take (S.img.idxOf a) ++ a :: ((negSplitC S S.img a).1 ++ (negSplitC S S.img a).2)).Nodup := by
    rw [← hsplit', ← himg]
    exact hS.img_nodup
  have hmem : ∀ x, x ∈ S.img.take (S.img.idxOf a) ++ a :: ((negSplitC S S.img a).1 ++ (negSplitC S S.img a).2) ↔
      x ∈ S.src := fun x => by
    rw [← hsplit', ← himg]
    exact hS.mem_img
  have hsteps := csteps_negturn hS ha (negSplitC S S.img a).2 (S.img.take (S.img.idxOf a)) (negSplitC S S.img a).1
    (S.lenOf a) (fun _ => false) (fun _ _ => rfl) hnd hmem hsum'
  have e : turnSysNC S a (S.lenOf a) (fun _ => false)
      (S.img.take (S.img.idxOf a) ++ a :: ((negSplitC S S.img a).1 ++ (negSplitC S S.img a).2)) = S := by
    rw [← hsplit', ← himg]
    exact turnSysNC_self hra
  rw [e] at hsteps
  have hfun : (fun i => false || decide (i ∈ (negSplitC S S.img a).2)) =
      fun i => decide (i ∈ (negSplitC S S.img a).2) := by
    funext i
    simp
  rw [hfun] at hsteps
  exact RunRelG.of_steps iw hsteps

/-- **An image run of a band keeping its order.** -/
theorem imgRunPosG_rel (iw : ℕ → ℕ → Bool → M → List V) (hiw : ∀ P w ρ c, (iw P w ρ c).length = w)
    {S : System M} (hS : S.WF) {a b : ℕ} (ha : S.src.getLast? = some a) (hb : S.img.getLast? = some b) (hab : a ≠ b)
    (hrb : S.revOf b = false) :
    RunRelG iw S (imgRunPosC S b).1 (imgRunPosC S b).2 := by
  have haS : a ∈ S.src := List.mem_of_getLast? ha
  have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
  have hbpos := hS.pos b hbS
  have hsrc := eq_take_idxOf hbS
  have haD : a ∈ afterOf S.src b := by
    have h := ha
    rw [hsrc] at h
    exact mem_after_of_getLast h (Ne.symm hab)
  have hsm : 0 < sufLenC S S.src b := by
    unfold sufLenC
    have := le_sum_of_mem' (List.mem_map_of_mem (f := S.lenOf) haD)
    have := hS.pos a haS
    omega
  have hk : batchK (sufLenC S S.src b) (S.lenOf b) * sufLenC S S.src b < S.lenOf b :=
    (batchK_spec hsm).resolve_right (by omega)
  have hL : 0 < posLenC S S.src b := by unfold posLenC; omega
  obtain ⟨hsplit, hsum, -⟩ := trailSplit_spec S.lenOf hL (afterOf S.src b)
  have hsplit' : afterOf S.src b = (posSplitC S S.src b).1 ++ (posSplitC S S.src b).2 := hsplit
  have hsum' : ((posSplitC S S.src b).2.map S.lenOf).sum < posLenC S S.src b := hsum
  have hsteps1 := csteps_turnsI hS hb hrb hsrc _ hk
  have hnd : (S.src.take (S.src.idxOf b) ++ b :: ((posSplitC S S.src b).1 ++ (posSplitC S S.src b).2)).Nodup := by
    rw [← hsplit', ← hsrc]
    exact hS.nodup
  have hmem : ∀ x, x ∈ S.src.take (S.src.idxOf b) ++ b :: ((posSplitC S S.src b).1 ++ (posSplitC S S.src b).2) ↔
      x ∈ S.src := fun x => by
    rw [← hsplit', ← hsrc]
  have hsteps2 := csteps_turnI hS hb (P := S.src.take (S.src.idxOf b)) (posSplitC S S.src b).2
    (posSplitC S S.src b).1 (posLenC S S.src b)
    (fun i => if i ∈ afterOf S.src b then batchK (sufLenC S S.src b) (S.lenOf b) else 0) hnd hmem hsum'
  have e : turnSysCI S b (posLenC S S.src b)
      (fun i => if i ∈ afterOf S.src b then batchK (sufLenC S S.src b) (S.lenOf b) else 0) S.src =
      turnSysCI S b (posLenC S S.src b)
        (fun i => if i ∈ afterOf S.src b then batchK (sufLenC S S.src b) (S.lenOf b) else 0)
        (S.src.take (S.src.idxOf b) ++ b :: ((posSplitC S S.src b).1 ++ (posSplitC S S.src b).2)) := by
    rw [← hsplit', ← hsrc]
  have hs1 : CSteps S (turnRecsCI S b ((S.src.take (S.src.idxOf b)).map S.lenOf).sum (S.lenOf b)
      (sufLenC S S.src b) (afterOf S.src b) (batchK (sufLenC S S.src b) (S.lenOf b)))
      (turnSysCI S b (posLenC S S.src b)
        (fun i => if i ∈ afterOf S.src b then batchK (sufLenC S S.src b) (S.lenOf b) else 0)
        (S.src.take (S.src.idxOf b) ++ b :: ((posSplitC S S.src b).1 ++ (posSplitC S S.src b).2))) := by
    rw [← e]
    exact hsteps1
  refine ⟨_, hs1.trans hsteps2, fun crs' hm => ?_⟩
  have hSb := hs1.wf hS
  have hmb := CRuns.of_steps hsteps2 hm
  have hlen := length_crunsG iw hiw hSb hmb
  rw [List.foldl_append] at hlen
  show List.foldl (cexpandG iw) (List.foldl (cexpandG iw) [] crs') (consecMovesC S b
      (((S.src.take (S.src.idxOf b)).map S.lenOf).sum +
        (posLenC S S.src b - ((posSplitC S S.src b).2.map S.lenOf).sum)) (posSplitC S S.src b).2 ++
      turnRecsCI S b ((S.src.take (S.src.idxOf b)).map S.lenOf).sum (S.lenOf b)
        (sufLenC S S.src b) (afterOf S.src b) (batchK (sufLenC S S.src b) (S.lenOf b))) =
    List.foldl (cexpandG iw) (List.foldl (cexpandG iw) [] crs') (consecMovesC S b
      (((S.src.take (S.src.idxOf b)).map S.lenOf).sum +
        (posLenC S S.src b - ((posSplitC S S.src b).2.map S.lenOf).sum)) (posSplitC S S.src b).2 ++
      if 0 < batchK (sufLenC S S.src b) (S.lenOf b) then
        [CRecord.batch (batchK (sufLenC S S.src b) (S.lenOf b)) (S.codeOf b)
          [(S.srcStart b + posLenC S S.src b, sufLenC S S.src b, false, S.codeOf b)] true] else [])
  rw [List.foldl_append, List.foldl_append]
  generalize List.foldl (cexpandG iw) (List.foldl (cexpandG iw) [] crs') (consecMovesC S b
      (((S.src.take (S.src.idxOf b)).map S.lenOf).sum +
        (posLenC S S.src b - ((posSplitC S S.src b).2.map S.lenOf).sum)) (posSplitC S S.src b).2) = W at hlen ⊢
  have hsize : (turnSysCI S b (posLenC S S.src b)
      (fun i => if i ∈ afterOf S.src b then batchK (sufLenC S S.src b) (S.lenOf b) else 0) S.src).size +
        S.lenOf b = S.size + posLenC S S.src b := by
    have h := size_turnSysI hS.boolView hbS (posLenC S S.src b) (fun _ => false)
    rw [← boolView_turnSysCI S b _
      (fun i => if i ∈ afterOf S.src b then batchK (sufLenC S S.src b) (S.lenOf b) else 0) _ (fun _ => false),
      size_boolView, size_boolView, System.lenOf_boolView] at h
    exact h
  rw [← e] at hlen
  have htot : S.size = ((S.src.take (S.src.idxOf b)).map S.lenOf).sum + S.lenOf b + sufLenC S S.src b := by
    unfold System.size
    conv_lhs => rw [hsrc]
    unfold sufLenC
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  have hbP : b ∉ S.src.take (S.src.idxOf b) := by
    intro hm
    have hnd := hS.nodup
    rw [hsrc] at hnd
    exact (List.nodup_append.mp hnd).2.2 b hm b List.mem_cons_self rfl
  have hstart : S.srcStart b = ((S.src.take (S.src.idxOf b)).map S.lenOf).sum := by
    unfold System.srcStart
    conv_lhs => rw [hsrc]
    rw [startOn_mid _ _ hbP]
  have hposL : posLenC S S.src b = S.lenOf b - batchK (sufLenC S S.src b) (S.lenOf b) * sufLenC S S.src b := rfl
  have hW : W.length = ((S.src.take (S.src.idxOf b)).map S.lenOf).sum +
      (S.lenOf b - batchK (sufLenC S S.src b) (S.lenOf b) * sufLenC S S.src b) + sufLenC S S.src b := by
    omega
  by_cases hk0 : 0 < batchK (sufLenC S S.src b) (S.lenOf b)
  · rw [ite_eq_left hk0, List.foldl_cons, List.foldl_nil]
    unfold sufLenC at hW hk ⊢
    rw [foldl_turnRecsGI iw S b _ _ (afterOf S.src b) _ W (by omega) hW]
    simp only [cexpandG, valPartG, batchPart, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
  · have hk00 : batchK (sufLenC S S.src b) (S.lenOf b) = 0 := by omega
    rw [ite_eq_right hk0, hk00]
    rfl

/-- **An image run of a reversing band.** -/
theorem imgRunNegG_rel (iw : ℕ → ℕ → Bool → M → List V) {S : System M} (hS : S.WF) {b : ℕ}
    (hb : S.img.getLast? = some b) (hrb : S.revOf b = true) : RunRelG iw S (imgRunNegC S b).1 (imgRunNegC S b).2 := by
  have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
  have hbpos := hS.pos b hbS
  have hsrc := eq_take_idxOf hbS
  obtain ⟨hsplit, hsum, -⟩ := trailSplit_spec S.lenOf hbpos (afterOf S.src b)
  have hsplit' : afterOf S.src b = (negSplitC S S.src b).1 ++ (negSplitC S S.src b).2 := hsplit
  have hsum' : ((negSplitC S S.src b).2.map S.lenOf).sum < S.lenOf b := hsum
  have hnd : (S.src.take (S.src.idxOf b) ++ b :: ((negSplitC S S.src b).1 ++ (negSplitC S S.src b).2)).Nodup := by
    rw [← hsplit', ← hsrc]
    exact hS.nodup
  have hmem : ∀ x, x ∈ S.src.take (S.src.idxOf b) ++ b :: ((negSplitC S S.src b).1 ++ (negSplitC S S.src b).2) ↔
      x ∈ S.src := fun x => by
    rw [← hsplit', ← hsrc]
  have hsteps := csteps_negturnI hS hb (negSplitC S S.src b).2 (S.src.take (S.src.idxOf b)) (negSplitC S S.src b).1
    (S.lenOf b) (fun _ => false) (fun _ _ => rfl) hnd hmem hsum'
  have e : turnSysNIC S b (S.lenOf b) (fun _ => false)
      (S.src.take (S.src.idxOf b) ++ b :: ((negSplitC S S.src b).1 ++ (negSplitC S S.src b).2)) = S := by
    rw [← hsplit', ← hsrc]
    exact turnSysNIC_self hrb
  rw [e] at hsteps
  have hfun : (fun i => false || decide (i ∈ (negSplitC S S.src b).2)) =
      fun i => decide (i ∈ (negSplitC S S.src b).2) := by
    funext i
    simp
  rw [hfun] at hsteps
  exact RunRelG.of_steps iw hsteps

/-- **Every run step is a sequence of single steps whose records append the same values.** -/
theorem rstepG_rel (iw : ℕ → ℕ → Bool → M → List V) (hiw : ∀ P w ρ c, (iw P w ρ c).length = w)
    {S S' : System M} {R : List (CRecord M)} (hS : S.WF) (h : rstepC S = some (S', R)) :
    RunRelG iw S S' R := by
  have hsingle : ∀ x : System M × CRecord M, cstep S = some x → (x.1, [x.2]) = (S', R) → RunRelG iw S S' R := by
    intro x hx he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact RunRelG.of_steps iw (CSteps.step S x.1 x.1 x.2 [] hx (CSteps.refl _))
  unfold rstepC at h
  split at h
  · rename_i a b ha hb
    by_cases h1 : a ≠ b ∧ S.lenOf b < S.lenOf a
    · rw [ite_eq_left h1, Option.some.injEq] at h
      by_cases hra : S.revOf a = true
      · rw [ite_eq_left hra] at h
        have := srcRunNegG_rel iw hS ha hra
        rw [h] at this
        exact this
      · rw [ite_eq_right hra] at h
        have := srcRunPosG_rel iw hiw hS ha hb h1.1 (by simpa using hra)
        rw [h] at this
        exact this
    · rw [ite_eq_right h1] at h
      by_cases h2 : a ≠ b ∧ S.lenOf a < S.lenOf b
      · rw [ite_eq_left h2, Option.some.injEq] at h
        by_cases hrb : S.revOf b = true
        · rw [ite_eq_left hrb] at h
          have := imgRunNegG_rel iw hS hb hrb
          rw [h] at this
          exact this
        · rw [ite_eq_right hrb] at h
          have := imgRunPosG_rel iw hiw hS ha hb h2.1 (by simpa using hrb)
          rw [h] at this
          exact this
      · rw [ite_eq_right h2] at h
        obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
        exact hsingle x hx he
  · obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
    exact hsingle x hx he

/-! ## Runs of run steps -/

/-- **A run of run steps of the coded reduction**: from a coded system, the records, newest first. -/
inductive CRRuns : System M → List (CRecord M) → Prop
  | done (S : System M) : S.src = [] → CRRuns S []
  | step (S S' : System M) (R rs : List (CRecord M)) : rstepC S = some (S', R) → CRRuns S' rs → CRRuns S (rs ++ R)

/-- **The records of a run of run steps append the values of the run of single steps.** -/
theorem crruns_expandG (iw : ℕ → ℕ → Bool → M → List V) (hiw : ∀ P w ρ c, (iw P w ρ c).length = w)
    {S : System M} {rs : List (CRecord M)} (h : CRRuns S rs) (hS : S.WF) {crs : List (CRecord M)} (hc : CRuns S crs) :
    rs.foldl (cexpandG iw) [] = crs.foldl (cexpandG iw) [] := by
  induction h generalizing crs with
  | done S hnil => rw [hc.unique (CRuns.done S hnil)]
  | step S S' R rs hst _ ih =>
      obtain ⟨R', hsteps, hfold⟩ := rstepG_rel iw hiw hS hst
      have hS' := hsteps.wf hS
      obtain ⟨crs', hm'⟩ := exists_cruns hS'
      rw [hc.unique (CRuns.of_steps hsteps hm'), List.foldl_append, List.foldl_append, ih hS' hm', ← hfold crs' hm']

/-! ## Operation 2 -/

/-- **The records of a run of run steps append the values of the run of single steps** (operation 2). -/
theorem crruns_expand (d : V) {S : System M} {rs : List (CRecord M)} (h : CRRuns S rs) (hS : S.WF)
    {crs : List (CRecord M)} (hc : CRuns S crs) : rs.foldl (cexpand d) [] = crs.foldl (cexpand d) [] := by
  rw [cexpand_eq]
  exact crruns_expandG _ (length_constWriter d) h hS hc

end SymPlGH.Algorithm.Bands
