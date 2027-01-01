module

public import SymPlGH.Algorithm.Bands.FnRuns
public import SymPlGH.Algorithm.Bands.RunBound

/-!
# The run steps on addresses read through their functions

Section 14, a complete turn repeated `k` times reconstructed at once: a run step on a system of band
addresses, read through the functions of the addresses, is the run step of the coded system of functions
(`rstepF_view`); it keeps the system well formed, every address in the program, and records addresses in the program
(`rstepF_facts`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## Run steps of coded systems keep them well formed -/

/-- A coded run step preserves well-formedness. -/
theorem rstepC_wf {M : Type} [Monoid M] {S S' : System M} {R : List (CRecord M)} (hS : S.WF)
    (h : rstepC S = some (S', R)) : S'.WF := by
  have hb := rstepC_boolView S
  rw [h, Option.map_some] at hb
  exact System.WF.of_boolView (rstep_wf hS.boolView hb)

variable {B V : Type} (ι : B → V → V)

/-- **A run step on addresses read through the functions**: the coded system of functions and the records with their
functions. -/
def viewF (x : System ℕ × List (FnNode B) × List (CRecord ℕ)) :
    System (Function.End V) × List (CRecord (Function.End V)) :=
  (fnView ι x.1 x.2.1, x.2.2.map (CRecord.map fun f => endOf (fnEval ι x.2.1 f)))

/-- A system on addresses is well formed when its function view is. -/
theorem System.WF.of_fnView {S : System ℕ} {fp : List (FnNode B)} (h : (Bands.fnView ι S fp).WF) : S.WF :=
  ⟨h.nodup, h.perm, fun i hi => by rw [← System.lenOf_fnView (ι := ι) (fp := fp)]; exact h.pos i hi⟩

/-! ## The splits read through the functions -/

section Splits

variable {S : System ℕ} {fp : List (FnNode B)}

/-- The function view keeps the band lengths. -/
theorem lenOf_fnView_eq : (fnView ι S fp).lenOf = S.lenOf := funext System.lenOf_fnView

/-- The function view keeps the source list. -/
theorem src_fnView : (fnView ι S fp).src = S.src := rfl

/-- The function view keeps the image list. -/
theorem img_fnView : (fnView ι S fp).img = S.img := rfl

/-- The function view keeps the coded suffix lengths. -/
theorem sufLenC_fnView (l : List ℕ) (a : ℕ) : sufLenC (fnView ι S fp) l a = sufLenC S l a := by
  unfold sufLenC
  rw [lenOf_fnView_eq]

/-- The function view keeps the coded positive run lengths. -/
theorem posLenC_fnView (l : List ℕ) (a : ℕ) : posLenC (fnView ι S fp) l a = posLenC S l a := by
  unfold posLenC
  rw [sufLenC_fnView, System.lenOf_fnView]

/-- The function view keeps the coded positive splits. -/
theorem posSplitC_fnView (l : List ℕ) (a : ℕ) : posSplitC (fnView ι S fp) l a = posSplitC S l a := by
  unfold posSplitC
  rw [posLenC_fnView, lenOf_fnView_eq]

/-- The function view keeps the coded negative splits. -/
theorem negSplitC_fnView (l : List ℕ) (a : ℕ) : negSplitC (fnView ι S fp) l a = negSplitC S l a := by
  unfold negSplitC
  rw [System.lenOf_fnView, lenOf_fnView_eq]

end Splits

/-! ## Products of powers -/

/-- Multiplying an optional factor `X` onto an optional power `X ^ k` gives `X` to the sum of the
    exponents, when the first condition implies the second. -/
theorem ite_pow_mul {M : Type} [Monoid M] (X c : M) (k : ℕ) (pC pU : Prop) [Decidable pC] [Decidable pU]
    (hUC : pU → pC) : (if pU then X else 1) * ((if pC then X ^ k else 1) * c) =
      X ^ ((if pC then k else 0) + if pU then 1 else 0) * c := by
  by_cases hU : pU
  · simp only [hU, hUC hU, ↓reduceIte, ← mul_assoc, ← pow_succ']
  · by_cases hC : pC <;> simp [hU, hC]

/-- The companion of `ite_pow_mul` with the optional factor on the other side. -/
theorem mul_ite_pow {M : Type} [Monoid M] (X c : M) (k : ℕ) (pC pU : Prop) [Decidable pC] [Decidable pU]
    (hUC : pU → pC) : (c * if pC then X ^ k else 1) * (if pU then X else 1) =
      c * X ^ ((if pC then k else 0) + if pU then 1 else 0) := by
  by_cases hU : pU
  · simp only [hU, hUC hU, ↓reduceIte, mul_assoc, ← pow_succ]
  · by_cases hC : pC <;> simp [hU, hC]

/-- For a band index `i` in range, the function address recorded for band `i` is `S.fnAt i`. -/
theorem bandAddrs_getD (S : System ℕ) (fp : List (FnNode B)) {i : ℕ} (hi : i < S.bands.length) :
    (bandAddrs S fp).2.getD i 0 = S.fnAt i := by
  simp only [bandAddrs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some]

/-! ## The four runs -/

/-- A positive source run of the function program matches the coded run of the function view. -/
theorem srcRunPosF_view {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) {a : ℕ}
    (ha : S.src.getLast? = some a) : srcRunPosC (fnView ι S fp) a = viewF ι (srcRunPosF S fp a) := by
  have haS : a ∈ S.src := List.mem_of_getLast? ha
  have hal : a < S.bands.length := System.lt_length_of_lenOf_pos S (hS.pos a haS)
  have hfa : S.fnAt a < fp.length := fnAt_lt_of_fnAll hfn hal
  have hC : ∀ c ∈ afterOf S.img a, c < S.bands.length := fun c hc =>
    System.lt_length_of_lenOf_pos S (hS.pos c (hS.mem_img.mp ((afterOf_sublist _ _).subset hc)))
  have hUC : ∀ c ∈ (posSplitC S S.img a).2, c ∈ afterOf S.img a := fun c hc => (trailSplit_sublist _ _ _).subset hc
  have hRext := recAddrsL_ext S fp (S.fnAt a) (batchK (sufLenC S S.img a) (S.lenOf a)) (afterOf S.img a)
  obtain ⟨hRlt, hReval⟩ := recAddrsL_spec ι hfn hfa (batchK (sufLenC S S.img a) (S.lenOf a)) (afterOf S.img a)
  have hNext := newAddrsL_ext S (S.fnAt a) (posSplitC S S.img a).2
    (recAddrsL S fp (S.fnAt a) (batchK (sufLenC S S.img a) (S.lenOf a)) (afterOf S.img a))
  obtain ⟨-, hNeval⟩ := newAddrsL_spec ι (U := (posSplitC S S.img a).2) hRlt
    (Nat.lt_of_lt_of_le hfa (le_length_of_ext hRext))
  have hext := ext_trans hRext hNext
  have hca := System.codeOf_fnView (ι := ι) (fp := fp) hal
  simp only [srcRunPosC, srcRunPosF, viewF, sufLenC_fnView, posLenC_fnView, posSplitC_fnView, System.lenOf_fnView,
    System.revOf_fnView, System.srcStart_fnView, img_fnView, lenOf_fnView_eq]
  refine Prod.ext ?_ ?_
  · refine (fnView_turnSysF ι hfn hext hal _ _ _ _ fun i hi _ => ?_).symm
    rw [hNeval i hi, fnEval_ext ι hfa hRext, hReval i hi]
    exact ite_pow_mul _ _ _ _ _ (hUC i)
  · show List.map (fun c => turnRecC (fnView ι S fp) a (batchK (sufLenC S S.img a) (S.lenOf a)) c)
        (posSplitC S S.img a).2 ++ _ = _
    rw [List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun c hc => ?_
      have hcl := hC c (hUC c hc)
      simp only [turnRecC, Function.comp_apply, CRecord.map, System.lenOf_fnView, System.revOf_fnView,
        System.srcStart_fnView, hca, System.codeOf_fnView hcl, fnEval_ext ι (hRlt c hcl) hNext, hReval c hcl,
        hUC c hc, ↓reduceIte]
    · split_ifs
      · simp only [List.map_cons, List.map_nil, CRecord.map, List.map_map, hca, fnEval_ext ι hfa hext]
        congr 2
        refine List.map_congr_left fun c hc => ?_
        simp only [Function.comp_apply, System.codeOf_fnView (hC c hc),
          fnEval_ext ι (fnAt_lt_of_fnAll hfn (hC c hc)) hext]
      · rfl

/-- A negative source run of the function program matches the coded run of the function view. -/
theorem srcRunNegF_view {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) {a : ℕ}
    (ha : S.src.getLast? = some a) : srcRunNegC (fnView ι S fp) a = viewF ι (srcRunNegF S fp a) := by
  have haS : a ∈ S.src := List.mem_of_getLast? ha
  have hal : a < S.bands.length := System.lt_length_of_lenOf_pos S (hS.pos a haS)
  have hfa : S.fnAt a < fp.length := fnAt_lt_of_fnAll hfn hal
  have hU : ∀ c ∈ (negSplitC S S.img a).2, c < S.bands.length := fun c hc =>
    System.lt_length_of_lenOf_pos S (hS.pos c (hS.mem_img.mp
      ((afterOf_sublist _ _).subset ((trailSplit_sublist _ _ _).subset hc))))
  have hNext := newAddrsL_ext S (S.fnAt a) (negSplitC S S.img a).2 (bandAddrs S fp)
  obtain ⟨-, hNeval⟩ := newAddrsL_spec ι (U := (negSplitC S S.img a).2) (bandAddrs_lt hfn) hfa
  simp only [srcRunNegC, srcRunNegF, viewF, negSplitC_fnView, System.lenOf_fnView, img_fnView, lenOf_fnView_eq]
  refine Prod.ext ?_ ?_
  · refine (fnView_turnSysNF ι hfn hNext hal _ _ _ _ fun i hi _ hB => ?_).symm
    rw [hNeval i hi, bandAddrs_getD S fp hi]
    simp only [decide_eq_true_eq] at hB
    simp only [bandAddrs, hB, ↓reduceIte]
  · rw [List.map_map]
    refine List.map_congr_left fun c hc => ?_
    simp only [turnRecN, Function.comp_apply, CRecord.map, System.lenOf_fnView, System.revOf_fnView,
      System.srcStart_fnView, System.codeOf_fnView (hU c hc), fnEval_ext ι (fnAt_lt_of_fnAll hfn (hU c hc)) hNext]

/-- The consecutive function moves match the coded consecutive moves of the function view. -/
theorem consecMovesF_view {T : System ℕ} {fp fp' : List (FnNode B)} {b : ℕ}
    (hb : endOf (fnEval ι fp' (T.fnAt b)) = (fnView ι T fp).codeOf b) :
    ∀ (st : ℕ) (D : List ℕ), (consecMovesF T b st D).map (CRecord.map fun f => endOf (fnEval ι fp' f)) =
      consecMovesC (fnView ι T fp) b st D
  | _, [] => rfl
  | st, d :: D => by
      simp only [consecMovesF, consecMovesC, List.map_cons, CRecord.map, hb, System.lenOf_fnView,
        consecMovesF_view hb (st + T.lenOf d) D]

/-- The negative function moves match the coded negative moves of the function view. -/
theorem negMovesF_view {T : System ℕ} {fp fp' : List (FnNode B)} {b : ℕ}
    (hb : endOf (fnEval ι fp' (T.fnAt b)) = (fnView ι T fp).codeOf b) (s0 : ℕ) :
    ∀ D : List ℕ, (negMovesF T b s0 D).map (CRecord.map fun f => endOf (fnEval ι fp' f)) =
      negMovesIC (fnView ι T fp) b s0 D
  | [] => rfl
  | d :: D => by
      simp only [negMovesF, negMovesIC, List.map_cons, CRecord.map, hb, System.lenOf_fnView,
        negMovesF_view hb s0 D, lenOf_fnView_eq]

/-- A positive image run of the function program matches the coded run of the function view. -/
theorem imgRunPosF_view {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) {b : ℕ}
    (hb : S.img.getLast? = some b) : imgRunPosC (fnView ι S fp) b = viewF ι (imgRunPosF S fp b) := by
  have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
  have hbl : b < S.bands.length := System.lt_length_of_lenOf_pos S (hS.pos b hbS)
  have hfb : S.fnAt b < fp.length := fnAt_lt_of_fnAll hfn hbl
  have hUC : ∀ c ∈ (posSplitC S S.src b).2, c ∈ afterOf S.src b := fun c hc => (trailSplit_sublist _ _ _).subset hc
  have hRext := recAddrsR_ext S fp (S.fnAt b) (batchK (sufLenC S S.src b) (S.lenOf b)) (afterOf S.src b)
  obtain ⟨hRlt, hReval⟩ := recAddrsR_spec ι hfn hfb (batchK (sufLenC S S.src b) (S.lenOf b)) (afterOf S.src b)
  have hNext := newAddrsR_ext S (S.fnAt b) (posSplitC S S.src b).2
    (recAddrsR S fp (S.fnAt b) (batchK (sufLenC S S.src b) (S.lenOf b)) (afterOf S.src b))
  obtain ⟨-, hNeval⟩ := newAddrsR_spec ι (U := (posSplitC S S.src b).2) hRlt
    (Nat.lt_of_lt_of_le hfb (le_length_of_ext hRext))
  have hext := ext_trans hRext hNext
  have hcb := System.codeOf_fnView (ι := ι) (fp := fp) hbl
  have hcb' : endOf (fnEval ι (newAddrsR S (S.fnAt b) (posSplitC S S.src b).2
      (recAddrsR S fp (S.fnAt b) (batchK (sufLenC S S.src b) (S.lenOf b)) (afterOf S.src b))).1 (S.fnAt b)) =
      (fnView ι S fp).codeOf b := by rw [hcb, fnEval_ext ι hfb hext]
  simp only [imgRunPosC, imgRunPosF, viewF, sufLenC_fnView, posLenC_fnView, posSplitC_fnView, System.lenOf_fnView,
    System.srcStart_fnView, src_fnView, lenOf_fnView_eq]
  refine Prod.ext ?_ ?_
  · refine (fnView_turnSysFI ι hfn hext hbl _ _ _ _ fun i hi _ => ?_).symm
    rw [hNeval i hi, fnEval_ext ι hfb hRext, hReval i hi]
    exact mul_ite_pow _ _ _ _ _ (hUC i)
  · dsimp only
    rw [List.map_append, consecMovesF_view ι hcb']
    congr 1
    split_ifs
    · simp only [List.map_cons, List.map_nil, CRecord.map, hcb']
    · rfl

/-- A negative image run of the function program matches the coded run of the function view. -/
theorem imgRunNegF_view {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) {b : ℕ}
    (hb : S.img.getLast? = some b) : imgRunNegC (fnView ι S fp) b = viewF ι (imgRunNegF S fp b) := by
  have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
  have hbl : b < S.bands.length := System.lt_length_of_lenOf_pos S (hS.pos b hbS)
  have hfb : S.fnAt b < fp.length := fnAt_lt_of_fnAll hfn hbl
  have hNext := newAddrsR_ext S (S.fnAt b) (negSplitC S S.src b).2 (bandAddrs S fp)
  obtain ⟨-, hNeval⟩ := newAddrsR_spec ι (U := (negSplitC S S.src b).2) (bandAddrs_lt hfn) hfb
  have hcb' : endOf (fnEval ι (newAddrsR S (S.fnAt b) (negSplitC S S.src b).2 (bandAddrs S fp)).1 (S.fnAt b)) =
      (fnView ι S fp).codeOf b := by rw [System.codeOf_fnView hbl, fnEval_ext ι hfb hNext]
  simp only [imgRunNegC, imgRunNegF, viewF, negSplitC_fnView, System.lenOf_fnView, src_fnView, lenOf_fnView_eq]
  refine Prod.ext ?_ ?_
  · refine (fnView_turnSysNFI ι hfn hNext hbl _ _ _ _ fun i hi _ hB => ?_).symm
    rw [hNeval i hi, bandAddrs_getD S fp hi]
    simp only [decide_eq_true_eq] at hB
    simp only [bandAddrs, hB, ↓reduceIte]
  · dsimp only
    rw [negMovesF_view ι hcb']

/-! ## One run step -/

/-- **A run step on addresses, read through the functions, is the run step of the coded system of functions.** -/
theorem rstepF_view {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) :
    rstepC (fnView ι S fp) = (rstepF S fp).map (viewF ι) := by
  have hfall : (cstep (fnView ι S fp)).map (fun x => (x.1, [x.2])) =
      ((step S fp).map fun x => (x.1, x.2.1, [recF x.2.2])).map (viewF ι) := by
    rw [step_fnView ι hS hfn, Option.map_map, Option.map_map]
    congr 1
    funext x
    simp only [Function.comp_apply, viewF, List.map_cons, List.map_nil, toCRec_eq_map]
  unfold rstepC rstepF
  rw [show (fnView ι S fp).src = S.src from rfl, show (fnView ι S fp).img = S.img from rfl, lenOf_fnView_eq,
    show (fnView ι S fp).revOf = S.revOf from funext System.revOf_fnView]
  cases ha : S.src.getLast? with
  | none => exact hfall
  | some a =>
    cases hb : S.img.getLast? with
    | none => exact hfall
    | some b =>
      simp only
      split_ifs with h1 h2 h3 h4
      · rw [Option.map_some, srcRunNegF_view ι hS hfn ha]
      · rw [Option.map_some, srcRunPosF_view ι hS hfn ha]
      · rw [Option.map_some, imgRunNegF_view ι hS hfn hb]
      · rw [Option.map_some, imgRunPosF_view ι hS hfn hb]
      · exact hfall

end SymPlGH.Algorithm.Bands
