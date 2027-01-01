module

public import SymPlGH.Algorithm.Bands.FnRunsView

/-!
# The reduction by run steps on addresses

Section 14, all recorded operations, the partial turns included, polynomially many: a run step on
addresses keeps every address in the program and records addresses there (`rstepF_facts`), and with the functions
forgotten it is the run step of the marked reduction (`rstepF_boolView`). So the reduction by run steps on addresses
with fuel (`rreduceF`) is a run of run steps of the coded system of functions (`rreduceF_sound`), and ends within the
fuel of the marked reduction (`rreduceF_complete`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

variable {B : Type}

/-! ## A single step keeps the addresses in the program -/

/-- Setting one entry of a list of bands to a band with small function address keeps all function
    addresses small. -/
alias forall_set' := SymPlGH.Algorithm.Bands.forall_set

/-- **A step keeps every function address in the program, and records an address there.** -/
theorem step_facts {S S' : System ℕ} {fp fp' : List (FnNode B)} {r : Record} (hS : S.WF) (hfn : FnAll S fp)
    (h : step S fp = some (S', fp', r)) :
    FnAll S' fp' ∧ (∃ e, fp' = fp ++ e) ∧ (recF r).AddrsLt fp.length := by
  unfold step at h
  split at h
  · rename_i a b ha hb
    have haS : a ∈ S.src := List.mem_of_getLast? ha
    have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
    have hfa := fnAt_lt' hS hfn haS
    have hfb := fnAt_lt' hS hfn hbS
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
      exact ⟨hfn, ⟨[], by simp⟩, hfa⟩
    · rw [ite_eq_right h0] at h
      by_cases h1 : S.lenOf b < S.lenOf a
      · rw [ite_eq_left h1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨fun x hx => forall_set' (forall_set' hmono (hlt (S.fnAt a) (by omega))) (hlt fp.length (by omega)) x hx,
          ⟨_, rfl⟩, hfb⟩
      · rw [ite_eq_right h1] at h
        by_cases h2 : S.lenOf a < S.lenOf b
        · rw [ite_eq_left h2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun x hx => forall_set' (forall_set' hmono (hlt (S.fnAt b) (by omega))) (hlt fp.length (by omega))
            x hx, ⟨_, rfl⟩, hfb⟩
        · rw [ite_eq_right h2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun x hx => forall_set' hmono (hlt fp.length (by omega)) x hx, ⟨_, rfl⟩, hfb⟩
  · exact absurd h (by simp)

/-! ## The systems after a run keep the addresses in the program -/

/-- The function turn keeps all function addresses within the program. -/
theorem fnAll_turnSysF {T : System ℕ} {n a L : ℕ} {addrs img : List ℕ} (hfa : T.fnAt a < n)
    (h : ∀ i, i < T.bands.length → addrs.getD i 0 < n) : ∀ bnd ∈ (turnSysF T a L addrs img).bands, bnd.2.2 < n := by
  intro bnd hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  have hi' : i < T.bands.length := by simpa [turnSysF, System.bands] using hi
  simp only [turnSysF, System.bands, List.getElem_mapIdx]
  split_ifs
  · exact hfa
  · exact h i hi'

/-- The function image turn keeps all function addresses within the program. -/
theorem fnAll_turnSysFI {T : System ℕ} {n b L : ℕ} {addrs src : List ℕ} (hfb : T.fnAt b < n)
    (h : ∀ i, i < T.bands.length → addrs.getD i 0 < n) : ∀ bnd ∈ (turnSysFI T b L addrs src).bands, bnd.2.2 < n := by
  intro bnd hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  have hi' : i < T.bands.length := by simpa [turnSysFI, System.bands] using hi
  simp only [turnSysFI, System.bands, List.getElem_mapIdx]
  split_ifs
  · exact hfb
  · exact h i hi'

/-- The negative function turn keeps all function addresses within the program. -/
theorem fnAll_turnSysNF {T : System ℕ} {n a L : ℕ} {Bs : ℕ → Bool} {addrs img : List ℕ}
    (hT : ∀ bnd ∈ T.bands, bnd.2.2 < n) (hfa : T.fnAt a < n) (h : ∀ i, i < T.bands.length → addrs.getD i 0 < n) :
    ∀ bnd ∈ (turnSysNF T a L Bs addrs img).bands, bnd.2.2 < n := by
  intro bnd hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  have hi' : i < T.bands.length := by simpa [turnSysNF, System.bands] using hi
  simp only [turnSysNF, System.bands, List.getElem_mapIdx]
  split_ifs
  · exact hfa
  · exact h i hi'
  · exact hT _ (List.getElem_mem hi')

/-- The negative function image turn keeps all function addresses within the program. -/
theorem fnAll_turnSysNFI {T : System ℕ} {n b L : ℕ} {Bs : ℕ → Bool} {addrs src : List ℕ}
    (hT : ∀ bnd ∈ T.bands, bnd.2.2 < n) (hfb : T.fnAt b < n) (h : ∀ i, i < T.bands.length → addrs.getD i 0 < n) :
    ∀ bnd ∈ (turnSysNFI T b L Bs addrs src).bands, bnd.2.2 < n := by
  intro bnd hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  have hi' : i < T.bands.length := by simpa [turnSysNFI, System.bands] using hi
  simp only [turnSysNFI, System.bands, List.getElem_mapIdx]
  split_ifs
  · exact hfb
  · exact h i hi'
  · exact hT _ (List.getElem_mem hi')

/-- The consecutive function moves only use addresses within the program. -/
theorem consecMovesF_addrs (T : System ℕ) (b : ℕ) {n : ℕ} (hb : T.fnAt b < n) :
    ∀ (st : ℕ) (D : List ℕ), ∀ r ∈ consecMovesF T b st D, r.AddrsLt n
  | _, [] => fun _ hr => absurd hr List.not_mem_nil
  | st, d :: D => fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hb
      · exact consecMovesF_addrs T b hb (st + T.lenOf d) D r hr

/-- The negative function moves only use addresses within the program. -/
theorem negMovesF_addrs (T : System ℕ) (b s0 : ℕ) {n : ℕ} (hb : T.fnAt b < n) :
    ∀ (D : List ℕ), ∀ r ∈ negMovesF T b s0 D, r.AddrsLt n
  | [] => fun _ hr => absurd hr List.not_mem_nil
  | d :: D => fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hb
      · exact negMovesF_addrs T b s0 hb D r hr

/-- The facts of a run step on addresses: the program grows, every address of the system and of the records is in
it. -/
def RunFactsF (S' : System ℕ) (fp fp' : List (FnNode B)) (R : List (CRecord ℕ)) : Prop :=
  FnAll S' fp' ∧ (∃ e, fp' = fp ++ e) ∧ ∀ r ∈ R, r.AddrsLt fp'.length

/-- A positive source run of a well-formed system whose function codes lie in `fp` satisfies the
    run invariants `RunFactsF`. -/
theorem srcRunPosF_facts {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) {a : ℕ}
    (ha : S.src.getLast? = some a) :
    RunFactsF (srcRunPosF S fp a).1 fp (srcRunPosF S fp a).2.1 (srcRunPosF S fp a).2.2 := by
  have haS : a ∈ S.src := List.mem_of_getLast? ha
  have hal : a < S.bands.length := System.lt_length_of_lenOf_pos S (hS.pos a haS)
  have hfa : S.fnAt a < fp.length := fnAt_lt_of_fnAll hfn hal
  have hC : ∀ c ∈ afterOf S.img a, c < S.bands.length := fun c hc =>
    System.lt_length_of_lenOf_pos S (hS.pos c (hS.mem_img.mp ((afterOf_sublist _ _).subset hc)))
  have hUC : ∀ c ∈ (posSplitC S S.img a).2, c ∈ afterOf S.img a := fun c hc => (trailSplit_sublist _ _ _).subset hc
  have hRext := recAddrsL_ext S fp (S.fnAt a) (batchK (sufLenC S S.img a) (S.lenOf a)) (afterOf S.img a)
  have hRlt := (recAddrsL_spec (fun (_ : B) (v : Unit) => v) hfn hfa (batchK (sufLenC S S.img a) (S.lenOf a))
    (afterOf S.img a)).1
  have hNext := newAddrsL_ext S (S.fnAt a) (posSplitC S S.img a).2
    (recAddrsL S fp (S.fnAt a) (batchK (sufLenC S S.img a) (S.lenOf a)) (afterOf S.img a))
  have hNlt := (newAddrsL_spec (fun (_ : B) (v : Unit) => v) (U := (posSplitC S S.img a).2) hRlt
    (Nat.lt_of_lt_of_le hfa (le_length_of_ext hRext))).1
  have hext := ext_trans hRext hNext
  have hle := le_length_of_ext hext
  have hle2 := le_length_of_ext hNext
  refine ⟨fnAll_turnSysF (Nat.lt_of_lt_of_le hfa hle) hNlt, hext, fun r hr => ?_⟩
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    exact Nat.lt_of_lt_of_le (hRlt c (hC c (hUC c hc))) hle2
  · split_ifs at hr
    · rw [List.mem_singleton] at hr
      subst hr
      refine ⟨Nat.lt_of_lt_of_le hfa hle, fun x hx => ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact Nat.lt_of_lt_of_le (fnAt_lt_of_fnAll hfn (hC c hc)) hle
    · exact absurd hr List.not_mem_nil

/-- The invariants established by a negative source run. -/
theorem srcRunNegF_facts {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) {a : ℕ}
    (ha : S.src.getLast? = some a) :
    RunFactsF (srcRunNegF S fp a).1 fp (srcRunNegF S fp a).2.1 (srcRunNegF S fp a).2.2 := by
  have haS : a ∈ S.src := List.mem_of_getLast? ha
  have hal : a < S.bands.length := System.lt_length_of_lenOf_pos S (hS.pos a haS)
  have hfa : S.fnAt a < fp.length := fnAt_lt_of_fnAll hfn hal
  have hU : ∀ c ∈ (negSplitC S S.img a).2, c < S.bands.length := fun c hc =>
    System.lt_length_of_lenOf_pos S (hS.pos c (hS.mem_img.mp
      ((afterOf_sublist _ _).subset ((trailSplit_sublist _ _ _).subset hc))))
  have hNext := newAddrsL_ext S (S.fnAt a) (negSplitC S S.img a).2 (bandAddrs S fp)
  have hNlt := (newAddrsL_spec (fun (_ : B) (v : Unit) => v) (U := (negSplitC S S.img a).2) (bandAddrs_lt hfn)
    hfa).1
  have hle := le_length_of_ext hNext
  refine ⟨fnAll_turnSysNF (fun x hx => Nat.lt_of_lt_of_le (hfn x hx) hle) (Nat.lt_of_lt_of_le hfa hle) hNlt, hNext,
    fun r hr => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
  exact Nat.lt_of_lt_of_le (fnAt_lt_of_fnAll hfn (hU c hc)) hle

/-- A positive image run of a well-formed system whose function codes lie in `fp` satisfies the run
    invariants `RunFactsF`. -/
theorem imgRunPosF_facts {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) {b : ℕ}
    (hb : S.img.getLast? = some b) :
    RunFactsF (imgRunPosF S fp b).1 fp (imgRunPosF S fp b).2.1 (imgRunPosF S fp b).2.2 := by
  have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
  have hbl : b < S.bands.length := System.lt_length_of_lenOf_pos S (hS.pos b hbS)
  have hfb : S.fnAt b < fp.length := fnAt_lt_of_fnAll hfn hbl
  have hRext := recAddrsR_ext S fp (S.fnAt b) (batchK (sufLenC S S.src b) (S.lenOf b)) (afterOf S.src b)
  have hRlt := (recAddrsR_spec (fun (_ : B) (v : Unit) => v) hfn hfb (batchK (sufLenC S S.src b) (S.lenOf b))
    (afterOf S.src b)).1
  have hNext := newAddrsR_ext S (S.fnAt b) (posSplitC S S.src b).2
    (recAddrsR S fp (S.fnAt b) (batchK (sufLenC S S.src b) (S.lenOf b)) (afterOf S.src b))
  have hNlt := (newAddrsR_spec (fun (_ : B) (v : Unit) => v) (U := (posSplitC S S.src b).2) hRlt
    (Nat.lt_of_lt_of_le hfb (le_length_of_ext hRext))).1
  have hext := ext_trans hRext hNext
  have hle := le_length_of_ext hext
  refine ⟨fnAll_turnSysFI (Nat.lt_of_lt_of_le hfb hle) hNlt, hext, fun r hr => ?_⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact consecMovesF_addrs S b (Nat.lt_of_lt_of_le hfb hle) _ _ r hr
  · split_ifs at hr
    · rw [List.mem_singleton] at hr
      subst hr
      refine ⟨Nat.lt_of_lt_of_le hfb hle, fun x hx => ?_⟩
      rw [List.mem_singleton] at hx
      subst hx
      exact Nat.lt_of_lt_of_le hfb hle
    · exact absurd hr List.not_mem_nil

/-- The invariants established by a negative image run. -/
theorem imgRunNegF_facts {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) {b : ℕ}
    (hb : S.img.getLast? = some b) :
    RunFactsF (imgRunNegF S fp b).1 fp (imgRunNegF S fp b).2.1 (imgRunNegF S fp b).2.2 := by
  have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
  have hbl : b < S.bands.length := System.lt_length_of_lenOf_pos S (hS.pos b hbS)
  have hfb : S.fnAt b < fp.length := fnAt_lt_of_fnAll hfn hbl
  have hNext := newAddrsR_ext S (S.fnAt b) (negSplitC S S.src b).2 (bandAddrs S fp)
  have hNlt := (newAddrsR_spec (fun (_ : B) (v : Unit) => v) (U := (negSplitC S S.src b).2) (bandAddrs_lt hfn)
    hfb).1
  have hle := le_length_of_ext hNext
  exact ⟨fnAll_turnSysNFI (fun x hx => Nat.lt_of_lt_of_le (hfn x hx) hle) (Nat.lt_of_lt_of_le hfb hle) hNlt, hNext,
    negMovesF_addrs S b _ (Nat.lt_of_lt_of_le hfb hle) _⟩

/-- **A run step on addresses grows the program, and keeps every address of the system and of the records in it.** -/
theorem rstepF_facts {S S' : System ℕ} {fp fp' : List (FnNode B)} {R : List (CRecord ℕ)} (hS : S.WF)
    (hfn : FnAll S fp) (h : rstepF S fp = some (S', fp', R)) : RunFactsF S' fp fp' R := by
  have hsingle : ∀ x : System ℕ × List (FnNode B) × Record, step S fp = some x →
      (x.1, x.2.1, [recF x.2.2]) = (S', fp', R) → RunFactsF S' fp fp' R := by
    intro x hx he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨h1, h2, h3⟩ := step_facts hS hfn hx
    refine ⟨h1, h2, fun r hr => ?_⟩
    rw [List.mem_singleton.mp hr]
    exact h3.mono (le_length_of_ext h2)
  unfold rstepF at h
  split at h
  · rename_i a b ha hb
    by_cases h1 : a ≠ b ∧ S.lenOf b < S.lenOf a
    · rw [ite_eq_left h1, Option.some.injEq] at h
      by_cases hra : S.revOf a = true
      · rw [ite_eq_left hra] at h
        have := srcRunNegF_facts hS hfn ha
        rw [h] at this
        exact this
      · rw [ite_eq_right hra] at h
        have := srcRunPosF_facts hS hfn ha
        rw [h] at this
        exact this
    · rw [ite_eq_right h1] at h
      by_cases h2 : a ≠ b ∧ S.lenOf a < S.lenOf b
      · rw [ite_eq_left h2, Option.some.injEq] at h
        by_cases hrb : S.revOf b = true
        · rw [ite_eq_left hrb] at h
          have := imgRunNegF_facts hS hfn hb
          rw [h] at this
          exact this
        · rw [ite_eq_right hrb] at h
          have := imgRunPosF_facts hS hfn hb
          rw [h] at this
          exact this
      · rw [ite_eq_right h2] at h
        obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
        exact hsingle x hx he
  · obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
    exact hsingle x hx he

/-! ## Well-formedness and the codes forgotten -/

/-- The trivial functions, to read a system of addresses for its shape alone. -/
def unitFns : B → Unit → Unit := fun _ v => v

/-- The Boolean view of the function view of a system is the Boolean view of the system. -/
theorem boolView_fnView {V : Type} (ι : B → V → V) (S : System ℕ) (fp : List (FnNode B)) :
    boolView (fnView ι S fp) = boolView S := by
  unfold boolView fnView
  simp only [System.bands, System.src, System.img, List.map_map]
  rfl

/-- A run step on addresses sends a well-formed system to a well-formed system. -/
theorem rstepF_wf {S S' : System ℕ} {fp fp' : List (FnNode B)} {R : List (CRecord ℕ)} (hS : S.WF)
    (hfn : FnAll S fp) (h : rstepF S fp = some (S', fp', R)) : S'.WF := by
  have hv := rstepF_view unitFns hS hfn
  rw [h, Option.map_some] at hv
  exact System.WF.of_fnView unitFns (rstepC_wf (hS.fnView (ι := unitFns) (fp := fp)) hv)

/-- Mapping the codes of a record does not change its Boolean record. -/
theorem toMRecB_map {M N : Type} (f : M → N) (r : CRecord M) : toMRecB (r.map f) = toMRecB r := by
  cases r with
  | iso => rfl
  | move => rfl
  | batch k t sl img =>
      simp only [CRecord.map, toMRecB, List.map_map]
      rfl

/-- **With the codes forgotten, a run step on addresses is the run step of the marked reduction.** -/
theorem rstepF_boolView {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) :
    rstep (boolView S) = (rstepF S fp).map fun x => (boolView x.1, x.2.2.map toMRecB) := by
  have h := rstepC_boolView (fnView unitFns S fp)
  rw [boolView_fnView, rstepF_view unitFns hS hfn, Option.map_map] at h
  rw [h]
  congr 1
  funext x
  simp only [Function.comp_apply, viewF, boolView_fnView, List.map_map]
  congr 1
  exact List.map_congr_left fun r _ => toMRecB_map _ r

/-! ## The reduction with fuel -/

/-- **The reduction by run steps on addresses**, with fuel: the records, newest first, and the function program. -/
def rreduceF : ℕ → System ℕ → List (FnNode B) → Option (List (CRecord ℕ) × List (FnNode B))
  | 0, _, _ => none
  | fuel + 1, S, fp =>
      match rstepF S fp with
      | none => some ([], fp)
      | some (S', fp', R) => (rreduceF fuel S' fp').map fun x => (x.1 ++ R, x.2)

/-- A well-formed system whose function step returns `none` has empty source. -/
theorem rstepF_none {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) (h : rstepF S fp = none) :
    S.src = [] := by
  have hb := rstepF_boolView hS hfn
  rw [h] at hb
  exact rstep_none hS.boolView hb

/-- **The reduction on addresses is a run of run steps of the coded system of functions.** -/
theorem rreduceF_sound {V : Type} (ι : B → V → V) : ∀ (fuel : ℕ) (S : System ℕ) (fp : List (FnNode B))
    (rs : List (CRecord ℕ)) (fpf : List (FnNode B)), S.WF → FnAll S fp → rreduceF fuel S fp = some (rs, fpf) →
      (∃ e, fpf = fp ++ e) ∧ (∀ r ∈ rs, r.AddrsLt fpf.length) ∧
        CRRuns (fnView ι S fp) (rs.map (CRecord.map fun f => endOf (fnEval ι fpf f)))
  | 0, _, _, _, _, _, _, h => absurd h (by simp [rreduceF])
  | fuel + 1, S, fp, rs, fpf, hS, hfn, h => by
      unfold rreduceF at h
      cases hst : rstepF S fp with
      | none =>
          rw [hst] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨⟨[], by simp⟩, fun r hr => absurd hr List.not_mem_nil,
            CRRuns.done _ (rstepF_none hS hfn hst)⟩
      | some x =>
          obtain ⟨S', fp', R⟩ := x
          rw [hst] at h
          obtain ⟨⟨rs', fpf'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hfn', hext, hR⟩ := rstepF_facts hS hfn hst
          obtain ⟨hext', hrs', hrun⟩ := rreduceF_sound ι fuel S' fp' rs' fpf' (rstepF_wf hS hfn hst) hfn' h'
          refine ⟨ext_trans hext hext', fun r hr => ?_, ?_⟩
          · rcases List.mem_append.mp hr with hr | hr
            · exact hrs' r hr
            · exact (hR r hr).mono (le_length_of_ext hext')
          · have hmap : R.map (CRecord.map fun f => endOf (fnEval ι fpf' f)) =
                R.map (CRecord.map fun f => endOf (fnEval ι fp' f)) :=
              List.map_congr_left fun r hr => CRecord.map_ext ι (hR r hr) hext'
            rw [List.map_append, hmap]
            refine CRRuns.step _ _ _ _ ?_ hrun
            rw [rstepF_view ι hS hfn, hst]
            rfl

/-- **The reduction on addresses ends with the marked reduction of its shape.** -/
theorem rreduceF_boolView : ∀ (fuel : ℕ) (S : System ℕ) (fp : List (FnNode B)), S.WF → FnAll S fp →
    (rreduceF fuel S fp).map (fun x => x.1.map toMRecB) = rreduce fuel (boolView S)
  | 0, _, _, _, _ => rfl
  | fuel + 1, S, fp, hS, hfn => by
      unfold rreduceF rreduce
      rw [rstepF_boolView hS hfn]
      cases hst : rstepF S fp with
      | none => rfl
      | some x =>
          obtain ⟨S', fp', R⟩ := x
          obtain ⟨hfn', -, -⟩ := rstepF_facts hS hfn hst
          simp only [Option.map_some]
          rw [← rreduceF_boolView fuel S' fp' (rstepF_wf hS hfn hst) hfn', Option.map_map, Option.map_map]
          congr 1
          funext y
          simp only [Function.comp_apply, List.map_append]

/-- The fuel of the reduction of a system by run steps. -/
def fuelF (S : System ℕ) : ℕ := rFuel (S.size + 1) S.src.length

/-- **The reduction on addresses ends within its fuel.** -/
theorem rreduceF_complete {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) :
    ∃ x, rreduceF (fuelF S) S fp = some x := by
  obtain ⟨rs, hrs, -⟩ := rreduce_spec hS.boolView
  have h := rreduceF_boolView (fuelF S) S fp hS hfn
  rw [show fuelF S = rFuel ((boolView S).size + 1) (boolView S).src.length by
    rw [size_boolView]; rfl, hrs] at h
  rw [show fuelF S = rFuel ((boolView S).size + 1) (boolView S).src.length by rw [size_boolView]; rfl]
  cases hF : rreduceF (rFuel ((boolView S).size + 1) (boolView S).src.length) S fp with
  | none => rw [hF] at h; exact absurd h (by simp)
  | some x => exact ⟨x, rfl⟩

end SymPlGH.Algorithm.Bands
