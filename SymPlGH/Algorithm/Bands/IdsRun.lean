module

public import SymPlGH.Algorithm.Bands.Ids

/-!
# Operation 1 along the reduction

Section 14 (operation 1). Along a run of the reduction, the identifier word rebuilt from the records,
newest first, is an identifier word of the system for the marks of the final function program (`idsOK_runs`). At a
well-formed marked system this is **operation 1** (`idWord_spec`): the identifier word has one entry per coordinate,
reads `0` exactly at the coordinates of marked orbits, and its identifiers at the unmarked coordinates are `1, …, d`,
equal exactly on one orbit, with `d = unmarkedCount S` computed from the records alone.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- An identifier word of a map is one of a map agreeing with it on `[0, M)` and keeping `[0, M)`. -/
theorem IdsOK.congr {f g : ℕ → ℕ} {M : ℕ} (hfg : ∀ x < M, f x = g x) (hf : ∀ x < M, f x < M)
    {marked : ℕ → Prop} {w : List ℕ} {lo hi : ℕ} (h : IdsOK f M marked w lo hi) : IdsOK g M marked w lo hi := by
  have hiter : ∀ x < M, ∀ k, f^[k] x = g^[k] x ∧ f^[k] x < M := by
    intro x hx k
    induction k with
    | zero => exact ⟨rfl, hx⟩
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.1, hfg _ ih.2]
        exact ⟨rfl, by rw [← hfg _ ih.2]; exact hf _ ih.2⟩
  refine ⟨h.len, h.le, h.zero, h.range, h.onto, fun x hx y hy hm => ?_⟩
  rw [h.orbit x hx y hy hm]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, (hiter x hx k).1.symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, (hiter x hx k).1⟩

/-- The function program of a step extends that of the system. -/
theorem step_ext {B : Type} {S S' : System ℕ} {fp fp' : List (FnNode B)} {r : Record}
    (h : step S fp = some (S', fp', r)) : ∃ e, fp' = fp ++ e := by
  unfold step at h
  split at h
  · split_ifs at h <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h)
    · exact ⟨[], by simp⟩
    all_goals exact ⟨_, rfl⟩
  · exact absurd h (by simp)

/-- The final function program of a run extends that of its start. -/
theorem Runs.ext {B : Type} {S : System ℕ} {fp : List (FnNode B)} {rs : List Record} {fpf : List (FnNode B)}
    (h : Runs S fp rs fpf) : ∃ e, fpf = fp ++ e := by
  induction h with
  | done => exact ⟨[], by simp⟩
  | step S S' fp fp' r rs fpf hst _ ih =>
      obtain ⟨e, rfl⟩ := ih
      obtain ⟨e', rfl⟩ := step_ext hst
      exact ⟨e' ++ e, by simp⟩

/-- The counter after a fold of the reconstruction. -/
theorem foldl_idRec_count (mark : ℕ → Bool) : ∀ (rs : List Record) (st : IdState), st.2.1 < st.1.length →
    (rs.foldl (idRec mark) st).2.2 = rs.foldl (recCount mark) st.2.2 ∧
      (rs.foldl (idRec mark) st).2.1 < (rs.foldl (idRec mark) st).1.length
  | [], _, hst => ⟨rfl, hst⟩
  | r :: rs, st, hst => by
      obtain ⟨h1, -, -, h4⟩ := idRec_spec mark st hst r
      rw [List.foldl_cons, List.foldl_cons, ← h4]
      exact foldl_idRec_count mark rs _ h1

/-- **Operation 1 along a run of the reduction.** -/
theorem idsOK_runs {S : System ℕ} {fp : List (FnNode Bool)} {rs : List Record} {fpf : List (FnNode Bool)}
    (hrun : Runs S fp rs fpf) (hS : S.WF) (hfn : FnOK S fp) (st : IdState) (hst : st.2.1 < st.1.length)
    (h0 : WProg.ids st.1 st.2.1 = []) :
    (rs.foldl (idRec (fpMark fpf)) st).2.1 < (rs.foldl (idRec (fpMark fpf)) st).1.length ∧
      IdsOK S.perm S.size (MarkedIn S fpf) (WProg.ids (rs.foldl (idRec (fpMark fpf)) st).1
        (rs.foldl (idRec (fpMark fpf)) st).2.1) st.2.2 (rs.foldl (idRec (fpMark fpf)) st).2.2 := by
  induction hrun with
  | done S fp hnil =>
      have hsize : S.size = 0 := by simp [System.size, hnil]
      simp only [List.foldl_nil]
      refine ⟨hst, by simp [h0, hsize], le_rfl, fun x hx => absurd hx (by omega), fun x hx => absurd hx (by omega),
        fun i h1 h2 => absurd h2 (by omega), fun x hx => absurd hx (by omega)⟩
  | step S S' fp fp' r rs fpf hstep hrun' ih =>
      have hextf := hrun'.ext
      obtain ⟨S'', fp'', r', hst', hcase⟩ := System.step_cases hS hfn (by
        intro hnil
        rw [System.step_nil hnil] at hstep
        exact absurd hstep (by simp))
      rw [hstep] at hst'
      simp only [Option.some.injEq, Prod.mk.injEq] at hst'
      obtain ⟨rfl, rfl, rfl⟩ := hst'
      have hwf' : S'.WF ∧ FnOK S' fp' := by
        rcases hcase with ⟨w, ρ, f, -, rfl, hfn', hiso⟩ | ⟨l, s, ρ, f, -, hsp⟩
        · exact ⟨hiso.wf, hfn'⟩
        · exact ⟨hsp.wf, hsp.fnOK⟩
      obtain ⟨hlt₁, hok₁⟩ := ih hwf'.1 hwf'.2
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st₁ := rs.foldl (idRec (fpMark fpf)) st with hst₁
      obtain ⟨hlt, -, hw, hc⟩ := idRec_spec (fpMark fpf) st₁ hlt₁ r
      refine ⟨hlt, ?_⟩
      rw [hw, hc]
      have hfS := System.perm_on hS
      rcases hcase with ⟨w, ρ, f, rfl, rfl, hfn', hiso⟩ | ⟨l, s, ρ, f, rfl, hsp⟩
      · -- an isolated interval
        simp only [recPart, recCount]
        have hM : S'.size + w = S.size := hiso.size
        have hpre : ∀ x < S'.size, S.perm x < S'.size := by
          intro x hx
          rw [← hiso.perm x hx]
          exact System.perm_lt_size hiso.wf hx
        have hiterS : ∀ x < S'.size, ∀ k, S'.perm^[k] x = S.perm^[k] x ∧ S.perm^[k] x < S'.size := by
          intro x hx k
          induction k with
          | zero => exact ⟨rfl, hx⟩
          | succ k ih =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, hiso.perm _ ih.2]
              exact ⟨rfl, hpre _ ih.2⟩
        have hmk : ∀ x < S'.size, MarkedIn S' fpf x ↔ MarkedIn S fpf x := by
          intro x hx
          unfold MarkedIn
          constructor
          · rintro ⟨k, hk⟩
            rw [(hiterS x hx k).1, hiso.band _ (hiterS x hx k).2] at hk
            exact ⟨k, hk⟩
          · rintro ⟨k, hk⟩
            refine ⟨k, ?_⟩
            rw [(hiterS x hx k).1, hiso.band _ (hiterS x hx k).2]
            exact hk
        have hinI : ∀ t < w, ∀ k, ∃ t' < w, S.perm^[k] (S'.size + t) = S'.size + t' := by
          intro t ht k
          induction k with
          | zero => exact ⟨t, ht, rfl⟩
          | succ k ih =>
              obtain ⟨t', ht', e⟩ := ih
              rw [Function.iterate_succ_apply', e, (hiso.inside t' ht').1]
              exact ⟨_, by split_ifs <;> omega, rfl⟩
        have hmi : ∀ t < w, MarkedIn S fpf (S'.size + t) ↔ fpMark fpf f = true := by
          intro t ht
          unfold MarkedIn
          constructor
          · rintro ⟨k, hk⟩
            obtain ⟨t', ht', e⟩ := hinI t ht k
            rw [e, (hiso.inside t' ht').2] at hk
            exact hk
          · intro h
            exact ⟨0, by rw [Function.iterate_zero_apply, (hiso.inside t ht).2]; exact h⟩
        have key := idsOK_iso (f := S.perm) hM (fun t ht => (hiso.inside t ht).1) hpre hmk hmi
          (fun x hx => hiso.perm x hx) hok₁
        by_cases hm : fpMark fpf f = true
        · simp only [hm, ↓reduceIte, Nat.add_zero] at key ⊢
          exact key
        · simp only [hm, Bool.false_eq_true, ↓reduceIte] at key ⊢
          exact key
      · -- a deleted interval
        simp only [recPart, recCount]
        have hM : S'.size ≤ S.size := by have := hsp.size; omega
        have hlenW₁ : (WProg.ids st₁.1 st₁.2.1).length = S'.size := hok₁.len
        have hslice := hsp.slice
        have hpart : ∀ j < l, (if ρ then ((WProg.ids st₁.1 st₁.2.1).drop s |>.take l).reverse
            else ((WProg.ids st₁.1 st₁.2.1).drop s).take l).getD j 0 =
            (WProg.ids st₁.1 st₁.2.1).getD (s + if ρ then l - 1 - j else j) 0 := by
          intro j hj
          have hlen : (((WProg.ids st₁.1 st₁.2.1).drop s).take l).length = l := by
            simp only [List.length_take, List.length_drop]
            omega
          cases ρ
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj,
              List.getElem?_drop]
          · simp only [↓reduceIte]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [hlen]; exact hj),
              hlen, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
        have hpartLen : (if ρ then ((WProg.ids st₁.1 st₁.2.1).drop s |>.take l).reverse
            else ((WProg.ids st₁.1 st₁.2.1).drop s).take l).length = l := by
          cases ρ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_reverse, List.length_take,
            List.length_drop] <;> omega
        refine idsOK_move hfS hM hsp.succ (fun x hx => System.markedIn_perm hS fpf hx)
          (fun x hx => markedIn_move hS hfn hsp hextf hx)
          (hok₁.congr (fun x hx => hsp.perm x hx) (fun x hx => System.perm_lt_size hsp.wf hx)) ?_ ?_ ?_
        · intro x hx
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [hlenW₁]; exact hx)]
        · rw [List.length_append, hlenW₁, hpartLen]
          exact hsp.size
        · intro x hx hpx
          obtain ⟨h1, h2, h3, -⟩ := hsp.pred x hx hpx
          have hxs : x < S'.size := by omega
          rw [h3, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlenW₁]; omega), hlenW₁,
            Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, hpart _ (by split_ifs <;> omega),
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left
            (by rw [hlenW₁]; exact hxs)]
          congr 2
          split_ifs <;> omega

/-! ## Operation 1 -/

/-- The final state of the reconstruction of the identifier word. -/
def idState (S : System Bool) : IdState :=
  (reduce S).1.foldl (idRec (fpMark (reduce S).2)) ([.nil], 0, 0)

/-- **The identifier word** of a marked system (operation 1): a word program and its root. -/
def idWord (S : System Bool) : WProg × ℕ := ((idState S).1, (idState S).2.1)

/-- **The number of unmarked orbits** of a marked system, from the records alone. -/
def unmarkedCount (S : System Bool) : ℕ := (reduce S).1.foldl (recCount (fpMark (reduce S).2)) 0

/-- The identifier of a coordinate. -/
def idAt (S : System Bool) (x : ℕ) : ℕ := (WProg.ids (idWord S).1 (idWord S).2).getD x 0

namespace System

variable {S : System Bool}

/-- The marks of the started system are the marks of the bands. -/
theorem markedIn_initSys (hS : S.WF) {fpf : List (FnNode Bool)} (hext : ∃ e, fpf = initFp S ++ e) (x : ℕ)
    (hx : x < S.size) : MarkedIn (initSys S) fpf x ↔ S.Marked x := by
  have hpt : ∀ y < S.size, fpMark fpf ((initSys S).fnAt ((initSys S).band y)) = S.markAt y := by
    intro y hy
    obtain ⟨i, hi, t, ht, rfl⟩ := exists_src hS hy
    have hiL : i < S.bands.length := lt_length_of_lenOf_pos S (hS.pos i hi)
    have hb : (initSys S).band (S.srcStart i + t) = i := by
      unfold band
      rw [bandAt_initSys, bandAt_srcStart_add hS hi ht]
      rfl
    obtain ⟨e, rfl⟩ := hext
    rw [hb, fnAt_initSys S hiL, fpMark_append _ (by rw [initFp, List.length_map]; exact hiL)]
    unfold fpMark markAt
    rw [fnEval_initFp _ hiL, bandAt_srcStart_add hS hi ht]
    simp [fnOf, List.getElem?_eq_getElem hiL]
  unfold MarkedIn Marked
  rw [perm_initSys]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rwa [hpt _ ((perm_on hS).iterate_lt hx k)] at hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rwa [hpt _ ((perm_on hS).iterate_lt hx k)]⟩

end System

/-- **Operation 1**: the identifier word has one entry per coordinate; the marked coordinates read `0`; two unmarked
coordinates have one identifier exactly on one orbit; the identifiers are `1, …, d` with `d` the number of unmarked
orbits. -/
theorem idWord_spec {S : System Bool} (hS : S.WF) :
    (WProg.ids (idWord S).1 (idWord S).2).length = S.size ∧
    (∀ x < S.size, idAt S x = 0 ↔ S.Marked x) ∧
    (∀ x < S.size, ∀ y < S.size, ¬ S.Marked x → (idAt S x = idAt S y ↔ S.SameOrbit x y)) ∧
    (∀ x < S.size, idAt S x ≤ unmarkedCount S) ∧
    (∀ i, 1 ≤ i → i ≤ unmarkedCount S → ∃ x < S.size, idAt S x = i) := by
  have hrun := runs_reduce hS
  obtain ⟨-, hok⟩ := idsOK_runs hrun hS.initSys (System.fnOK_initSys hS) ([.nil], 0, 0) (by simp)
    (by unfold WProg.ids WProg.word WProg.wordsFrom; simp [WProg.wordsFrom, WNode.read])
  have hcount : (idState S).2.2 = unmarkedCount S :=
    (foldl_idRec_count _ (reduce S).1 ([.nil], 0, 0) (by simp)).1
  have hmk : ∀ x < S.size, MarkedIn (initSys S) (reduce S).2 x ↔ S.Marked x :=
    fun x hx => System.markedIn_initSys hS hrun.ext x hx
  rw [System.perm_initSys, System.size_initSys] at hok
  change IdsOK S.perm S.size _ (WProg.ids (idWord S).1 (idWord S).2) 0 (idState S).2.2 at hok
  rw [hcount] at hok
  refine ⟨hok.len, fun x hx => ?_, fun x hx y hy hm => ?_, fun x hx => ?_, fun i h1 h2 => ?_⟩
  · rw [idAt, hok.zero x hx, hmk x hx]
  · exact hok.orbit x hx y hy (fun h => hm ((hmk x hx).mp h))
  · by_cases hm : S.Marked x
    · rw [idAt, (hok.zero x hx).mpr ((hmk x hx).mpr hm)]
      exact Nat.zero_le _
    · exact (hok.range x hx (fun h => hm ((hmk x hx).mp h))).2
  · exact hok.onto i (by omega) h2

end SymPlGH.Algorithm.Bands
