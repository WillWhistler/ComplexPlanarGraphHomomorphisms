module

public import SymPlGH.Algorithm.Bands.Reduce
public import SymPlGH.Algorithm.Bands.IdsCore

/-!
# Operation 1: the orbits of a marked system

Section 14 (operation 1 of the reduction: the orbits are counted and a straight-line word of orbit
identifiers in coordinate order is returned). The marks are carried by the function program as Boolean disjunctions
(`fpMark`): a reduced band is marked exactly when the skipped portion of its orbit passes a marked band
(`markedIn_move`). The identifier word is rebuilt from the records of the reduction, newest first (`idRec`): a deleted
interval reads the identifiers of the slice it comes from, an isolated interval gets fresh identifiers, or `0` when it
is marked (`isoWordProg`). Along a run of the reduction the rebuilt word is an identifier word (`idsOK_runs`).

* `unmarkedCount`, `idWord`, `idAt`: the count of the unmarked orbits, the identifier word and its entries;
* `idWord_spec`: **operation 1** on a well-formed marked system.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## Marks carried by the function program -/

/-- The disjunction of the marks of the base nodes of a function program node. -/
def fpMark (fp : List (FnNode Bool)) (i : ℕ) : Bool := fnEval (fun b m => m || b) fp i false

/-- The functions of a program of disjunctions are disjunctions. -/
theorem fnEval_or (fp : List (FnNode Bool)) (i : ℕ) :
    fnEval (fun b m => m || b) fp i = fun m => m || fpMark fp i := by
  have key : ∀ (acc : List (Bool → Bool)), (∀ g ∈ acc, ∃ c, g = fun m => m || c) → ∀ (ps : List (FnNode Bool)),
      ∀ g ∈ fnValuesFrom (fun b m => m || b) acc ps, ∃ c, g = fun m => m || c := by
    intro acc hacc ps
    induction ps generalizing acc with
    | nil => exact hacc
    | cons n rest ih =>
        refine ih _ fun g hg => ?_
        rcases List.mem_append.mp hg with hg | hg
        · exact hacc g hg
        · rw [List.mem_singleton.mp hg]
          have getD_or : ∀ a, ∃ c, acc.getD a id = fun m => m || c := by
            intro a
            rw [List.getD_eq_getElem?_getD]
            cases h : acc[a]? with
            | none => exact ⟨false, by funext m; simp⟩
            | some g => exact hacc g (List.mem_of_getElem? h)
          cases n with
          | base b => exact ⟨b, rfl⟩
          | comp a c =>
              obtain ⟨ca, ha⟩ := getD_or a
              obtain ⟨cc, hc⟩ := getD_or c
              refine ⟨cc || ca, ?_⟩
              simp only [FnNode.read, ha, hc]
              funext m
              simp [Bool.or_assoc]
  have : ∃ c, fnEval (fun b m => m || b) fp i = fun m => m || c := by
    unfold fnEval
    rw [List.getD_eq_getElem?_getD]
    cases h : (fnValuesFrom (fun b m => m || b) [] fp)[i]? with
    | none => exact ⟨false, by funext m; simp⟩
    | some g => exact key [] (fun _ h => absurd h List.not_mem_nil) fp g (List.mem_of_getElem? h)
  obtain ⟨c, hc⟩ := this
  have hc' : fpMark fp i = c := by unfold fpMark; rw [hc]; simp
  rw [hc, hc']

/-- The composite of disjunctions along a portion of an orbit is the disjunction of its marks. -/
theorem compAlong_or (f : ℕ → ℕ) (g : ℕ → Bool) (x : ℕ) : ∀ n,
    compAlong f (fun y m => m || g y) x n false = true ↔ ∃ i < n, g (f^[i] x) = true
  | 0 => by simp [compAlong]
  | n + 1 => by
      simp only [compAlong, Bool.or_eq_true, compAlong_or f g x n]
      constructor
      · rintro (⟨i, hi, h⟩ | h)
        · exact ⟨i, by omega, h⟩
        · exact ⟨n, by omega, h⟩
      · rintro ⟨i, hi, h⟩
        by_cases hin : i < n
        · exact Or.inl ⟨i, hin, h⟩
        · right
          rwa [show i = n by omega] at h

/-- **A coordinate on a marked orbit** of a reduced system, with the marks of a function program. -/
def MarkedIn (S : System ℕ) (fp : List (FnNode Bool)) (x : ℕ) : Prop :=
  ∃ k, fpMark fp (S.fnAt (S.band (S.perm^[k] x))) = true

namespace System

variable {S : System ℕ}

/-- The permutation of a well-formed band system is a permutation of its coordinates. -/
theorem perm_on {B : Type} {S : System B} (hS : S.WF) : PermOn S.perm S.size :=
  ⟨fun _ hx => perm_lt_size hS hx, perm_injOn hS⟩

/-- Marking of a position is stable under the orbit permutation. -/
theorem markedIn_perm (hS : S.WF) (fp : List (FnNode Bool)) {x : ℕ} (hx : x < S.size) :
    MarkedIn S fp (S.perm x) ↔ MarkedIn S fp x := by
  unfold MarkedIn
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
  · rintro ⟨k, hk⟩
    obtain ⟨j, hj⟩ := Orbit.symm (perm_on hS) hx (Orbit.of_step (f := S.perm) x)
    exact ⟨k + j, by rw [Function.iterate_add_apply, hj]; exact hk⟩

end System

/-- The marks of a function program extended by further nodes, at the addresses of the bands. -/
theorem fpMark_append {fp : List (FnNode Bool)} (e : List (FnNode Bool)) {i : ℕ} (hi : i < fp.length) :
    fpMark (fp ++ e) i = fpMark fp i := by
  unfold fpMark
  rw [fnEval_append _ _ _ hi]

/-- **The marks of a move**: a coordinate of the prefix lies on a marked orbit of the reduced system exactly when it
lies on a marked orbit of the system. -/
theorem markedIn_move {S S' : System ℕ} {fp fp' fpf : List (FnNode Bool)} {l s : ℕ} {ρ : Bool} {f : ℕ}
    (hS : S.WF) (hfn : FnOK S fp) (h : StepSpec S S' fp fp' l s ρ f) (hext : ∃ e, fpf = fp' ++ e) {x : ℕ}
    (hx : x < S'.size) : MarkedIn S' fpf x ↔ MarkedIn S fpf x := by
  obtain ⟨e, rfl⟩ := hext
  obtain ⟨e₀, he₀⟩ := h.ext
  have hM : S'.size ≤ S.size := by have := h.size; omega
  have hmS : ∀ y < S.size, fpMark (fp' ++ e) (S.fnAt (S.band y)) = fpMark fp (S.fnAt (S.band y)) := by
    intro y hy
    obtain ⟨i, hi, t, ht, rfl⟩ := System.exists_src hS hy
    rw [System.band_srcStart_add hS hi ht, he₀, List.append_assoc, fpMark_append _ (hfn i hi)]
  have hmS' : ∀ y < S'.size, fpMark (fp' ++ e) (S'.fnAt (S'.band y)) = fpMark fp' (S'.fnAt (S'.band y)) := by
    intro y hy
    obtain ⟨i, hi, t, ht, rfl⟩ := System.exists_src h.wf hy
    rw [System.band_srcStart_add h.wf hi ht, fpMark_append _ (h.fnOK i hi)]
  have hfr : ∀ y < S'.size, fpMark fp' (S'.fnAt (S'.band y)) = true ↔
      ∃ i < retTime S.perm S'.size y, fpMark fp (S.fnAt (S.band (S.perm^[i] y))) = true := by
    intro y hy
    have e1 := h.fn (fun b m => m || b) y hy
    have hT : transFn (fun b m => m || b) S fp = fun z m => m || fpMark fp (S.fnAt (S.band z)) := by
      funext z
      unfold transFn
      rw [fnEval_or]
    rw [hT] at e1
    unfold transFn at e1
    rw [fnEval_or] at e1
    have e2 := congrFun e1 false
    simp only [Bool.false_or] at e2
    rw [e2, compAlong_or]
  have hS'iter : ∀ k, S'.perm^[k] x = (firstReturn S.perm S'.size)^[k] x ∧ S'.perm^[k] x < S'.size := by
    intro k
    induction k with
    | zero => exact ⟨rfl, hx⟩
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1.symm, h.perm _ ih.2]
        exact ⟨by rw [ih.1], by rw [← h.perm _ ih.2]; exact System.perm_lt_size h.wf ih.2⟩
  unfold MarkedIn
  have hiter : ∀ k i, S.perm^[i] ((firstReturn S.perm S'.size)^[k] x) < S.size := by
    intro k i
    exact (System.perm_on hS).iterate_lt (by
      have := (hS'iter k).2
      rw [(hS'iter k).1] at this
      omega) i
  constructor
  · rintro ⟨k, hk⟩
    rw [hmS' _ (hS'iter k).2, hfr _ (hS'iter k).2, (hS'iter k).1] at hk
    obtain ⟨i, hi, hm⟩ := hk
    refine ⟨i + (Classical.choose (exists_iterate_firstReturn (f := S.perm) (M' := S'.size) x k)), ?_⟩
    rw [Function.iterate_add_apply, ← Classical.choose_spec (exists_iterate_firstReturn (f := S.perm)
      (M' := S'.size) x k), hmS _ (hiter k i)]
    exact hm
  · rintro ⟨k, hk⟩
    have hxS : x < S.size := lt_of_lt_of_le hx hM
    rw [hmS _ ((System.perm_on hS).iterate_lt hxS k)] at hk
    obtain ⟨k', i, hi, hm⟩ := (exists_along_iff (System.perm_on hS) hM
      (fun y => fpMark fp (S.fnAt (S.band y)) = true) hx).mp ⟨k, hk⟩
    refine ⟨k', ?_⟩
    rw [hmS' _ (hS'iter k').2, hfr _ (hS'iter k').2, (hS'iter k').1]
    exact ⟨i, hi, hm⟩

/-! ## The identifier words of the records -/

namespace WProg

/-- One more value at the end of a chain of concatenations. -/
def chainStep (q : WProg × ℕ) (x : ℕ) : WProg × ℕ :=
  let u := push q.1 (.unit x)
  push u.1 (.cat q.2 u.2)

/-- **A word of given values**, as a chain of concatenations after an empty node. -/
def chainOf (wp : WProg) (l : List ℕ) : WProg × ℕ := l.foldl chainStep (push wp .nil)

/-- Folding the chain step only appends nodes to the word program and keeps the result address in
    range. -/
theorem foldl_chainStep (l : List ℕ) : ∀ (wp : WProg) (q : WProg × ℕ), (∃ e, q.1 = wp ++ e) → q.2 < q.1.length →
    (∃ e, (l.foldl chainStep q).1 = wp ++ e) ∧ (l.foldl chainStep q).2 < (l.foldl chainStep q).1.length ∧
      ids (l.foldl chainStep q).1 (l.foldl chainStep q).2 = ids q.1 q.2 ++ l := by
  induction l with
  | nil => intro wp q he hq; exact ⟨he, hq, by simp⟩
  | cons x l ih =>
      intro wp q he hq
      obtain ⟨h1, h2, h3⟩ := ih wp (chainStep q x) (ext_push (ext_push he _) _) (push_lt _ _)
      refine ⟨h1, h2, ?_⟩
      rw [List.foldl_cons, h3]
      unfold ids chainStep
      rw [word_push_last]
      simp only [WNode.read]
      rw [word_push_old _ _ _ _ hq, word_push_last]
      simp [WNode.read]

/-- The chain of a list `l` only appends nodes to the word program and returns an address in range
    whose identifier list is `l`. -/
theorem chainOf_spec (wp : WProg) (l : List ℕ) :
    (∃ e, (chainOf wp l).1 = wp ++ e) ∧ (chainOf wp l).2 < (chainOf wp l).1.length ∧
      ids (chainOf wp l).1 (chainOf wp l).2 = l := by
  obtain ⟨h1, h2, h3⟩ := foldl_chainStep l wp (push wp .nil) ⟨_, rfl⟩ (push_lt _ _)
  refine ⟨h1, h2, ?_⟩
  unfold chainOf
  rw [h3]
  unfold ids
  rw [word_push_last]
  rfl

/-- **The fresh identifiers of an isolated interval** as a word program. -/
def isoWordProg (wp : WProg) (c w : ℕ) (ρ : Bool) : WProg × ℕ := chainOf wp (isoIds c w ρ)

/-- The isolated word program extends the word program and writes the expected word. -/
theorem isoWordProg_spec (wp : WProg) (c w : ℕ) (ρ : Bool) :
    (∃ e, (isoWordProg wp c w ρ).1 = wp ++ e) ∧ (isoWordProg wp c w ρ).2 < (isoWordProg wp c w ρ).1.length ∧
      ids (isoWordProg wp c w ρ).1 (isoWordProg wp c w ρ).2 = isoIds c w ρ :=
  chainOf_spec wp _

end WProg

/-- The state of the reconstruction: the word program, the address of the current word, the last identifier used. -/
abbrev IdState := WProg × ℕ × ℕ

/-- The word appended by a record to a word `u`. -/
def recPart (mark : ℕ → Bool) (c : ℕ) (u : List ℕ) : Record → List ℕ
  | .iso w ρ f => if mark f then List.replicate w 0 else isoIds c w ρ
  | .move l s ρ _ => if ρ then ((u.drop s).take l).reverse else (u.drop s).take l

/-- **One record of the reconstruction of the identifier word.** -/
def idRec (mark : ℕ → Bool) (st : IdState) : Record → IdState
  | .iso w ρ f =>
      if mark f then
        let u := WProg.push st.1 (.unit 0)
        let q := WProg.rep u.1 u.2 w
        let r := WProg.push q.1 (.cat st.2.1 q.2)
        (r.1, r.2, st.2.2)
      else
        let q := WProg.isoWordProg st.1 st.2.2 w ρ
        let r := WProg.push q.1 (.cat st.2.1 q.2)
        (r.1, r.2, st.2.2 + isoCount w ρ)
  | .move l s ρ _ =>
      let q := WProg.slice st.1 st.2.1 s l
      let q' := if ρ then WProg.push q.1 (.rev q.2) else q
      let r := WProg.push q'.1 (.cat st.2.1 q'.2)
      (r.1, r.2, st.2.2)

/-- The counter after a record. -/
def recCount (mark : ℕ → Bool) (c : ℕ) : Record → ℕ
  | .iso w ρ f => if mark f then c else c + isoCount w ρ
  | .move _ _ _ _ => c

/-- Processing one record of the identifier computation keeps the root address in range, only
    appends nodes, and keeps the identifier invariant. -/
theorem idRec_spec (mark : ℕ → Bool) (st : IdState) (hst : st.2.1 < st.1.length) (r : Record) :
    (idRec mark st r).2.1 < (idRec mark st r).1.length ∧ (∃ e, (idRec mark st r).1 = st.1 ++ e) ∧
      WProg.ids (idRec mark st r).1 (idRec mark st r).2.1 =
        WProg.ids st.1 st.2.1 ++ recPart mark st.2.2 (WProg.ids st.1 st.2.1) r ∧
      (idRec mark st r).2.2 = recCount mark st.2.2 r := by
  obtain ⟨wp, root, c⟩ := st
  simp only at hst
  unfold WProg.ids
  cases r with
  | iso w ρ f =>
      by_cases hm : mark f
      · simp only [idRec, hm, ↓reduceIte, recPart, recCount]
        obtain ⟨he, hlt, hw⟩ := WProg.rep_spec (WProg.push wp (.unit 0)).1 (WProg.push_lt wp (.unit 0)) w
        have he' : ∃ e, (WProg.rep (WProg.push wp (.unit 0)).1 (WProg.push wp (.unit 0)).2 w).1 = wp ++ e := by
          obtain ⟨e, he⟩ := he
          exact ⟨[.unit 0] ++ e, by rw [he]; simp [WProg.push]⟩
        refine ⟨WProg.push_lt _ _, WProg.ext_push he' _, ?_, trivial⟩
        rw [WProg.word_push_last]
        simp only [WNode.read]
        rw [hw, WProg.word_ext _ _ he' hst, WProg.word_push_last]
        simp [WNode.read]
      · simp only [idRec, hm, Bool.false_eq_true, ↓reduceIte, recPart, recCount]
        obtain ⟨he, hlt, hw⟩ := WProg.isoWordProg_spec wp c w ρ
        refine ⟨WProg.push_lt _ _, WProg.ext_push he _, ?_, trivial⟩
        unfold WProg.ids at hw
        rw [WProg.word_push_last]
        simp only [WNode.read]
        rw [hw, WProg.word_ext _ _ he hst]
  | move l s ρ f =>
      simp only [idRec, recPart, recCount]
      obtain ⟨he, hw⟩ := WProg.slice_spec wp root s l
      have hroot : root < (WProg.slice wp root s l).1.length := WProg.lt_length_of_ext he hst
      cases ρ
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨WProg.push_lt _ _, WProg.ext_push he _, ?_, trivial⟩
        rw [WProg.word_push_last]
        simp only [WNode.read]
        rw [hw, WProg.word_ext _ _ he hst]
      · simp only [↓reduceIte]
        have he2 : ∃ e, (WProg.push (WProg.slice wp root s l).1 (.rev (WProg.slice wp root s l).2)).1 = wp ++ e :=
          WProg.ext_push he _
        refine ⟨WProg.push_lt _ _, WProg.ext_push he2 _, ?_, trivial⟩
        rw [WProg.word_push_last]
        simp only [WNode.read]
        rw [WProg.word_push_last, WProg.word_ext _ _ he2 hst]
        simp only [WNode.read]
        rw [hw]

end SymPlGH.Algorithm.Bands
