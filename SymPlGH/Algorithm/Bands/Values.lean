module

public import SymPlGH.Algorithm.Bands.IdsRun

/-!
# Operation 2: values carried along the orbits

Section 14 (operation 2 of the reduction: when in each orbit some transition sets the value to a
specified constant and every other transition carries it by its function, the straight-line word of the values in
coordinate order, with `v(πx) = T_A(v(x))` on a band `A`). The value word is rebuilt from the records of the reduction,
newest first (`valRec`): a deleted interval reads the function of the recorded band on the slice it comes from, an
isolated interval repeats the constant value of its function (`valueWord`). When every orbit passes a constant
transition, the value word solves the equations (`valueWord_spec`); the algorithm never solves a fixed-point equation:
the constant of an isolated interval is the function of its band applied to any value.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

section Abstract

variable {V : Type} {f : ℕ → ℕ} {M M' : ℕ}

/-- **A value word** of a permutation `f` of `[0, M)` with functions `T`: one value per coordinate, the value at the
image of every coordinate the function of the coordinate at its value. -/
structure ValsOK (f : ℕ → ℕ) (M : ℕ) (T : ℕ → V → V) (w : List V) : Prop where
  len : w.length = M
  solves : ∀ x < M, w[f x]? = w[x]?.map (T x)

/-- Composing optional maps along a path is the optional map of the composite. -/
theorem compAlong_map (g : ℕ → ℕ) (T : ℕ → V → V) (x : ℕ) :
    ∀ n, compAlong g (fun y => Option.map (T y)) x n = Option.map (compAlong g T x n)
  | 0 => by funext o; cases o <;> rfl
  | n + 1 => by
      funext o
      simp only [compAlong, compAlong_map g T x n, Option.map_map]
      rfl

/-- **The reconstruction of a deletion.** -/
theorem valsOK_move (hf : PermOn f M) (hM : M' ≤ M) (hsucc : ∀ d, M' ≤ d → d < M → f d < M')
    {T : ℕ → V → V} {T' : ℕ → V → V} (hT' : ∀ x < M', T' x = compAlong f T x (retTime f M' x))
    {w' w : List V} (hw' : ValsOK (firstReturn f M') M' T' w') (hpre : ∀ x < M', w[x]? = w'[x]?)
    (hlen : w.length = M) (hD : ∀ x < M, M' ≤ f x → w[f x]? = w[x]?.map (T x)) : ValsOK f M T w := by
  have hret : ∀ x < M, ∃ k, f^[k] x < M' := by
    intro x hx
    by_cases h : x < M'
    · exact ⟨0, h⟩
    · exact ⟨1, hsucc x (Nat.le_of_not_lt h) hx⟩
  have hfr := permOn_firstReturn hf hM
  refine ⟨hlen, solvesOn_of_firstReturn hf hM hret (fun y => Option.map (T y)) (fun x => w[x]?) ?_ hD⟩
  intro x hx
  rw [compAlong_map, hpre _ (hfr.lt x hx), hpre _ hx, hw'.solves x hx, hT' x hx]

/-- **The reconstruction of an isolated interval**, whose functions are the constant `c`. -/
theorem valsOK_iso {w₀ : ℕ} (hM : M' + w₀ = M) {ρ : Bool}
    (hin : ∀ t < w₀, f (M' + t) = M' + (if ρ then w₀ - 1 - t else t)) (hpre : ∀ x < M', f x < M')
    {f' : ℕ → ℕ} (hff : ∀ x < M', f' x = f x) {T T' : ℕ → V → V} (hTT : ∀ x < M', T' x = T x) {c : V}
    (hconst : ∀ t < w₀, ∀ v, T (M' + t) v = c) {w' : List V} (hw' : ValsOK f' M' T' w') :
    ValsOK f M T (w' ++ List.replicate w₀ c) := by
  refine ⟨by rw [List.length_append, hw'.len, List.length_replicate, hM], fun x hx => ?_⟩
  by_cases hxL : x < M'
  · rw [List.getElem?_append_left (by rw [hw'.len]; exact hpre x hxL), List.getElem?_append_left
      (by rw [hw'.len]; exact hxL), ← hff x hxL, hw'.solves x hxL, hTT x hxL]
  · obtain ⟨t, ht, rfl⟩ : ∃ t < w₀, x = M' + t := ⟨x - M', by omega, by omega⟩
    have ht' : (if ρ then w₀ - 1 - t else t) < w₀ := by split_ifs <;> omega
    rw [hin t ht, List.getElem?_append_right (by rw [hw'.len]; omega), List.getElem?_append_right
      (by rw [hw'.len]; omega), hw'.len, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      List.getElem?_replicate_of_lt ht', List.getElem?_replicate_of_lt ht, Option.map_some, hconst t ht]

/-- A composite along a portion of an orbit passing a constant function is constant. -/
theorem compAlong_const (g : ℕ → ℕ) (T : ℕ → V → V) (x : ℕ) {i : ℕ} {c : V} (hc : ∀ v, T (g^[i] x) v = c) :
    ∀ n, i < n → ∃ c', ∀ v, compAlong g T x n v = c'
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
      by_cases hin : i = n
      · subst hin
        exact ⟨c, fun v => hc _⟩
      · obtain ⟨c', hc'⟩ := compAlong_const g T x hc n (by omega)
        exact ⟨T (g^[n] x) c', fun v => by simp only [compAlong, hc']⟩

end Abstract

/-! ## The values along a run -/

variable {B : Type}

/-- Every orbit of a reduced system passes a constant transition. -/
def ConstOrbits {V : Type} (ι : B → V → V) (S : System ℕ) (fp : List (FnNode B)) : Prop :=
  ∀ x < S.size, ∃ k c, ∀ v, transFn ι S fp (S.perm^[k] x) v = c

/-- The transitions of a system with a function program extended by further nodes. -/
theorem transFn_ext {V : Type} (ι : B → V → V) {S : System ℕ} (hS : S.WF) {fp fpf : List (FnNode B)}
    (hfn : FnOK S fp) (hext : ∃ e, fpf = fp ++ e) {x : ℕ} (hx : x < S.size) :
    transFn ι S fpf x = transFn ι S fp x := by
  obtain ⟨e, rfl⟩ := hext
  obtain ⟨i, hi, t, ht, rfl⟩ := System.exists_src hS hx
  unfold transFn
  rw [System.band_srcStart_add hS hi ht, fnEval_append _ _ _ (hfn i hi)]

/-- The state of the reconstruction of the value word: the word program and the address of the current word. -/
abbrev ValState := WProg × ℕ

/-- **One record of the reconstruction of the value word.** -/
def valRec (st : ValState) : Record → ValState
  | .iso w _ f =>
      let u := WProg.push st.1 (.unit 0)
      let a := WProg.push u.1 (.app f u.2)
      let q := WProg.rep a.1 a.2 w
      WProg.push q.1 (.cat st.2 q.2)
  | .move l s ρ f =>
      let q := WProg.slice st.1 st.2 s l
      let q' := if ρ then WProg.push q.1 (.rev q.2) else q
      let a := WProg.push q'.1 (.app f q'.2)
      WProg.push a.1 (.cat st.2 a.2)

/-- The values appended by a record to a word `u`. -/
def valPart {V : Type} (val : ℕ → V) (act : ℕ → V → V) (u : List V) : Record → List V
  | .iso w _ f => List.replicate w (act f (val 0))
  | .move l s ρ f => (if ρ then ((u.drop s).take l).reverse else (u.drop s).take l).map (act f)

/-- One value reconstruction step keeps the root address in range, only appends nodes, and appends
    the value part of the record to the word. -/
theorem valRec_spec (st : ValState) (hst : st.2 < st.1.length) (r : Record) :
    (valRec st r).2 < (valRec st r).1.length ∧ (∃ e, (valRec st r).1 = st.1 ++ e) ∧
      ∀ {V : Type} (val : ℕ → V) (act : ℕ → V → V),
        WProg.word val act (valRec st r).1 (valRec st r).2 =
          WProg.word val act st.1 st.2 ++ valPart val act (WProg.word val act st.1 st.2) r := by
  obtain ⟨wp, root⟩ := st
  simp only at hst
  cases r with
  | iso w ρ f =>
      simp only [valRec, valPart]
      have hext1 : ∃ e, (WProg.push (WProg.push wp (.unit 0)).1 (.app f (WProg.push wp (.unit 0)).2)).1 = wp ++ e :=
        WProg.ext_push ⟨_, rfl⟩ _
      obtain ⟨he, hlt, hw⟩ := WProg.rep_spec _ (WProg.push_lt (WProg.push wp (.unit 0)).1
        (.app f (WProg.push wp (.unit 0)).2)) w
      have hext2 : ∃ e, (WProg.rep (WProg.push (WProg.push wp (.unit 0)).1 (.app f (WProg.push wp (.unit 0)).2)).1
          (WProg.push (WProg.push wp (.unit 0)).1 (.app f (WProg.push wp (.unit 0)).2)).2 w).1 = wp ++ e := by
        obtain ⟨e1, he1⟩ := hext1
        obtain ⟨e2, he2⟩ := he
        exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩
      refine ⟨WProg.push_lt _ _, WProg.ext_push hext2 _, fun val act => ?_⟩
      rw [WProg.word_push_last]
      simp only [WNode.read]
      rw [hw, WProg.word_ext _ _ hext2 hst, WProg.word_push_last]
      simp only [WNode.read]
      rw [WProg.word_push_last]
      simp [WNode.read]
  | move l s ρ f =>
      simp only [valRec, valPart]
      obtain ⟨he, hw⟩ := WProg.slice_spec wp root s l
      cases ρ
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have he2 : ∃ e, (WProg.push (WProg.slice wp root s l).1 (.app f (WProg.slice wp root s l).2)).1 = wp ++ e :=
          WProg.ext_push he _
        refine ⟨WProg.push_lt _ _, WProg.ext_push he2 _, fun val act => ?_⟩
        rw [WProg.word_push_last]
        simp only [WNode.read]
        rw [WProg.word_push_last, WProg.word_ext _ _ he2 hst]
        simp only [WNode.read]
        rw [hw]
      · simp only [↓reduceIte]
        have he2 : ∃ e, (WProg.push (WProg.slice wp root s l).1 (.rev (WProg.slice wp root s l).2)).1 = wp ++ e :=
          WProg.ext_push he _
        have he3 : ∃ e, (WProg.push (WProg.push (WProg.slice wp root s l).1 (.rev (WProg.slice wp root s l).2)).1
            (.app f (WProg.push (WProg.slice wp root s l).1 (.rev (WProg.slice wp root s l).2)).2)).1 = wp ++ e :=
          WProg.ext_push he2 _
        refine ⟨WProg.push_lt _ _, WProg.ext_push he3 _, fun val act => ?_⟩
        rw [WProg.word_push_last]
        simp only [WNode.read]
        rw [WProg.word_push_last, WProg.word_ext _ _ he3 hst]
        simp only [WNode.read]
        rw [WProg.word_push_last]
        simp only [WNode.read]
        rw [hw]

/-- **Operation 2 along a run of the reduction.** -/
theorem valsOK_runs {V : Type} (ι : B → V → V) (val : ℕ → V) {S : System ℕ} {fp : List (FnNode B)}
    {rs : List Record} {fpf : List (FnNode B)} (hrun : Runs S fp rs fpf) (hS : S.WF) (hfn : FnOK S fp)
    (hconst : ConstOrbits ι S fp) (st : ValState) (hst : st.2 < st.1.length) (h0 : WProg.wlen st.1 st.2 = 0) :
    (rs.foldl valRec st).2 < (rs.foldl valRec st).1.length ∧
      ValsOK S.perm S.size (transFn ι S fpf)
        (WProg.word val (fnEval ι fpf) (rs.foldl valRec st).1 (rs.foldl valRec st).2) := by
  induction hrun with
  | done S fp hnil =>
      have hsize : S.size = 0 := by simp [System.size, hnil]
      simp only [List.foldl_nil]
      exact ⟨hst, by rw [WProg.length_word, h0, hsize], fun x hx => absurd hx (by omega)⟩
  | step S S' fp fp' r rs fpf hstep hrun' ih =>
      have hextf := hrun'.ext
      obtain ⟨S'', fp'', r', hst', hcase⟩ := System.step_cases hS hfn (by
        intro hnil
        rw [System.step_nil hnil] at hstep
        exact absurd hstep (by simp))
      rw [hstep] at hst'
      simp only [Option.some.injEq, Prod.mk.injEq] at hst'
      obtain ⟨rfl, rfl, rfl⟩ := hst'
      have hfS := System.perm_on hS
      -- the reduced system: well formed, function addresses, constant transitions on every orbit
      have hwf' : S'.WF ∧ FnOK S' fp' ∧ ConstOrbits ι S' fp' := by
        rcases hcase with ⟨w, ρ, f, -, rfl, hfn', hiso⟩ | ⟨l, s, ρ, f, -, hsp⟩
        · refine ⟨hiso.wf, hfn', fun x hx => ?_⟩
          have hpre : ∀ y < S'.size, S.perm y < S'.size := fun y hy => by
            rw [← hiso.perm y hy]; exact System.perm_lt_size hiso.wf hy
          have hiter : ∀ k, S'.perm^[k] x = S.perm^[k] x ∧ S.perm^[k] x < S'.size := by
            intro k
            induction k with
            | zero => exact ⟨rfl, hx⟩
            | succ k ih =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, hiso.perm _ ih.2]
                exact ⟨rfl, hpre _ ih.2⟩
          obtain ⟨k, c, hc⟩ := hconst x (by have := hiso.size; omega)
          refine ⟨k, c, fun v => ?_⟩
          unfold transFn at hc ⊢
          rw [(hiter k).1, hiso.band _ (hiter k).2]
          exact hc v
        · refine ⟨hsp.wf, hsp.fnOK, fun x hx => ?_⟩
          have hM : S'.size ≤ S.size := by have := hsp.size; omega
          obtain ⟨j, c, hc⟩ := hconst x (lt_of_lt_of_le hx hM)
          obtain ⟨k, i, hi, hP⟩ := (exists_along_iff hfS hM (fun y => ∃ c, ∀ v, transFn ι S fp y v = c) hx).mp
            ⟨j, c, hc⟩
          obtain ⟨c₀, hc₀⟩ := hP
          have hiterS' : ∀ k, S'.perm^[k] x = (firstReturn S.perm S'.size)^[k] x ∧ S'.perm^[k] x < S'.size := by
            intro k
            induction k with
            | zero => exact ⟨rfl, hx⟩
            | succ k ih =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1.symm, hsp.perm _ ih.2]
                exact ⟨by rw [ih.1], by rw [← hsp.perm _ ih.2]; exact System.perm_lt_size hsp.wf ih.2⟩
          obtain ⟨c', hc'⟩ := compAlong_const S.perm (transFn ι S fp) _ hc₀ _ hi
          refine ⟨k, c', fun v => ?_⟩
          rw [hsp.fn ι _ (hiterS' k).2, (hiterS' k).1]
          exact hc' v
      obtain ⟨hlt₁, hok₁⟩ := ih hwf'.1 hwf'.2.1 hwf'.2.2
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st₁ := rs.foldl valRec st with hst₁
      obtain ⟨hlt, -, hw⟩ := valRec_spec st₁ hlt₁ r
      refine ⟨hlt, ?_⟩
      rw [hw]
      have hextfp : ∃ e, fpf = fp ++ e := by
        obtain ⟨e, he⟩ := hrun'.ext
        obtain ⟨e', he'⟩ := step_ext hstep
        exact ⟨e' ++ e, by rw [he, he', List.append_assoc]⟩
      have hTS : ∀ x < S.size, transFn ι S fpf x = transFn ι S fp x := fun x hx =>
        transFn_ext ι hS hfn hextfp hx
      rcases hcase with ⟨w, ρ, f, rfl, rfl, hfn', hiso⟩ | ⟨l, s, ρ, f, rfl, hsp⟩
      · -- an isolated interval
        simp only [valPart]
        have hM : S'.size + w = S.size := hiso.size
        have hpre : ∀ x < S'.size, S.perm x < S'.size := by
          intro x hx
          rw [← hiso.perm x hx]
          exact System.perm_lt_size hiso.wf hx
        have hTT : ∀ x < S'.size, transFn ι S' fpf x = transFn ι S fpf x := by
          intro x hx
          unfold transFn
          rw [hiso.band x hx]
        -- the function of the isolated band is constant
        have hcf : ∀ v, fnEval ι fpf f v = fnEval ι fpf f (val 0) := by
          have hw0 := hiso.pos
          obtain ⟨k, c, hc⟩ := hconst S'.size (by omega)
          have hinI : ∀ k, ∃ t' < w, S.perm^[k] (S'.size + 0) = S'.size + t' := by
            intro k
            induction k with
            | zero => exact ⟨0, hw0, rfl⟩
            | succ k ih =>
                obtain ⟨t', ht', e⟩ := ih
                rw [Function.iterate_succ_apply', e, (hiso.inside t' ht').1]
                exact ⟨_, by split_ifs <;> omega, rfl⟩
          obtain ⟨t', ht', e⟩ := hinI k
          rw [Nat.add_zero] at e
          have hf' : ∀ v, fnEval ι fpf f v = c := by
            intro v
            have h1 := hc v
            rw [← hTS (S.perm^[k] S'.size) (by rw [e]; omega)] at h1
            unfold transFn at h1
            rw [e, (hiso.inside t' ht').2] at h1
            exact h1
          intro v
          rw [hf' v, hf' (val 0)]
        refine valsOK_iso hM (fun t ht => (hiso.inside t ht).1) hpre (fun x hx => hiso.perm x hx) hTT
          (fun t ht v => ?_) hok₁
        unfold transFn
        rw [(hiso.inside t ht).2, hcf v]
      · -- a deleted interval
        simp only [valPart]
        have hM : S'.size ≤ S.size := by have := hsp.size; omega
        have hlenW₁ := hok₁.len
        have hslice := hsp.slice
        set W₁ := WProg.word val (fnEval ι fpf) st₁.1 st₁.2 with hW₁
        have hlenPart : ((if ρ then ((W₁.drop s).take l).reverse else (W₁.drop s).take l).map
            (fnEval ι fpf f)).length = l := by
          cases ρ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, List.length_reverse,
            List.length_take, List.length_drop] <;> omega
        have hpartGet : ∀ j < l, ((if ρ then ((W₁.drop s).take l).reverse else (W₁.drop s).take l).map
            (fnEval ι fpf f))[j]? = W₁[s + if ρ then l - 1 - j else j]?.map (fnEval ι fpf f) := by
          intro j hj
          have hlen : ((W₁.drop s).take l).length = l := by
            simp only [List.length_take, List.length_drop]
            omega
          rw [List.getElem?_map]
          congr 1
          cases ρ
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
          · simp only [↓reduceIte]
            rw [List.getElem?_reverse (by rw [hlen]; exact hj), hlen, List.getElem?_take_of_lt (by omega),
              List.getElem?_drop]
        refine valsOK_move hfS hM hsp.succ (T' := transFn ι S' fpf) (fun x hx => ?_)
          ⟨hok₁.len, fun x hx => by rw [← hsp.perm x hx]; exact hok₁.solves x hx⟩ ?_ ?_ ?_
        · -- the reduced functions are the composites
          rw [transFn_ext ι hsp.wf hsp.fnOK hextf hx, hsp.fn ι x hx]
          have hcongr : ∀ n, compAlong S.perm (transFn ι S fp) x n = compAlong S.perm (transFn ι S fpf) x n := by
            intro n
            induction n with
            | zero => rfl
            | succ n ih =>
                funext v
                simp only [compAlong]
                rw [ih, hTS _ (hfS.iterate_lt (lt_of_lt_of_le hx hM) n)]
          exact hcongr _
        · intro x hx
          rw [List.getElem?_append_left (by rw [hlenW₁]; exact hx)]
        · rw [List.length_append, hlenW₁, hlenPart]
          exact hsp.size
        · intro x hx hpx
          obtain ⟨h1, h2, h3, h4⟩ := hsp.pred x hx hpx
          have hxs : x < S'.size := by omega
          have hj : (if ρ then l - 1 - (x - s) else x - s) < l := by split_ifs <;> omega
          rw [h3, List.getElem?_append_right (by rw [hlenW₁]; omega), hlenW₁, Nat.add_sub_cancel_left,
            hpartGet _ hj, List.getElem?_append_left (by rw [hlenW₁]; exact hxs)]
          have hidx : s + (if ρ then l - 1 - (if ρ then l - 1 - (x - s) else x - s) else
              (if ρ then l - 1 - (x - s) else x - s)) = x := by
            split_ifs <;> omega
          rw [hidx]
          unfold transFn
          rw [h4]

/-! ## Operation 2 -/

/-- **The value word** of a system (operation 2): a word program, its root, and the function program read by its
application nodes. -/
def valueWord (S : System B) : WProg × ℕ × List (FnNode B) :=
  (((reduce S).1.foldl valRec ([.nil], 0)).1, ((reduce S).1.foldl valRec ([.nil], 0)).2, (reduce S).2)

namespace System

variable {V : Type}

/-- **The equations of operation 2**: at the image of every coordinate the value is the function of its band at the
value of the coordinate. -/
def Solves (S : System B) (ι : B → V → V) (v : List V) : Prop :=
  ∀ x < S.size, ∀ i b, S.bandAt x = some i → S.fnOf i = some b → v[S.perm x]? = v[x]?.map (ι b)

/-- **Every orbit passes a band whose function is constant** (a reset). -/
def ConstMet (S : System B) (ι : B → V → V) : Prop :=
  ∀ x < S.size, ∃ k i b c, S.bandAt (S.perm^[k] x) = some i ∧ S.fnOf i = some b ∧ ∀ v, ι b v = c

/-- The transitions of the started system are the functions of the bands. -/
theorem transFn_initSys (ι : B → V → V) {S : System B} (hS : S.WF) {fpf : List (FnNode B)}
    (hext : ∃ e, fpf = initFp S ++ e) {x : ℕ} (hx : x < S.size) {i : ℕ} (hi : S.bandAt x = some i) {b : B}
    (hb : S.fnOf i = some b) : transFn ι (initSys S) fpf x = ι b := by
  obtain ⟨j, hj, t, ht, rfl⟩ := exists_src hS hx
  rw [bandAt_srcStart_add hS hj ht, Option.some.injEq] at hi
  subst hi
  have hjL : j < S.bands.length := lt_length_of_lenOf_pos S (hS.pos j hj)
  have hband : (initSys S).band (S.srcStart j + t) = j := by
    unfold band
    rw [bandAt_initSys, bandAt_srcStart_add hS hj ht]
    rfl
  obtain ⟨e, rfl⟩ := hext
  unfold transFn
  rw [hband, fnAt_initSys S hjL, fnEval_append _ _ _ (by rw [initFp, List.length_map]; exact hjL),
    fnEval_initFp _ hjL]
  unfold fnOf at hb
  rw [List.getElem?_eq_getElem hjL, Option.map_some, Option.some.injEq] at hb
  rw [hb]

end System

/-- **Operation 2**: when every orbit passes a band whose function is constant, the value word has one entry per
coordinate and solves the equations. -/
theorem valueWord_spec {V : Type} {S : System B} (hS : S.WF) (ι : B → V → V) (val : ℕ → V) (hmet : S.ConstMet ι) :
    (WProg.word val (fnEval ι (valueWord S).2.2) (valueWord S).1 (valueWord S).2.1).length = S.size ∧
      S.Solves ι (WProg.word val (fnEval ι (valueWord S).2.2) (valueWord S).1 (valueWord S).2.1) := by
  have hrun := runs_reduce hS
  have hconst : ConstOrbits ι (initSys S) (initFp S) := by
    intro x hx
    rw [System.size_initSys] at hx
    obtain ⟨k, i, b, c, hi, hb, hc⟩ := hmet x hx
    refine ⟨k, c, fun v => ?_⟩
    rw [System.perm_initSys, System.transFn_initSys ι hS ⟨[], by simp⟩ ((System.perm_on hS).iterate_lt hx k) hi hb,
      hc v]
  obtain ⟨-, hok⟩ := valsOK_runs ι val hrun hS.initSys (System.fnOK_initSys hS) hconst ([.nil], 0) (by simp)
    (by unfold WProg.wlen WProg.word WProg.wordsFrom; simp [WProg.wordsFrom, WNode.read])
  rw [System.perm_initSys, System.size_initSys] at hok
  refine ⟨hok.len, fun x hx i b hi hb => ?_⟩
  have := hok.solves x hx
  rw [System.transFn_initSys ι hS hrun.ext hx hi hb] at this
  exact this

end SymPlGH.Algorithm.Bands
