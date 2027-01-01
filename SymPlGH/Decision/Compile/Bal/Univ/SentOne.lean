module

public import SymPlGH.Decision.Compile.Bal.Univ.SentSem

/-!
# The sentence of a spanning prefix at one dimension sequence

Lemma 43.1, computing the list. The conclusion of the sentence is the existence of
common coefficients (`holds_concF`), and the sentence holds exactly when the prefix spans at that
dimension sequence (`holds_oneF`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Univ

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest Finset

variable {gs : GenL} {X Y : Word Bool}

/-- **The spanning property at one dimension sequence.** -/
def PrefixAt (gs : GenL) (L : List (List ℕ)) (X Y : Word Bool) {a : ℕ} (ns : Fin a → ℕ) : Prop :=
  ∀ T : Fin a → ℕ → FM, (∀ i, TBoxed (ns i) gs (T i)) →
    ∀ w : Fin a → FM, (∀ i, Boxed (sz (ns i) Y) (sz (ns i) X) (w i)) → FCompat ns gs T X Y w →
      ∃ c : Fin L.length → ℂ, ∀ i,
        w i = ∑ l : Fin L.length, c l • pv (ns i) gs (otab (ns i) gs (T i)) L[l] X Y

/-- The prefix condition `PrefixOK p k` holds exactly when the prefix condition holds at every list
    of at most `k` sizes, each at most `p`. -/
theorem prefixOK_iff (p k : ℕ) (L : List (List ℕ)) :
    PrefixOK p k gs L X Y ↔ ∀ a ≤ k, ∀ ns : Fin a → ℕ, (∀ i, ns i ≤ p) → PrefixAt gs L X Y ns :=
  Iff.rfl

/-- The sum of a mapped range list is the sum over `Fin m`. -/
theorem list_sum_range_fin {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ((List.range m).map f).sum = ∑ l : Fin m, f l := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

/-- A symbolic sum of boxed terms evaluates to the sum of their values. -/
theorem eval_sumS_boxed {r c : ℕ} (z : ℕ → ℝ) (Ss : List SM) (h : ∀ S ∈ Ss, Boxed r c (SM.eval z S)) :
    SM.eval z (sumS r c Ss) = (Ss.map (SM.eval z)).sum := by
  rw [eval_sumS, fbox_of_boxed]
  induction Ss with
  | nil => exact fun _ _ _ => rfl
  | cons S Ss ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h S List.mem_cons_self).add (ih fun S' hS' => h S' (List.mem_cons_of_mem _ hS'))

/-- **The conclusion of the sentence** is the existence of common coefficients. -/
theorem holds_concF (hok : GsOK gs) (z : ℕ → ℝ) (L : List (List ℕ)) (ns : List ℕ) :
    (concF gs X Y L ns).Holds z ↔ ∃ c : Fin L.length → ℂ, ∀ i : Fin ns.length,
      Wz X Y z (ns.getD i 0) i = ∑ l : Fin L.length,
        c l • pv (ns.getD i 0) gs (otab (ns.getD i 0) gs (Tz gs z (ns.getD i 0) i)) L[l] X Y := by
  have key : ∀ Lc : List ℝ, Lc.length = 2 * L.length →
      ((andF ((List.range ns.length).map fun i =>
        eqF (sz (ns.getD i 0) Y) (sz (ns.getD i 0) X) (wS X Y L.length (ns.getD i 0) i)
          (sumS (sz (ns.getD i 0) Y) (sz (ns.getD i 0) X) ((List.range L.length).map fun l =>
            scaleS (sz (ns.getD i 0) Y) (sz (ns.getD i 0) X) (CP.var l)
              (pvS gs X Y (ns.getD i 0) (VS gs L.length (ns.getD i 0) i) (L.getD l [])))))).Holds
          (prepend Lc z) ↔
        ∀ i : Fin ns.length, Wz X Y z (ns.getD i 0) i = ∑ l : Fin L.length,
          CP.unknown (prepend Lc z) l •
            pv (ns.getD i 0) gs (otab (ns.getD i 0) gs (Tz gs z (ns.getD i 0) i)) L[l] X Y) := by
    intro Lc hLc
    have hpv : ∀ (i : ℕ) (l : ℕ), SM.eval (prepend Lc z)
        (pvS gs X Y (ns.getD i 0) (VS gs L.length (ns.getD i 0) i) (L.getD l [])) =
          pv (ns.getD i 0) gs (otab (ns.getD i 0) gs (Tz gs z (ns.getD i 0) i)) (L.getD l []) X Y := by
      intro i l
      rw [eval_pvS, eval_VS]
      congr 2
      funext g
      exact eval_tS_shift Lc z _ _ i g hLc
    have hb : ∀ (i : ℕ) (l : ℕ), Boxed (sz (ns.getD i 0) Y) (sz (ns.getD i 0) X)
        (pv (ns.getD i 0) gs (otab (ns.getD i 0) gs (Tz gs z (ns.getD i 0) i)) (L.getD l []) X Y) :=
      fun i l => pv_boxed (otab_boxed hok (tBoxed_Tz z _ i)) _ X Y
    rw [holds_andF]
    constructor
    · intro h i
      have e := h _ (List.mem_map.2 ⟨i, List.mem_range.2 i.isLt, rfl⟩)
      rw [eqF_boxed_iff (by rw [eval_wS_shift Lc z _ _ _ hLc]; exact boxed_Wz z _ _)
        (by rw [eval_sumS]; exact boxed_fbox _ _ _), eval_wS_shift Lc z _ _ _ hLc,
        eval_sumS_boxed _ _ (by
          intro S hS
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 hS
          rw [eval_scaleS]; exact (boxed_fbox _ _ _).smul _)] at e
      rw [e, List.map_map, list_sum_range_fin]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Function.comp_apply, eval_scaleS, CP.eval_var, hpv, fbox_of_boxed (hb _ _)]
      rw [List.getD_eq_getElem _ _ l.isLt]
      rfl
    · intro h φ hφ
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hφ
      have hi' := List.mem_range.1 hi
      rw [eqF_boxed_iff (by rw [eval_wS_shift Lc z _ _ _ hLc]; exact boxed_Wz z _ _)
        (by rw [eval_sumS]; exact boxed_fbox _ _ _), eval_wS_shift Lc z _ _ _ hLc,
        eval_sumS_boxed _ _ (by
          intro S hS
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 hS
          rw [eval_scaleS]; exact (boxed_fbox _ _ _).smul _)]
      rw [h ⟨i, hi'⟩, List.map_map, list_sum_range_fin]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Function.comp_apply, eval_scaleS, CP.eval_var, hpv, fbox_of_boxed (hb _ _)]
      rw [List.getD_eq_getElem _ _ l.isLt]
      rfl
  rw [concF, holds_exN]
  constructor
  · rintro ⟨Lc, hLc, h⟩
    exact ⟨fun l => CP.unknown (prepend Lc z) l, (key Lc hLc).1 h⟩
  · rintro ⟨c, hc⟩
    obtain ⟨Lc, hLc, hu⟩ := exists_block L.length fun l => if h : l < L.length then c ⟨l, h⟩ else 0
    refine ⟨Lc, hLc, (key Lc hLc).2 fun i => ?_⟩
    rw [hc i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hu z l l.isLt, dite_of l.isLt]

end SymPlGH.Decision.Compile.Bal.Univ
