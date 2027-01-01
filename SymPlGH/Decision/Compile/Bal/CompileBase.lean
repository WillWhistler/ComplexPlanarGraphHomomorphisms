module

public import SymPlGH.Decision.Compile.Bal.SymList
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Equalities, memberships and map tests as formulas

Theorem 45.2 and Section 43. In a model whose flat
matrices are the values of the symbolic matrices, an equality of two maps is one equality formula of
their symbolic readings (`Model.eq_iff_holds`), membership of a map in the span of a list of maps is
one membership formula (`Model.mem_span_iff_holds`), and the map test of a matrix of the list
between two words — its sizes are those of the words, the projections fix it and it intertwines the
actions of the reference at both ends — is one formula (`Shape.slotF`, `Model.slotOK_iff`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest

/-- A vector lies in the span of a list exactly when it is a linear combination of the listed
    vectors. -/
theorem mem_span_list_iff {M : Type*} [AddCommGroup M] [Module ℂ M] (ts : List M) (f : M) :
    f ∈ Submodule.span ℂ {g | g ∈ ts} ↔
      ∃ c : ℕ → ℂ, f = ∑ t ∈ Finset.range ts.length, c t • ts.getD t 0 := by
  have hset : {g | g ∈ ts} = Set.range fun t : Fin ts.length => ts.get t := by
    ext g; simp [List.mem_iff_get]
  rw [hset, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun t => if h : t < ts.length then c ⟨t, h⟩ else 0, ?_⟩
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [t.isLt, List.getD_eq_getElem]
  · rintro ⟨c, rfl⟩
    refine ⟨fun t => c t, ?_⟩
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [t.isLt, List.getD_eq_getElem]

namespace Shape

variable (s : Shape) (Ms : ℕ → SM)

/-- Equality of two symbolic maps `lX → lY`. -/
def eqAt (lX lY : List ℕ) (S T : SM) : RFormula := eqF (s.csz lY) (s.csz lX) S T

/-- Membership of a symbolic map `lX → lY` in the span of a list. -/
def memAt (lX lY : List ℕ) (S : SM) (Ts : List SM) : RFormula := memF (s.csz lY) (s.csz lX) S Ts

/-- **The map test** of the matrix `k` of the list between the code lists `lX`, `lY`. -/
def slotF (lX lY : List ℕ) (k : ℕ) : RFormula :=
  if s.rows k = s.csz lY ∧ s.cols k = s.csz lX then
    andF ([s.eqAt lX lY (s.scomp lX lY lY (s.sP Ms lY) (Ms k)) (Ms k),
        s.eqAt lX lY (s.scomp lX lX lY (Ms k) (s.sP Ms lX)) (Ms k)] ++
      (List.range s.kdim).flatMap fun i =>
        [s.eqAt lX lY (s.scomp lX lX lY (Ms k) (s.sLl Ms lX i)) (s.scomp lX lY lY (s.sLl Ms lY i) (Ms k)),
         s.eqAt lX lY (s.scomp lX lX lY (Ms k) (s.sRl Ms lX i)) (s.scomp lX lY lY (s.sRl Ms lY i) (Ms k))])
  else .ff

end Shape

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A) {Ms : ℕ → SM} {y : ℕ → ℝ}

/-- The reading of a map between objects with inner letter lists is boxed to their sizes. -/
theorem boxed_read {X Y : M.C} (f : X ⟶ Y) {lX lY : List ℕ} (hX : M.r.ol X = lX) (hY : M.r.ol Y = lY)
    (iX : s.Inner lX := by inner_codes) (iY : s.Inner lY := by inner_codes) :
    Boxed (s.csz lY) (s.csz lX) (M.r.read f) := by
  have h := M.r.boxed f
  rw [BoxL, hX, hY, M.szL_r iX, M.szL_r iY] at h
  exact h

/-- **Equalities of maps are equality formulas** of their symbolic readings. -/
theorem eq_iff_holds {X Y : M.C} {lX lY : List ℕ} (hX : M.r.ol X = lX) (hY : M.r.ol Y = lY)
    {f g : X ⟶ Y} {S T : SM} (hS : SM.eval y S = M.r.read f) (hT : SM.eval y T = M.r.read g)
    (iX : s.Inner lX := by inner_codes) (iY : s.Inner lY := by inner_codes) :
    f = g ↔ (s.eqAt lX lY S T).Holds y := by
  rw [Shape.eqAt, holds_eqF, hS, hT, fbox_of_boxed (M.boxed_read f hX hY),
    fbox_of_boxed (M.boxed_read g hX hY)]
  exact ⟨fun h => h ▸ rfl, fun h => M.r.read_injective h⟩

/-- **Listed memberships are membership formulas** of the symbolic readings. -/
theorem mem_span_iff_holds {X Y : M.C} {lX lY : List ℕ} (hX : M.r.ol X = lX) (hY : M.r.ol Y = lY)
    {f : X ⟶ Y} {ts : List (X ⟶ Y)} {S : SM} {Ts : List SM} (hS : SM.eval y S = M.r.read f)
    (hT : Ts.map (SM.eval y) = ts.map M.r.read) (iX : s.Inner lX := by inner_codes)
    (iY : s.Inner lY := by inner_codes) :
    f ∈ Submodule.span ℂ {g | g ∈ ts} ↔ (s.memAt lX lY S Ts).Holds y := by
  have hlen : Ts.length = ts.length := by simpa using congrArg List.length hT
  have hget : ∀ t, SM.eval y (Ts.getD t []) = M.r.read (ts.getD t 0) := by
    intro t
    by_cases ht : t < ts.length
    · have := congrArg (fun l => l.getD t 0) hT
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at this
      rw [List.getD_eq_getElem _ _ (hlen ▸ ht), List.getD_eq_getElem _ _ ht]
      simpa [List.getElem?_eq_getElem (hlen ▸ ht), List.getElem?_eq_getElem ht] using this
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega), eval_nil,
        M.r.read_zero]
  rw [mem_span_list_iff, Shape.memAt, holds_memF, hlen]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    rw [hS, fbox_of_boxed (M.boxed_read _ hX hY), M.r.read_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [M.r.read_smul, hget, fbox_of_boxed (M.boxed_read _ hX hY)]
  · rintro ⟨c, hc⟩
    refine ⟨c, M.r.read_injective ?_⟩
    rw [hS, fbox_of_boxed (M.boxed_read _ hX hY)] at hc
    rw [hc, M.r.read_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [M.r.read_smul, hget, fbox_of_boxed (M.boxed_read _ hX hY)]

/-- The equality formula of two symbolic matrices holds exactly when their boxed values are equal. -/
theorem holds_eqAt_flat {lX lY : List ℕ} {S T : SM} {F G : FM} (hS : SM.eval y S = F)
    (hT : SM.eval y T = G) (hF : Boxed (s.csz lY) (s.csz lX) F) (hG : Boxed (s.csz lY) (s.csz lX) G) :
    (s.eqAt lX lY S T).Holds y ↔ F = G := by
  rw [Shape.eqAt, holds_eqF, hS, hT, fbox_of_boxed hF, fbox_of_boxed hG]

/-- **The map test is one formula.** -/
theorem slotOK_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {X Y : M.C} {lX lY : List ℕ}
    (hX : M.r.ol X = lX) (hY : M.r.ol Y = lY) (hneX : lX ≠ []) (hneY : lY ≠ []) (k : ℕ)
    (iX : s.Inner lX := by inner_codes) (iY : s.Inner lY := by inner_codes) :
    (s.rows k = s.csz lY ∧ s.cols k = s.csz lX ∧ ∃ f : X ⟶ Y, M.r.read f = s.mat A k) ↔
      (s.slotF Ms lX lY k).Holds y := by
  unfold Shape.slotF
  by_cases hsz : s.rows k = s.csz lY ∧ s.cols k = s.csz lX
  · rw [ite_of hsz, holds_andF]
    have hb : Boxed (s.csz lY) (s.csz lX) (s.mat A k) :=
      (boxed_fbox _ _ _).of_eq hsz.1 hsz.2
    have bm : ∀ (n : ℕ) (F G : FM), Boxed (s.csz lY) (s.csz lX) (fmul (s.csz lY) n (s.csz lX) F G) :=
      fun n F G => boxed_fmul _ _ _ _ _
    have eP₁ : (s.eqAt lX lY (s.scomp lX lY lY (s.sP Ms lY) (Ms k)) (Ms k)).Holds y ↔
        fmul (s.csz lY) (s.csz lY) (s.csz lX) (M.r.fP lY) (s.mat A k) = s.mat A k :=
      holds_eqAt_flat (s := s) (by rw [Shape.scomp, eval_mulS, M.eval_sP hM lY hneY, hM]) (hM k) (bm _ _ _) hb
    have eP₂ : (s.eqAt lX lY (s.scomp lX lX lY (Ms k) (s.sP Ms lX)) (Ms k)).Holds y ↔
        fmul (s.csz lY) (s.csz lX) (s.csz lX) (s.mat A k) (M.r.fP lX) = s.mat A k :=
      holds_eqAt_flat (s := s) (by rw [Shape.scomp, eval_mulS, M.eval_sP hM lX hneX, hM]) (hM k) (bm _ _ _) hb
    have eL : ∀ i < s.kdim,
        (s.eqAt lX lY (s.scomp lX lX lY (Ms k) (s.sLl Ms lX i)) (s.scomp lX lY lY (s.sLl Ms lY i) (Ms k))).Holds y ↔
          fmul (s.csz lY) (s.csz lX) (s.csz lX) (s.mat A k) (M.r.lact lX i) =
            fmul (s.csz lY) (s.csz lY) (s.csz lX) (M.r.lact lY i) (s.mat A k) := fun i hi =>
      holds_eqAt_flat (s := s) (by rw [Shape.scomp, eval_mulS, M.eval_sLl hM hi lX hneX, hM])
        (by rw [Shape.scomp, eval_mulS, M.eval_sLl hM hi lY hneY, hM]) (bm _ _ _) (bm _ _ _)
    have eR : ∀ i < s.kdim,
        (s.eqAt lX lY (s.scomp lX lX lY (Ms k) (s.sRl Ms lX i)) (s.scomp lX lY lY (s.sRl Ms lY i) (Ms k))).Holds y ↔
          fmul (s.csz lY) (s.csz lX) (s.csz lX) (s.mat A k) (M.r.ract lX i) =
            fmul (s.csz lY) (s.csz lY) (s.csz lX) (M.r.ract lY i) (s.mat A k) := fun i hi =>
      holds_eqAt_flat (s := s) (by rw [Shape.scomp, eval_mulS, M.eval_sRl hM hi lX hneX, hM])
        (by rw [Shape.scomp, eval_mulS, M.eval_sRl hM hi lY hneY, hM]) (bm _ _ _) (bm _ _ _)
    have hk : M.r.dim M.r.u = s.kdim := by rw [M.u_eq, M.dim_zero]
    simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
      or_false]
    constructor
    · rintro ⟨-, -, f, hf⟩ φ hφ
      rcases hφ with (rfl | rfl) | ⟨i, hi, rfl | rfl⟩
      · rw [eP₁, ← hf]
        have := M.r.read_mul_id f
        rwa [mL, hX, hY, M.szL_r iX, M.szL_r iY] at this
      · rw [eP₂, ← hf]
        have := M.r.read_id_mul f
        rwa [mL, hX, hY, M.szL_r iX, M.szL_r iY] at this
      · rw [eL i hi, ← hf]
        have := M.r.read_lact f i (hk ▸ hi)
        rwa [mL, mL, hX, hY, M.szL_r iX, M.szL_r iY] at this
      · rw [eR i hi, ← hf]
        have := M.r.read_ract f i (hk ▸ hi)
        rwa [mL, mL, hX, hY, M.szL_r iX, M.szL_r iY] at this
    · intro h
      refine ⟨hsz.1, hsz.2, M.r.exists_read _ ?_ ?_ ?_ ?_ ?_⟩
      · rw [BoxL, hX, hY, M.szL_r iX, M.szL_r iY]; exact hb
      · rw [mL, hX, hY, M.szL_r iX, M.szL_r iY]; exact eP₁.1 (h _ (Or.inl (Or.inl rfl)))
      · rw [mL, hX, hY, M.szL_r iX, M.szL_r iY]; exact eP₂.1 (h _ (Or.inl (Or.inr rfl)))
      · intro i hi
        rw [mL, mL, hX, hY, M.szL_r iX, M.szL_r iY]
        exact (eL i (hk ▸ hi)).1 (h _ (Or.inr ⟨i, hk ▸ hi, Or.inl rfl⟩))
      · intro i hi
        rw [mL, mL, hX, hY, M.szL_r iX, M.szL_r iY]
        exact (eR i (hk ▸ hi)).1 (h _ (Or.inr ⟨i, hk ▸ hi, Or.inr rfl⟩))
  · rw [ite_of_not hsz]
    simp only [RFormula.Holds, iff_false, not_and]
    exact fun h₁ h₂ _ => hsz ⟨h₁, h₂⟩

end Model

end SymPlGH.Decision.Compile.Bal
