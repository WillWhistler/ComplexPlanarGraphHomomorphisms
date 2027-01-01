module

public import SymPlGH.Decision.Run.M1Rank
public import SymPlGH.Structure.Lift.ProfileLevels

/-!
# The power of the integer lift decided on a code

Lemma 20.5 and Section 40: one positive `k` is chosen with `F_n(k)≠0` for every active residue on both shores,
and eventual nonvanishing proves termination of the search for the first such `k`. On one shore, `powB c m k`
tests that every active profile is nonzero at `k`, over the residues below the
period. `powB_iff`: on the table of a specialized code this is the shore part of `LiftPower`.
`eventually_powB`: on every admissible code with positive moduli, `powB` holds for all large `k`
(largest-level argument, `eventually_levelSum_ne_zero`), so the search for `k` terminates on every
input.
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic SymPlGH.Structure Filter

namespace M1

/-- `F_n(k)` of the class of `x`: `∑_{x' ∼ x} ξ_{x'}^n L_{x'}^k`. -/
def valN (c : SheetCode) (m : List (List (ℕ × ℕ))) (n k x : ℕ) : NumC :=
  sumN ((List.range c.rows).map fun x' =>
    if propB c x' x then NumC.mul (NumC.npow (phN c m x') n) (NumC.npow (levN c m x') k) else zeroN)

/-- Residue `n` is active at `x`. -/
def activeB (c : SheetCode) (m : List (List (ℕ × ℕ))) (n x : ℕ) : Bool :=
  (List.range c.rows).any fun x'' => !isZ c (profN c m n x x'')

/-- The power test on one shore. -/
def powB (c : SheetCode) (m : List (List (ℕ × ℕ))) (k : ℕ) : Bool :=
  (List.range (Spec.tExp c)).all fun n => (List.range c.rows).all fun x =>
    !activeB c m n x || !isZ c (valN c m n k x)

/-! ### The largest-level argument -/

/-- When some level sum is nonzero, the weighted class sum is nonzero for all large `k`. -/
theorem eventually_classSum (rows : ℕ) (prop : Fin rows → Prop) [DecidablePred prop]
    (ph : Fin rows → ℂ) (lv : Fin rows → ℝ) (hpos : ∀ x, 0 < lv x) (n : ℕ)
    (hact : ∃ x'', (∑ x', if prop x' ∧ lv x' = lv x'' then ph x' ^ n else 0) ≠ 0) :
    ∀ᶠ k : ℕ in atTop, (∑ x', if prop x' then ph x' ^ n * (lv x' : ℂ) ^ k else 0) ≠ 0 := by
  classical
  let S := Finset.univ.image lv
  let a : ℝ → ℂ := fun ℓ => ∑ x', if prop x' ∧ lv x' = ℓ then ph x' ^ n else 0
  have hsum : ∀ k : ℕ, (∑ x', if prop x' then ph x' ^ n * (lv x' : ℂ) ^ k else 0) =
      ∑ ℓ ∈ S, a ℓ * (ℓ : ℂ) ^ k := by
    intro k
    rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := lv)
      (fun x _ => Finset.mem_image_of_mem lv (Finset.mem_univ x))]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp only [a, Finset.sum_mul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x' _ => ?_
    by_cases h1 : prop x' <;> by_cases h2 : lv x' = ℓ <;> simp [h1, h2]
  obtain ⟨x'', hx''⟩ := hact
  have := eventually_levelSum_ne_zero S (fun ℓ hℓ => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hℓ; exact hpos x) a
    ⟨lv x'', Finset.mem_image_of_mem lv (Finset.mem_univ _), hx''⟩
  filter_upwards [this] with k hk
  rwa [hsum]

/-! ### Values on an admissible code -/

section Gen

variable {c : SheetCode} {m : List (List (ℕ × ℕ))} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L)
  (hgood : ∀ (x : Fin c.rows) (y : Fin c.cols),
    NumC.Good (envOf L) (c.entry x y) ∧ NumC.val (envOf L) (c.entry x y) ≠ 0)
  (hpos : ∀ (x : Fin c.rows) (y : Fin c.cols), 0 < (modAt m x y).1 ∧ 0 < (modAt m x y).2)
  (hc : 0 < c.cols)

/-- The real level. -/
noncomputable def lvR (c : SheetCode) (m : List (List (ℕ × ℕ))) (x : ℕ) : ℝ :=
  ∑ y : Fin c.cols, (((modAt m x y).1 : ℝ) / (modAt m x y).2) ^ 2

include hpos in
/-- The level code of a row is defined and has the real level. -/
theorem levN_real (x : Fin c.rows) : NumC.Good (envOf L) (levN c m x) ∧
    NumC.val (envOf L) (levN c m x) = (lvR c m x : ℂ) := by
  obtain ⟨g, v⟩ := sumN_range (envOf L) c.cols (fun y => NumC.npow (ofPair (modAt m x y)) 2)
    (fun y hy => NumC.good_npow _ (good_ofPair _ (hpos x ⟨y, hy⟩).2) _)
  refine ⟨g, ?_⟩
  rw [levN, v, lvR]
  push_cast
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [NumC.val_npow, val_ofPair]

include hpos hc in
/-- Every row level is positive. -/
theorem lvR_pos (x : Fin c.rows) : 0 < lvR c m x :=
  Finset.sum_pos (fun y _ => pow_pos (div_pos (by exact_mod_cast (hpos x y).1)
    (by exact_mod_cast (hpos x y).2)) 2) ⟨⟨0, hc⟩, Finset.mem_univ _⟩

/-- The representative of a row is a row. -/
theorem repN_lt (x : Fin c.rows) : repN c x < c.rows := by
  unfold repN
  cases h : (List.range c.rows).find? (propB c x) with
  | none => exact x.isLt
  | some r => exact List.mem_range.1 (List.mem_of_find?_eq_some h)

include hgood hpos hc in
/-- The phase code of every row is defined. -/
theorem phN_good (x : Fin c.rows) : NumC.Good (envOf L) (phN c m x) := by
  set r : Fin c.rows := ⟨repN c x, repN_lt x⟩
  have g1 := hgood x ⟨0, hc⟩
  have g2 := hgood r ⟨0, hc⟩
  unfold phN
  refine NumC.good_mul _ (NumC.good_mul _ g1.1 (good_ofPair _ (hpos r ⟨0, hc⟩).2))
    (NumC.good_inv _ ?_)
  rw [NumC.val_mul, val_ofPair]
  refine mul_ne_zero g2.2 (div_ne_zero ?_ ?_)
  · exact_mod_cast (hpos x ⟨0, hc⟩).1.ne'
  · exact_mod_cast (hpos x ⟨0, hc⟩).2.ne'

include hL hgood hpos hc in
/-- The profile code is defined and has the sum of the powered phases at the matching level. -/
theorem profN_gen (n : ℕ) (x x'' : Fin c.rows) : NumC.Good (envOf L) (profN c m n x x'') ∧
    NumC.val (envOf L) (profN c m n x x'') = ∑ x' : Fin c.rows,
      if propB c x' x = true ∧ lvR c m x' = lvR c m x'' then
        NumC.val (envOf L) (phN c m x') ^ n else 0 := by
  obtain ⟨g, v⟩ := sumN_range (envOf L) c.rows (fun x' =>
      if propB c x' x && isE c (levN c m x') (levN c m x'') then NumC.npow (phN c m x') n
        else zeroN) (fun x' hx' => by
    split_ifs
    · exact NumC.good_npow _ (phN_good hgood hpos hc ⟨x', hx'⟩) _
    · exact good_zeroN _)
  refine ⟨g, ?_⟩
  rw [profN, v]
  refine Finset.sum_congr rfl fun x' _ => ?_
  have hb : (propB c x' x && isE c (levN c m x') (levN c m x'')) = true ↔
      propB c x' x = true ∧ lvR c m x' = lvR c m x'' := by
    rw [Bool.and_eq_true, isE_iff hL (levN_real hpos x').1 (levN_real hpos x'').1,
      (levN_real hpos x').2, (levN_real hpos x'').2, Complex.ofReal_inj]
  by_cases h : propB c x' x = true ∧ lvR c m x' = lvR c m x''
  · rw [iteT (hb.2 h), iteT h, NumC.val_npow]
  · rw [iteF (fun h' => h (hb.1 h')), iteF h, val_zeroN]

include hgood hpos hc in
/-- The value code is defined and has the sum of the powered phases weighted by the powered levels. -/
theorem valN_gen (n k : ℕ) (x : Fin c.rows) : NumC.Good (envOf L) (valN c m n k x) ∧
    NumC.val (envOf L) (valN c m n k x) = ∑ x' : Fin c.rows,
      if propB c x' x = true then
        NumC.val (envOf L) (phN c m x') ^ n * (lvR c m x' : ℂ) ^ k else 0 := by
  obtain ⟨g, v⟩ := sumN_range (envOf L) c.rows (fun x' =>
      if propB c x' x then NumC.mul (NumC.npow (phN c m x') n) (NumC.npow (levN c m x') k)
        else zeroN) (fun x' hx' => by
    split_ifs
    · exact NumC.good_mul _ (NumC.good_npow _ (phN_good hgood hpos hc ⟨x', hx'⟩) _)
        (NumC.good_npow _ (levN_real hpos ⟨x', hx'⟩).1 _)
    · exact good_zeroN _)
  refine ⟨g, ?_⟩
  rw [valN, v]
  refine Finset.sum_congr rfl fun x' _ => ?_
  by_cases h : propB c x' x = true
  · rw [iteT h, iteT h, NumC.val_mul, NumC.val_npow, NumC.val_npow, (levN_real hpos x').2]
  · rw [iteF h, iteF h, val_zeroN]

include hL hgood hpos hc in
/-- **The power test holds at all large `k`.** -/
theorem eventually_powB : ∀ᶠ k : ℕ in atTop, powB c m k = true := by
  have each : ∀ n x : ℕ, ∀ᶠ k : ℕ in atTop, x < c.rows →
      (!activeB c m n x || !isZ c (valN c m n k x)) = true := by
    intro n x
    by_cases hx : x < c.rows
    · by_cases ha : activeB c m n x = true
      · obtain ⟨x'', hx'', hz⟩ := List.any_eq_true.1 ha
        have hx''' := List.mem_range.1 hx''
        have hpz := profN_gen hL hgood hpos hc n ⟨x, hx⟩ ⟨x'', hx'''⟩
        have hne : NumC.val (envOf L) (profN c m n x x'') ≠ 0 := by
          intro h0
          rw [Bool.not_eq_true', ← Bool.not_eq_true] at hz
          exact hz ((isE_iff hL hpz.1 (good_zeroN _)).2 (by rw [h0, val_zeroN]))
        rw [hpz.2] at hne
        have ev := eventually_classSum c.rows (fun x' => propB c x' x = true)
          (fun x' => NumC.val (envOf L) (phN c m x')) (fun x' => lvR c m x')
          (fun x' => lvR_pos hpos hc x') n ⟨⟨x'', hx'''⟩, hne⟩
        filter_upwards [ev] with k hk
        intro _
        have hv := valN_gen hgood hpos hc n k ⟨x, hx⟩
        simp only [Bool.or_eq_true, Bool.not_eq_true']
        right
        rw [← Bool.not_eq_true]
        intro hzk
        rw [isZ, isE_iff hL hv.1 (good_zeroN _), hv.2, val_zeroN] at hzk
        exact hk hzk
      · exact Eventually.of_forall fun _ _ => by simp [Bool.not_eq_true] at ha; simp [ha]
    · exact Eventually.of_forall fun _ h => absurd h hx
  have all : ∀ᶠ k : ℕ in atTop, ∀ n ∈ Finset.range (Spec.tExp c), ∀ x ∈ Finset.range c.rows,
      x < c.rows → (!activeB c m n x || !isZ c (valN c m n k x)) = true :=
    (Finset.eventually_all _).2 fun n _ => (Finset.eventually_all _).2 fun x _ => each n x
  filter_upwards [all] with k hk
  simp only [powB, List.all_eq_true, List.mem_range]
  intro n hn x hx
  exact hk n (Finset.mem_range.2 hn) x (Finset.mem_range.2 hx) hx

end Gen

/-! ### Semantics -/

section Sem

variable {c : SheetCode} {m : List (List (ℕ × ℕ))} {L : List ℝ}
  {A : Fin c.rows → Fin c.cols → ℂ}
  (hL : List.Forall₂ Describes c.vars L) (hT : Table c L A) (hM : Moduli c m A)
  (hz : ∀ x y, A x y ≠ 0) (hc : 0 < c.cols)

include hL hT hM hz hc in
/-- The value code is defined and has the row profile value. -/
theorem valN_spec (n k : ℕ) (x : Fin c.rows) : NumC.Good (envOf L) (valN c m n k x) ∧
    NumC.val (envOf L) (valN c m n k x) = rowProfileValue A x n k := by
  classical
  have hgood : ∀ (x : Fin c.rows) (y : Fin c.cols),
      NumC.Good (envOf L) (c.entry x y) ∧ NumC.val (envOf L) (c.entry x y) ≠ 0 := fun x y =>
    ⟨(hT x y).1, by rw [← (hT x y).2]; exact hz x y⟩
  have hpos : ∀ (x : Fin c.rows) (y : Fin c.cols), 0 < (modAt m x y).1 ∧ 0 < (modAt m x y).2 :=
    fun x y => ⟨(hM x y).1, (hM x y).2.1⟩
  obtain ⟨g, v⟩ := valN_gen hgood hpos hc n k x
  refine ⟨g, ?_⟩
  rw [v, rowProfileValue]
  refine Finset.sum_congr rfl fun x' _ => ?_
  have hl : (lvR c m x' : ℂ) = (rowLevel A x' : ℂ) := by
    rw [← (levN_real (L := L) hpos x').2, (levN_spec hM x').2]
  by_cases h : RowsProportional A x' x
  · rw [iteT ((propB_iff hL hT hz hc x' x).2 h), iteT h, hl, (phN_spec hL hT hM hz hc x').2]
  · rw [iteF (fun h' => h ((propB_iff hL hT hz hc x' x).1 h')), iteF h]

include hL hT hM hz hc in
/-- The activity check holds exactly when the row is active. -/
theorem activeB_iff (n : ℕ) (x : Fin c.rows) : activeB c m n x = true ↔ RowActive A x n := by
  rw [activeB, List.any_eq_true, RowActive]
  constructor
  · rintro ⟨x'', hx'', h⟩ h0
    rw [Bool.not_eq_true', ← Bool.not_eq_true] at h
    apply h
    rw [isZ_prof hL hT hM hz hc n x ⟨x'', List.mem_range.1 hx''⟩, h0]
    rfl
  · intro h
    by_contra hall
    push Not at hall
    apply h
    funext ℓ
    by_cases hl : ∃ x'', ℓ = rowLevel A x''
    · obtain ⟨x'', rfl⟩ := hl
      have := hall x'' (List.mem_range.2 x''.isLt)
      exact (isZ_prof hL hT hM hz hc n x x'').1 (by simpa using this)
    · exact M1.rowProfile_supp A x n ℓ fun x'' e => hl ⟨x'', e⟩

/-- When the phases have `N`-th power one, the row profile value depends on `n` only modulo `N`. -/
theorem rowProfileValue_mod (A : Fin c.rows → Fin c.cols → ℂ) {N : ℕ}
    (hph : ∀ x, rowPhase A x ^ N = 1) (x : Fin c.rows) (n k : ℕ) :
    rowProfileValue A x (n % N) k = rowProfileValue A x n k := by
  classical
  unfold rowProfileValue
  refine Finset.sum_congr rfl fun x' _ => ?_
  split_ifs
  · rw [M1.pow_mod_eq (hph x') n]
  · rfl

include hL hT hM hz hc in
/-- **The power test** on one shore. -/
theorem powB_iff (hph : ∀ x, rowPhase A x ^ Spec.tExp c = 1) (k : ℕ) :
    powB c m k = true ↔ ∀ x n, RowActive A x n → rowProfileValue A x n k ≠ 0 := by
  have hN := torsionExp_pos (degBound c.vars)
  simp only [powB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h x n ha
    have h1 := h (n % Spec.tExp c) (Nat.mod_lt _ hN) x x.isLt
    rw [← rowProfileValue_mod A hph x n k]
    rcases h1 with h1 | h1
    · exfalso
      rw [← Bool.not_eq_true, activeB_iff hL hT hM hz hc, RowActive,
        M1.rowProfile_mod A hph] at h1
      exact h1 ha
    · intro h0
      rw [← Bool.not_eq_true] at h1
      apply h1
      rw [isZ, isE_iff hL (valN_spec hL hT hM hz hc _ k x).1 (good_zeroN _),
        (valN_spec hL hT hM hz hc _ k x).2, val_zeroN, h0]
  · intro h n _ x hx
    by_cases ha : activeB c m n x = true
    · right
      rw [← Bool.not_eq_true]
      intro hzk
      rw [isZ, isE_iff hL (valN_spec hL hT hM hz hc n k ⟨x, hx⟩).1 (good_zeroN _),
        (valN_spec hL hT hM hz hc n k ⟨x, hx⟩).2, val_zeroN] at hzk
      exact h ⟨x, hx⟩ n ((activeB_iff hL hT hM hz hc n ⟨x, hx⟩).1 ha) hzk
    · left; simpa using ha

end Sem

end M1

end SymPlGH.Decision.Run
