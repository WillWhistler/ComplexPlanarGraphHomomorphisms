module

public import SymPlGH.Paper.Section14PlusLiftProfiles

/-!
# Variables put in front and contexts moved (proof of Lemma 14.36)

An expression `y'` built round `y` may put further variables in front of those of `y` and move the right contexts of
the variables of `y` by a permutation `g` (`CtxShift y y' pre g`): a composite or a tensor product with an arm before
`y`, a tensor product with an arm without variables after `y` (which moves the contexts by the permutation of its
output word). Keyed local tensors related at `h` stay related at `g * h` when the variables put in front on the side of
`y` are no local tensors keyed as a variable of the other side (`CtxLiftRel.shiftD`), and at `h * g⁻¹` when those put in
front on the side of `x` have keys of no local tensor of the other side (`CtxLiftRel.shiftT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram)
  {H : Type} [Group H] (σ : Fin n → H) (F : PlusVarKey → Prop) (Nt : Fin S.coupons → Prop)

/-- **`y'` puts `pre` variables in front of those of `y` and moves their right contexts by `g`.** -/
def CtxShift (y y' : CExpr S) (pre : ℕ) (g : H) : Prop :=
  plusVarCount y' = pre + plusVarCount y ∧ (plusVarLeaves y').drop pre = plusVarLeaves y ∧
    ∀ m, m < plusVarCount y →
      wordPerm σ ((CExpr.cctx X ws y').getD (pre + m) []) = g * wordPerm σ ((CExpr.cctx X ws y).getD m [])

variable {X ws σ F Nt}

theorem CtxShift.refl (y : CExpr S) : CtxShift X ws σ y y 0 1 :=
  ⟨by simp, by simp, fun m _ => by simp⟩

theorem CtxShift.trans {y y' y'' : CExpr S} {p p' : ℕ} {g g' : H} (h₁ : CtxShift X ws σ y y' p g)
    (h₂ : CtxShift X ws σ y' y'' p' g') : CtxShift X ws σ y y'' (p' + p) (g' * g) := by
  refine ⟨by rw [h₂.1, h₁.1]; omega, ?_, fun m hm => ?_⟩
  · rw [← List.drop_drop, h₂.2.1, h₁.2.1]
  · rw [show p' + p + m = p' + (p + m) by omega, h₂.2.2 (p + m) (by rw [h₁.1]; omega), h₁.2.2 m hm, mul_assoc]

theorem CtxShift.of_ctxEq {y y' : CExpr S} (e : CtxEq X ws σ y y') : CtxShift X ws σ y y' 0 1 :=
  ⟨by rw [e.pvc]; omega, by rw [List.drop_zero, e.2.1], fun m hm => by rw [Nat.zero_add, one_mul, e.2.2 m hm]⟩

theorem CtxShift.comp_left (z y : CExpr S) : CtxShift X ws σ y (.comp z y) (plusVarCount z) 1 := by
  refine ⟨by simp [plusVarCount], ?_, fun m hm => ?_⟩
  · simp [plusVarLeaves, plusVarCount_eq_length]
  · simp only [CExpr.cctx, one_mul]
    rw [getD_append_ge _ _ _ (by rw [length_cctx]; omega), length_cctx, Nat.add_sub_cancel_left]

theorem CtxShift.comp_right {z : CExpr S} (hz : plusVarCount z = 0) (y : CExpr S) :
    CtxShift X ws σ y (.comp y z) 0 1 := by
  refine ⟨by simp [plusVarCount, hz], ?_, fun m hm => ?_⟩
  · simp [plusVarLeaves, leaves_nil_of_pvc hz]
  · simp only [CExpr.cctx, one_mul, Nat.zero_add]
    rw [getD_append_lt _ _ _ (by rw [length_cctx]; exact hm)]

theorem CtxShift.tensor_left (z y : CExpr S) : CtxShift X ws σ y (.tensor z y) (plusVarCount z) 1 := by
  refine ⟨by simp [plusVarCount], ?_, fun m hm => ?_⟩
  · simp [plusVarLeaves, plusVarCount_eq_length]
  · simp only [CExpr.cctx, one_mul]
    rw [getD_append_ge _ _ _ (by simp [length_cctx]), List.length_map, length_cctx, Nat.add_sub_cancel_left]

theorem CtxShift.tensor_right {z : CExpr S} (hz : plusVarCount z = 0) (y : CExpr S) :
    CtxShift X ws σ y (.tensor y z) 0 (wordPerm σ (CExpr.ctgt X ws z)) := by
  refine ⟨by simp [plusVarCount, hz], ?_, fun m hm => ?_⟩
  · simp [plusVarLeaves, leaves_nil_of_pvc hz]
  · simp only [CExpr.cctx, Nat.zero_add]
    rw [getD_append_lt _ _ _ (by simp [length_cctx]; exact hm), getD_map_ctx _ _ _ (by rw [length_cctx]; exact hm)]

/-- **Variables put in front on the second side** that are no local tensors keyed as a variable of the first side. -/
theorem CtxLiftRel.shiftD {h g : H} {x y y' : CExpr S} {k l lpre : List PlusVarKey} {pre : ℕ}
    (H₀ : CtxLiftRel X ws σ F Nt h x k y l) (hs : CtxShift X ws σ y y' pre g) (hl : lpre.length = pre)
    (hpre : ∀ (m : ℕ) (key : PlusVarKey), m < pre → lpre[m]? = some key → (CExpr.cocc y')[m]? = some true →
      key ∈ k → F key) :
    CtxLiftRel X ws σ F Nt (g * h) x k y' (lpre ++ l) := by
  intro m m' key hm hm' hlm hkm hF ho
  by_cases hmp : m < pre
  · rw [List.getElem?_append_left (by omega)] at hlm
    exact absurd (hpre m key hmp hlm ho (List.mem_of_getElem? hkm)) hF
  · push Not at hmp
    obtain ⟨m₀, rfl⟩ : ∃ m₀, m = pre + m₀ := ⟨m - pre, by omega⟩
    rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left] at hlm
    have ho' : (CExpr.cocc y)[m₀]? = some true := by
      rw [cocc_eq_leaves, ← hs.2.1, List.map_drop, List.getElem?_drop, ← cocc_eq_leaves]; exact ho
    have hm₀ : m₀ < plusVarCount y := by rw [hs.1] at hm; omega
    rw [hs.2.2 m₀ hm₀]
    refine concl_map (H₀ m₀ m' key hm₀ hm' hlm hkm hF ho')
      (fun lq => by rw [← hs.2.1, List.getElem?_drop] at lq; exact lq) (fun e => by rw [e, mul_assoc])
      (fun hh => ⟨?_, hh.2⟩)
    obtain ⟨kk, hkk, hn⟩ := hh.1
    exact ⟨kk, by rw [← hs.2.1, List.getElem?_drop] at hkk; exact hkk, hn⟩

/-- **Variables put in front on the first side** whose keys are keys of no local tensor of the second side. -/
theorem CtxLiftRel.shiftT {h g : H} {x x' y : CExpr S} {k kpre l : List PlusVarKey} {pre : ℕ}
    (H₀ : CtxLiftRel X ws σ F Nt h x k y l) (hs : CtxShift X ws σ x x' pre g) (hk : kpre.length = pre)
    (hpre : ∀ (m' : ℕ) (key : PlusVarKey), m' < pre → kpre[m']? = some key →
      ∀ m : ℕ, l[m]? = some key → (CExpr.cocc y)[m]? = some true → F key) :
    CtxLiftRel X ws σ F Nt (h * g⁻¹) x' (kpre ++ k) y l := by
  intro m m' key hm hm' hlm hkm hF ho
  by_cases hmp : m' < pre
  · rw [List.getElem?_append_left (by omega)] at hkm
    exact absurd (hpre m' key hmp hkm m hlm ho) hF
  · push Not at hmp
    obtain ⟨m₀, rfl⟩ : ∃ m₀, m' = pre + m₀ := ⟨m' - pre, by omega⟩
    rw [List.getElem?_append_right (by omega), hk, Nat.add_sub_cancel_left] at hkm
    have hm₀ : m₀ < plusVarCount x := by rw [hs.1] at hm'; omega
    rw [hs.2.2 m₀ hm₀]
    refine concl_map (H₀ m m₀ key hm hm₀ hlm hkm hF ho)
      (fun lq => by rw [← hs.2.1, List.getElem?_drop] at lq; exact lq) (fun e => by rw [e]; group)
      (fun hh => ⟨hh.1, ?_⟩)
    obtain ⟨kk, hkk, hn⟩ := hh.2
    exact ⟨kk, by rw [← hs.2.1, List.getElem?_drop] at hkk; exact hkk, hn⟩

end SymPlGH.Paper.Section14Record
