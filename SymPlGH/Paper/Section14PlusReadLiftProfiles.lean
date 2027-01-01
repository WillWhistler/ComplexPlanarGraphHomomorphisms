module

public import SymPlGH.Paper.Section14PlusLiftShift

/-!
# Keyed readers of two compressed expressions at corresponding lifts (proof of Lemma 14.36)

Two compressed expressions `x` (with keys `k`) and `y` (with keys `l`) have their keyed readers at lifts differing by
`h` (`CtxReadRel h x k y l`) when at every variable of `y` that is no local tensor (a reader or a reader of a
selection) and every variable of `x` with the same key (outside a set `F` of keys), the permutation of the right context
in `y` is `h` times that in `x`. By `expandVars_lift` the lift of a variable at the right lift `ρ` is the left lift past
its right context, so at `h = 1` the two lifts agree at every right lift.

The relation passes to composites and tensor products of related arms whose keys do not meet, past arms without
variables on either side, to expressions with the same right contexts (`CtxEq`) and along shifts (`CtxShift`), as the
relation of the keyed local tensors does (`CtxLiftRel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram)
  {H : Type} [Group H] (σ : Fin n → H) (F : PlusVarKey → Prop)

/-- **The keyed readers of two compressed expressions sit at lifts differing by `h`**: at a variable of `y` that is no
local tensor and a variable of `x` with the same key outside `F`, the permutation of the right context in `y` is `h`
times that in `x`. -/
def CtxReadRel (h : H) (x : CExpr S) (k : List PlusVarKey) (y : CExpr S) (l : List PlusVarKey) : Prop :=
  ∀ (m m' : ℕ) (key : PlusVarKey), m < plusVarCount y → m' < plusVarCount x →
    l[m]? = some key → k[m']? = some key → ¬ F key → (CExpr.cocc y)[m]? = some false →
      wordPerm σ ((CExpr.cctx X ws y).getD m []) = h * wordPerm σ ((CExpr.cctx X ws x).getD m' [])

variable {X ws σ F}

theorem CtxReadRel.comp {h : H} {x₁ x₂ y₁ y₂ : CExpr S} {k₁ k₂ l₁ l₂ : List PlusVarKey}
    (h₁ : CtxReadRel X ws σ F h x₁ k₁ y₁ l₁) (h₂ : CtxReadRel X ws σ F h x₂ k₂ y₂ l₂)
    (hk : k₁.length = plusVarCount x₁) (hl : l₁.length = plusVarCount y₁)
    (hd₁ : ∀ key ∈ l₁, key ∈ k₂ → F key) (hd₂ : ∀ key ∈ l₂, key ∈ k₁ → F key) :
    CtxReadRel X ws σ F h (.comp x₁ x₂) (k₁ ++ k₂) (.comp y₁ y₂) (l₁ ++ l₂) := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount] at hm hm'
  simp only [CExpr.cocc, CExpr.cctx] at ho ⊢
  have cy := length_cctx X ws y₁
  have cx := length_cctx X ws x₁
  have oy := length_cocc y₁
  by_cases hmy : m < plusVarCount y₁ <;> by_cases hmx : m' < plusVarCount x₁
  · rw [List.getElem?_append_left (by omega)] at hlm ho
    rw [List.getElem?_append_left (by omega)] at hkm
    rw [getD_append_lt _ _ _ (by omega), getD_append_lt _ _ _ (by omega)]
    exact h₁ m m' key hmy hmx hlm hkm hF ho
  · rw [List.getElem?_append_left (by omega)] at hlm
    rw [List.getElem?_append_right (by omega)] at hkm
    exact absurd (hd₁ key (List.mem_of_getElem? hlm) (List.mem_of_getElem? hkm)) hF
  · rw [List.getElem?_append_right (by omega)] at hlm
    rw [List.getElem?_append_left (by omega)] at hkm
    exact absurd (hd₂ key (List.mem_of_getElem? hlm) (List.mem_of_getElem? hkm)) hF
  · rw [List.getElem?_append_right (by omega)] at hlm ho
    rw [List.getElem?_append_right (by omega)] at hkm
    rw [getD_append_ge _ _ _ (by omega), getD_append_ge _ _ _ (by omega)]
    rw [hl] at hlm; rw [hk] at hkm; rw [oy] at ho
    rw [cy, cx]
    exact h₂ (m - plusVarCount y₁) (m' - plusVarCount x₁) key (by omega) (by omega) hlm hkm hF ho

theorem CtxReadRel.tensor {h : H} {x₁ x₂ y₁ y₂ : CExpr S} {k₁ k₂ l₁ l₂ : List PlusVarKey}
    (h₁ : CtxReadRel X ws σ F ((wordPerm σ (CExpr.ctgt X ws y₂))⁻¹ * h * wordPerm σ (CExpr.ctgt X ws x₂))
      x₁ k₁ y₁ l₁)
    (h₂ : CtxReadRel X ws σ F h x₂ k₂ y₂ l₂)
    (hk : k₁.length = plusVarCount x₁) (hl : l₁.length = plusVarCount y₁)
    (hd₁ : ∀ key ∈ l₁, key ∈ k₂ → F key) (hd₂ : ∀ key ∈ l₂, key ∈ k₁ → F key) :
    CtxReadRel X ws σ F h (.tensor x₁ x₂) (k₁ ++ k₂) (.tensor y₁ y₂) (l₁ ++ l₂) := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount] at hm hm'
  simp only [CExpr.cocc, CExpr.cctx] at ho ⊢
  have cy := length_cctx X ws y₁
  have cx := length_cctx X ws x₁
  have oy := length_cocc y₁
  by_cases hmy : m < plusVarCount y₁ <;> by_cases hmx : m' < plusVarCount x₁
  · rw [List.getElem?_append_left (by omega)] at hlm ho
    rw [List.getElem?_append_left (by omega)] at hkm
    rw [getD_append_lt _ _ _ (by simp; omega), getD_append_lt _ _ _ (by simp; omega),
      getD_map_ctx _ _ _ (by omega), getD_map_ctx _ _ _ (by omega)]
    rw [h₁ m m' key hmy hmx hlm hkm hF ho]
    group
  · rw [List.getElem?_append_left (by omega)] at hlm
    rw [List.getElem?_append_right (by omega)] at hkm
    exact absurd (hd₁ key (List.mem_of_getElem? hlm) (List.mem_of_getElem? hkm)) hF
  · rw [List.getElem?_append_right (by omega)] at hlm
    rw [List.getElem?_append_left (by omega)] at hkm
    exact absurd (hd₂ key (List.mem_of_getElem? hlm) (List.mem_of_getElem? hkm)) hF
  · rw [List.getElem?_append_right (by omega)] at hlm ho
    rw [List.getElem?_append_right (by omega)] at hkm
    rw [getD_append_ge _ _ _ (by simp; omega), getD_append_ge _ _ _ (by simp; omega)]
    rw [hl] at hlm; rw [hk] at hkm; rw [oy] at ho
    simp only [List.length_map]
    rw [cy, cx]
    exact h₂ (m - plusVarCount y₁) (m' - plusVarCount x₁) key (by omega) (by omega) hlm hkm hF ho

/-- **A tensor product of related arms at `h = 1`**, the right arms having output words of the same permutation. -/
theorem CtxReadRel.tensor_one {x₁ x₂ y₁ y₂ : CExpr S} {k₁ k₂ l₁ l₂ : List PlusVarKey}
    (h₁ : CtxReadRel X ws σ F 1 x₁ k₁ y₁ l₁) (h₂ : CtxReadRel X ws σ F 1 x₂ k₂ y₂ l₂)
    (hW : wordPerm σ (CExpr.ctgt X ws x₂) = wordPerm σ (CExpr.ctgt X ws y₂))
    (hk : k₁.length = plusVarCount x₁) (hl : l₁.length = plusVarCount y₁)
    (hd₁ : ∀ key ∈ l₁, key ∈ k₂ → F key) (hd₂ : ∀ key ∈ l₂, key ∈ k₁ → F key) :
    CtxReadRel X ws σ F 1 (.tensor x₁ x₂) (k₁ ++ k₂) (.tensor y₁ y₂) (l₁ ++ l₂) := by
  refine CtxReadRel.tensor ?_ h₂ hk hl hd₁ hd₂
  rw [mul_one, hW, inv_mul_cancel]
  exact h₁

/-- **The relation passes to a second expression with the same right contexts.** -/
theorem CtxReadRel.of_ctxEqD {h : H} {x y y' : CExpr S} {k l : List PlusVarKey}
    (H₀ : CtxReadRel X ws σ F h x k y l) (e : CtxEq X ws σ y y') : CtxReadRel X ws σ F h x k y' l := by
  intro m m' key hm hm' hlm hkm hF ho
  rw [← e.2.2 m (e.pvc ▸ hm)]
  exact H₀ m m' key (e.pvc ▸ hm) hm' hlm hkm hF (e.cocc ▸ ho)

/-- **The relation passes to a first expression with the same right contexts.** -/
theorem CtxReadRel.of_ctxEqT {h : H} {x x' y : CExpr S} {k l : List PlusVarKey}
    (H₀ : CtxReadRel X ws σ F h x k y l) (e : CtxEq X ws σ x x') : CtxReadRel X ws σ F h x' k y l := by
  intro m m' key hm hm' hlm hkm hF ho
  rw [← e.2.2 m' (e.pvc ▸ hm')]
  exact H₀ m m' key hm (e.pvc ▸ hm') hlm hkm hF ho

/-! ## Arms without variables -/

theorem CtxReadRel.compT_right {h : H} {x y z : CExpr S} {k l : List PlusVarKey} (hz : plusVarCount z = 0)
    (H₀ : CtxReadRel X ws σ F h x k y l) : CtxReadRel X ws σ F h (.comp x z) k y l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount, hz, Nat.add_zero] at hm'
  simp only [CExpr.cctx]
  rw [getD_append_lt _ _ _ (by rw [length_cctx]; exact hm')]
  exact H₀ m m' key hm hm' hlm hkm hF ho

theorem CtxReadRel.compT_left {h : H} {x y z : CExpr S} {k l : List PlusVarKey} (hz : plusVarCount z = 0)
    (H₀ : CtxReadRel X ws σ F h x k y l) : CtxReadRel X ws σ F h (.comp z x) k y l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount, hz, Nat.zero_add] at hm'
  simp only [CExpr.cctx]
  rw [getD_append_ge _ _ _ (by rw [length_cctx, hz]; omega), length_cctx, hz, Nat.sub_zero]
  exact H₀ m m' key hm hm' hlm hkm hF ho

theorem CtxReadRel.tensorT_left {h : H} {x y z : CExpr S} {k l : List PlusVarKey} (hz : plusVarCount z = 0)
    (H₀ : CtxReadRel X ws σ F (h * wordPerm σ (CExpr.ctgt X ws z)) x k y l) :
    CtxReadRel X ws σ F h (.tensor x z) k y l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount, hz, Nat.add_zero] at hm'
  simp only [CExpr.cctx]
  rw [getD_append_lt _ _ _ (by simp [length_cctx]; exact hm'), getD_map_ctx _ _ _ (by rw [length_cctx]; exact hm'),
    H₀ m m' key hm hm' hlm hkm hF ho]
  group

theorem CtxReadRel.tensorT_right {h : H} {x y z : CExpr S} {k l : List PlusVarKey} (hz : plusVarCount z = 0)
    (H₀ : CtxReadRel X ws σ F h x k y l) : CtxReadRel X ws σ F h (.tensor z x) k y l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount, hz, Nat.zero_add] at hm'
  simp only [CExpr.cctx]
  rw [getD_append_ge _ _ _ (by simp [length_cctx, hz]), List.length_map, length_cctx, hz, Nat.sub_zero]
  exact H₀ m m' key hm hm' hlm hkm hF ho

theorem CtxReadRel.compD_right {h : H} {x y z : CExpr S} {k l : List PlusVarKey} (hz : plusVarCount z = 0)
    (H₀ : CtxReadRel X ws σ F h x k y l) : CtxReadRel X ws σ F h x k (.comp y z) l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount, hz, Nat.add_zero] at hm
  simp only [CExpr.cctx, CExpr.cocc] at ho ⊢
  rw [getD_append_lt _ _ _ (by rw [length_cctx]; exact hm)]
  rw [List.getElem?_append_left (by rw [length_cocc]; exact hm)] at ho
  exact H₀ m m' key hm hm' hlm hkm hF ho

theorem CtxReadRel.compD_left {h : H} {x y z : CExpr S} {k l : List PlusVarKey} (hz : plusVarCount z = 0)
    (H₀ : CtxReadRel X ws σ F h x k y l) : CtxReadRel X ws σ F h x k (.comp z y) l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount, hz, Nat.zero_add] at hm
  simp only [CExpr.cctx, CExpr.cocc] at ho ⊢
  rw [getD_append_ge _ _ _ (by rw [length_cctx, hz]; omega), length_cctx, hz, Nat.sub_zero]
  rw [List.getElem?_append_right (by rw [length_cocc, hz]; omega), length_cocc, hz, Nat.sub_zero] at ho
  exact H₀ m m' key hm hm' hlm hkm hF ho

theorem CtxReadRel.tensorD_left {h : H} {x y z : CExpr S} {k l : List PlusVarKey} (hz : plusVarCount z = 0)
    (H₀ : CtxReadRel X ws σ F ((wordPerm σ (CExpr.ctgt X ws z))⁻¹ * h) x k y l) :
    CtxReadRel X ws σ F h x k (.tensor y z) l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount, hz, Nat.add_zero] at hm
  simp only [CExpr.cctx, CExpr.cocc] at ho ⊢
  rw [List.getElem?_append_left (by rw [length_cocc]; exact hm)] at ho
  rw [getD_append_lt _ _ _ (by simp [length_cctx]; exact hm), getD_map_ctx _ _ _ (by rw [length_cctx]; exact hm),
    H₀ m m' key hm hm' hlm hkm hF ho]
  group

theorem CtxReadRel.tensorD_right {h : H} {x y z : CExpr S} {k l : List PlusVarKey} (hz : plusVarCount z = 0)
    (H₀ : CtxReadRel X ws σ F h x k y l) : CtxReadRel X ws σ F h x k (.tensor z y) l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount, hz, Nat.zero_add] at hm
  simp only [CExpr.cctx, CExpr.cocc] at ho ⊢
  rw [getD_append_ge _ _ _ (by simp [length_cctx, hz]), List.length_map, length_cctx, hz, Nat.sub_zero]
  rw [List.getElem?_append_right (by rw [length_cocc, hz]; omega), length_cocc, hz, Nat.sub_zero] at ho
  exact H₀ m m' key hm hm' hlm hkm hF ho

/-! ## Other forms -/

theorem CtxReadRel.of_count_zero {h : H} {x y : CExpr S} {k l : List PlusVarKey} (hy : plusVarCount y = 0) :
    CtxReadRel X ws σ F h x k y l := fun m _ _ hm => absurd hm (by omega)

theorem CtxReadRel.congr {h h' : H} {x y : CExpr S} {k l : List PlusVarKey} (e : h = h')
    (H₀ : CtxReadRel X ws σ F h x k y l) : CtxReadRel X ws σ F h' x k y l := e ▸ H₀

/-- **An expression with keys listing its variables once each is related to itself at `h = 1`.** -/
theorem CtxReadRel.refl {x : CExpr S} {k : List PlusVarKey} (hnd : k.Nodup) : CtxReadRel X ws σ F 1 x k x k := by
  intro m m' key hm hm' hlm hkm _ _
  have hmk : m < k.length := (List.getElem?_eq_some_iff.mp hlm).1
  have hmk' : m' < k.length := (List.getElem?_eq_some_iff.mp hkm).1
  have e : m = m' := (List.Nodup.getElem_inj_iff hnd).mp (by
    rw [List.getElem?_eq_getElem hmk] at hlm
    rw [List.getElem?_eq_getElem hmk'] at hkm
    exact (Option.some.inj hlm).trans (Option.some.inj hkm).symm)
  subst e
  exact (one_mul _).symm

/-- **Variables of the first expression placed after those of a related arm**, their keys meeting none of the keys of
the second expression outside `F`. -/
theorem CtxReadRel.compT_extra {h : H} {x₁ x₂ y : CExpr S} {k₁ k₂ l : List PlusVarKey}
    (H₀ : CtxReadRel X ws σ F h x₁ k₁ y l) (hk : k₁.length = plusVarCount x₁)
    (hd : ∀ key ∈ l, key ∈ k₂ → F key) : CtxReadRel X ws σ F h (.comp x₁ x₂) (k₁ ++ k₂) y l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount] at hm'
  simp only [CExpr.cctx]
  by_cases hmx : m' < plusVarCount x₁
  · rw [List.getElem?_append_left (by omega)] at hkm
    rw [getD_append_lt _ _ _ (by rw [length_cctx]; exact hmx)]
    exact H₀ m m' key hm hmx hlm hkm hF ho
  · rw [List.getElem?_append_right (by omega)] at hkm
    exact absurd (hd key (List.mem_of_getElem? hlm) (List.mem_of_getElem? hkm)) hF

/-! ## Shifts -/

/-- **Variables put in front on the second side** that are no readers keyed as a variable of the first side. -/
theorem CtxReadRel.shiftD {h g : H} {x y y' : CExpr S} {k l lpre : List PlusVarKey} {pre : ℕ}
    (H₀ : CtxReadRel X ws σ F h x k y l) (hs : CtxShift X ws σ y y' pre g) (hl : lpre.length = pre)
    (hpre : ∀ (m : ℕ) (key : PlusVarKey), m < pre → lpre[m]? = some key → (CExpr.cocc y')[m]? = some false →
      key ∈ k → F key) :
    CtxReadRel X ws σ F (g * h) x k y' (lpre ++ l) := by
  intro m m' key hm hm' hlm hkm hF ho
  by_cases hmp : m < pre
  · rw [List.getElem?_append_left (by omega)] at hlm
    exact absurd (hpre m key hmp hlm ho (List.mem_of_getElem? hkm)) hF
  · push Not at hmp
    obtain ⟨m₀, rfl⟩ : ∃ m₀, m = pre + m₀ := ⟨m - pre, by omega⟩
    rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left] at hlm
    have ho' : (CExpr.cocc y)[m₀]? = some false := by
      rw [cocc_eq_leaves, ← hs.2.1, List.map_drop, List.getElem?_drop, ← cocc_eq_leaves]; exact ho
    have hm₀ : m₀ < plusVarCount y := by rw [hs.1] at hm; omega
    rw [hs.2.2 m₀ hm₀, H₀ m₀ m' key hm₀ hm' hlm hkm hF ho', mul_assoc]

/-- **Variables put in front on the first side** whose keys are keys of no reader of the second side. -/
theorem CtxReadRel.shiftT {h g : H} {x x' y : CExpr S} {k kpre l : List PlusVarKey} {pre : ℕ}
    (H₀ : CtxReadRel X ws σ F h x k y l) (hs : CtxShift X ws σ x x' pre g) (hk : kpre.length = pre)
    (hpre : ∀ (m' : ℕ) (key : PlusVarKey), m' < pre → kpre[m']? = some key →
      ∀ m : ℕ, l[m]? = some key → (CExpr.cocc y)[m]? = some false → F key) :
    CtxReadRel X ws σ F (h * g⁻¹) x' (kpre ++ k) y l := by
  intro m m' key hm hm' hlm hkm hF ho
  by_cases hmp : m' < pre
  · rw [List.getElem?_append_left (by omega)] at hkm
    exact absurd (hpre m' key hmp hkm m hlm ho) hF
  · push Not at hmp
    obtain ⟨m₀, rfl⟩ : ∃ m₀, m' = pre + m₀ := ⟨m' - pre, by omega⟩
    rw [List.getElem?_append_right (by omega), hk, Nat.add_sub_cancel_left] at hkm
    have hm₀ : m₀ < plusVarCount x := by rw [hs.1] at hm'; omega
    rw [hs.2.2 m₀ hm₀, H₀ m m₀ key hm hm₀ hlm hkm hF ho]
    group

end SymPlGH.Paper.Section14Record
