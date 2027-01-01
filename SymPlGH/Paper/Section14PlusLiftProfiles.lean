module

public import SymPlGH.Paper.Section14PlusLiftContexts
public import SymPlGH.Paper.Section14PlusRotLeaves

/-!
# Keyed local tensors of two compressed expressions at corresponding lifts (proof of Lemma 14.36)

Two compressed expressions `x` (with keys `k`) and `y` (with keys `l`) have their keyed local tensors at lifts
differing by `h` (`CtxLiftRel h x k y l`) when at every variable of `y` that is a local tensor and every variable of `x`
with the same key (outside a set `F` of keys), the permutation of the right context in `y` is `h` times that in `x`, or
both variables are local tensors of coupons with the property `Nt` (natural at every lift, where the lifts need not
agree). By `expandVars_ctx` the lift of a local tensor at the right lift `ρ` is the left lift past its right context, so
at `h = 1` the two lifts agree at every right lift.

The relation passes to composites and tensor products of related arms whose keys do not meet (`CtxLiftRel.comp`,
`CtxLiftRel.tensor`, the left arms of a tensor product moved by the output words of the right arms), and past arms
without variables on either side (`CtxLiftRel.compT_right`, …, `CtxLiftRel.tensorD_left`); two expressions with the same
variables and right contexts of the same permutations may replace each other (`CtxEq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram)
  {H : Type} [Group H] (σ : Fin n → H) (F : PlusVarKey → Prop) (Nt : Fin S.coupons → Prop)

/-- **The variable `m` of a compressed expression is a local tensor of a coupon with the property `Nt`.** -/
def NatLeaf (c : CExpr S) (m : ℕ) : Prop := ∃ k, (plusVarLeaves c)[m]? = some (.occ k) ∧ Nt k

/-- **The keyed local tensors of two compressed expressions sit at lifts differing by `h`**: at a variable of `y` that
is a local tensor and a variable of `x` with the same key outside `F`, the permutation of the right context in `y` is
`h` times that in `x`, or both are local tensors of coupons with the property `Nt`. -/
def CtxLiftRel (h : H) (x : CExpr S) (k : List PlusVarKey) (y : CExpr S) (l : List PlusVarKey) : Prop :=
  ∀ (m m' : ℕ) (key : PlusVarKey), m < plusVarCount y → m' < plusVarCount x →
    l[m]? = some key → k[m']? = some key → ¬ F key → (CExpr.cocc y)[m]? = some true →
      (plusVarLeaves y)[m]? = (plusVarLeaves x)[m']? ∧
        (wordPerm σ ((CExpr.cctx X ws y).getD m []) = h * wordPerm σ ((CExpr.cctx X ws x).getD m' []) ∨
          (NatLeaf Nt y m ∧ NatLeaf Nt x m'))

/-- **A compressed expression expands.** -/
def CExpands (c : CExpr S) : Prop := (CExpr.expandVars X ws c).isSome

variable {X ws σ F Nt}

/-! ## The variables of the arms -/

theorem getD_append_lt {α : Type} (l₁ l₂ : List α) (d : α) {m : ℕ} (h : m < l₁.length) :
    (l₁ ++ l₂).getD m d = l₁.getD m d := List.getD_append _ _ _ _ h

theorem getD_append_ge {α : Type} (l₁ l₂ : List α) (d : α) {m : ℕ} (h : l₁.length ≤ m) :
    (l₁ ++ l₂).getD m d = l₂.getD (m - l₁.length) d := List.getD_append_right _ _ _ _ h

theorem getD_map_ctx (L : List (List (Fin n))) (w : List (Fin n)) (m : ℕ) (hm : m < L.length) :
    wordPerm σ ((L.map (· ++ w)).getD m []) = wordPerm σ w * wordPerm σ (L.getD m []) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hm), List.getD_eq_getElem _ _ hm, List.getElem_map, wordPerm_append]

theorem natLeaf_append_left {c f g : CExpr S} (hc : plusVarLeaves c = plusVarLeaves f ++ plusVarLeaves g) {m : ℕ}
    (h : NatLeaf Nt f m) : NatLeaf Nt c m := by
  obtain ⟨k, hk, hn⟩ := h
  refine ⟨k, ?_, hn⟩
  rw [hc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1, hk]

theorem natLeaf_append_right {c f g : CExpr S} (hc : plusVarLeaves c = plusVarLeaves f ++ plusVarLeaves g) {m : ℕ}
    (h : NatLeaf Nt g m) : NatLeaf Nt c (plusVarCount f + m) := by
  obtain ⟨k, hk, hn⟩ := h
  refine ⟨k, ?_, hn⟩
  rw [hc, List.getElem?_append_right (by rw [← plusVarCount_eq_length]; omega), ← plusVarCount_eq_length,
    Nat.add_sub_cancel_left, hk]

theorem natLeaf_of_leaves {y y' : CExpr S} (e : plusVarLeaves y = plusVarLeaves y') {m : ℕ} (h : NatLeaf Nt y m) :
    NatLeaf Nt y' m := by
  obtain ⟨k, hk, hn⟩ := h
  exact ⟨k, e ▸ hk, hn⟩

theorem concl_map {L L' A A' B B' : Prop} (h : L ∧ (A ∨ B)) (hl : L → L') (ha : A → A') (hb : B → B') :
    L' ∧ (A' ∨ B') := ⟨hl h.1, h.2.imp ha hb⟩

theorem leafGet_left {c f g : CExpr S} (hc : plusVarLeaves c = plusVarLeaves f ++ plusVarLeaves g) {m : ℕ}
    (hm : m < plusVarCount f) : (plusVarLeaves c)[m]? = (plusVarLeaves f)[m]? := by
  rw [hc, List.getElem?_append_left (by rw [← plusVarCount_eq_length]; exact hm)]

theorem leafGet_right {c f g : CExpr S} (hc : plusVarLeaves c = plusVarLeaves f ++ plusVarLeaves g) {m : ℕ}
    (hm : plusVarCount f ≤ m) : (plusVarLeaves c)[m]? = (plusVarLeaves g)[m - plusVarCount f]? := by
  rw [hc, List.getElem?_append_right (by rw [← plusVarCount_eq_length]; exact hm), ← plusVarCount_eq_length]

theorem leafGet_zero_left {c z y : CExpr S} (hc : plusVarLeaves c = plusVarLeaves z ++ plusVarLeaves y)
    (hz : plusVarCount z = 0) {m : ℕ} : (plusVarLeaves c)[m]? = (plusVarLeaves y)[m]? := by
  rw [hc]
  rw [plusVarCount_eq_length, List.length_eq_zero_iff] at hz
  rw [hz, List.nil_append]

/-- Which variables are local tensors, read off the variable leaves. -/
def isOccLeaf : CExpr S → Bool
  | .occ _ => true
  | _ => false

theorem cocc_eq_leaves : ∀ c : CExpr S, CExpr.cocc c = (plusVarLeaves c).map isOccLeaf
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select ls => by simp [CExpr.cocc, plusVarLeaves, Function.comp_def, isOccLeaf]
  | .comp f g => by simp [CExpr.cocc, plusVarLeaves, cocc_eq_leaves f, cocc_eq_leaves g]
  | .tensor f g => by simp [CExpr.cocc, plusVarLeaves, cocc_eq_leaves f, cocc_eq_leaves g]

/-! ## Composites and tensor products -/

theorem CtxLiftRel.comp {h : H} {x₁ x₂ y₁ y₂ : CExpr S} {k₁ k₂ l₁ l₂ : List PlusVarKey}
    (h₁ : CtxLiftRel X ws σ F Nt h x₁ k₁ y₁ l₁) (h₂ : CtxLiftRel X ws σ F Nt h x₂ k₂ y₂ l₂)
    (hk : k₁.length = plusVarCount x₁) (hl : l₁.length = plusVarCount y₁)
    (hd₁ : ∀ key ∈ l₁, key ∈ k₂ → F key) (hd₂ : ∀ key ∈ l₂, key ∈ k₁ → F key) :
    CtxLiftRel X ws σ F Nt h (.comp x₁ x₂) (k₁ ++ k₂) (.comp y₁ y₂) (l₁ ++ l₂) := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount] at hm hm'
  simp only [CExpr.cocc, CExpr.cctx] at ho ⊢
  have cy := length_cctx X ws y₁
  have cx := length_cctx X ws x₁
  have oy := length_cocc y₁
  have ey : plusVarLeaves (CExpr.comp y₁ y₂) = plusVarLeaves y₁ ++ plusVarLeaves y₂ := rfl
  have ex : plusVarLeaves (CExpr.comp x₁ x₂) = plusVarLeaves x₁ ++ plusVarLeaves x₂ := rfl
  by_cases hmy : m < plusVarCount y₁ <;> by_cases hmx : m' < plusVarCount x₁
  · rw [List.getElem?_append_left (by omega)] at hlm ho
    rw [List.getElem?_append_left (by omega)] at hkm
    rw [getD_append_lt _ _ _ (by omega), getD_append_lt _ _ _ (by omega)]
    exact (h₁ m m' key hmy hmx hlm hkm hF ho)|> fun H => concl_map H (fun l => by rw [leafGet_left ey hmy, leafGet_left ex hmx]; exact l) id
      (fun hh => ⟨natLeaf_append_left ey hh.1, natLeaf_append_left ex hh.2⟩)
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
    have H := h₂ (m - plusVarCount y₁) (m' - plusVarCount x₁) key (by omega) (by omega) hlm hkm hF ho
    refine concl_map H (fun l => by rw [leafGet_right ey (by omega), leafGet_right ex (by omega)]; exact l) id (fun hh => ⟨?_, ?_⟩)
    · have := natLeaf_append_right ey hh.1
      rwa [show plusVarCount y₁ + (m - plusVarCount y₁) = m by omega] at this
    · have := natLeaf_append_right ex hh.2
      rwa [show plusVarCount x₁ + (m' - plusVarCount x₁) = m' by omega] at this

theorem CtxLiftRel.tensor {h : H} {x₁ x₂ y₁ y₂ : CExpr S} {k₁ k₂ l₁ l₂ : List PlusVarKey}
    (h₁ : CtxLiftRel X ws σ F Nt ((wordPerm σ (CExpr.ctgt X ws y₂))⁻¹ * h * wordPerm σ (CExpr.ctgt X ws x₂))
      x₁ k₁ y₁ l₁)
    (h₂ : CtxLiftRel X ws σ F Nt h x₂ k₂ y₂ l₂)
    (hk : k₁.length = plusVarCount x₁) (hl : l₁.length = plusVarCount y₁)
    (hd₁ : ∀ key ∈ l₁, key ∈ k₂ → F key) (hd₂ : ∀ key ∈ l₂, key ∈ k₁ → F key) :
    CtxLiftRel X ws σ F Nt h (.tensor x₁ x₂) (k₁ ++ k₂) (.tensor y₁ y₂) (l₁ ++ l₂) := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount] at hm hm'
  simp only [CExpr.cocc, CExpr.cctx] at ho ⊢
  have cy := length_cctx X ws y₁
  have cx := length_cctx X ws x₁
  have oy := length_cocc y₁
  have ey : plusVarLeaves (CExpr.tensor y₁ y₂) = plusVarLeaves y₁ ++ plusVarLeaves y₂ := rfl
  have ex : plusVarLeaves (CExpr.tensor x₁ x₂) = plusVarLeaves x₁ ++ plusVarLeaves x₂ := rfl
  by_cases hmy : m < plusVarCount y₁ <;> by_cases hmx : m' < plusVarCount x₁
  · rw [List.getElem?_append_left (by omega)] at hlm ho
    rw [List.getElem?_append_left (by omega)] at hkm
    rw [getD_append_lt _ _ _ (by simp; omega), getD_append_lt _ _ _ (by simp; omega),
      getD_map_ctx _ _ _ (by omega), getD_map_ctx _ _ _ (by omega)]
    refine (h₁ m m' key hmy hmx hlm hkm hF ho)|> fun H => concl_map H (fun l => by rw [leafGet_left ey hmy, leafGet_left ex hmx]; exact l) (fun e => ?_)
      (fun hh => ⟨natLeaf_append_left ey hh.1, natLeaf_append_left ex hh.2⟩)
    rw [e]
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
    have H := h₂ (m - plusVarCount y₁) (m' - plusVarCount x₁) key (by omega) (by omega) hlm hkm hF ho
    refine concl_map H (fun l => by rw [leafGet_right ey (by omega), leafGet_right ex (by omega)]; exact l) id (fun hh => ⟨?_, ?_⟩)
    · have := natLeaf_append_right ey hh.1
      rwa [show plusVarCount y₁ + (m - plusVarCount y₁) = m by omega] at this
    · have := natLeaf_append_right ex hh.2
      rwa [show plusVarCount x₁ + (m' - plusVarCount x₁) = m' by omega] at this

/-- **A tensor product of related arms at `h = 1`**, the right arms having output words of the same permutation. -/
theorem CtxLiftRel.tensor_one {x₁ x₂ y₁ y₂ : CExpr S} {k₁ k₂ l₁ l₂ : List PlusVarKey}
    (h₁ : CtxLiftRel X ws σ F Nt 1 x₁ k₁ y₁ l₁) (h₂ : CtxLiftRel X ws σ F Nt 1 x₂ k₂ y₂ l₂)
    (hW : wordPerm σ (CExpr.ctgt X ws x₂) = wordPerm σ (CExpr.ctgt X ws y₂))
    (hk : k₁.length = plusVarCount x₁) (hl : l₁.length = plusVarCount y₁)
    (hd₁ : ∀ key ∈ l₁, key ∈ k₂ → F key) (hd₂ : ∀ key ∈ l₂, key ∈ k₁ → F key) :
    CtxLiftRel X ws σ F Nt 1 (.tensor x₁ x₂) (k₁ ++ k₂) (.tensor y₁ y₂) (l₁ ++ l₂) := by
  refine CtxLiftRel.tensor ?_ h₂ hk hl hd₁ hd₂
  rw [mul_one, hW, inv_mul_cancel]
  exact h₁

/-! ## Expressions with the same right contexts -/

variable (X ws σ) in
/-- **Two expressions with the same right contexts**: their output words have the same permutation, they have the same
variable leaves, and right contexts of the same permutations. -/
def CtxEq (y y' : CExpr S) : Prop :=
  wordPerm σ (CExpr.ctgt X ws y) = wordPerm σ (CExpr.ctgt X ws y') ∧ plusVarLeaves y = plusVarLeaves y' ∧
    ∀ m, m < plusVarCount y → wordPerm σ ((CExpr.cctx X ws y).getD m []) = wordPerm σ ((CExpr.cctx X ws y').getD m [])

theorem CtxEq.pvc {y y' : CExpr S} (e : CtxEq X ws σ y y') : plusVarCount y = plusVarCount y' := by
  rw [plusVarCount_eq_length, plusVarCount_eq_length, e.2.1]

theorem CtxEq.cocc {y y' : CExpr S} (e : CtxEq X ws σ y y') : CExpr.cocc y = CExpr.cocc y' := by
  rw [cocc_eq_leaves, cocc_eq_leaves, e.2.1]

theorem CtxEq.refl (y : CExpr S) : CtxEq X ws σ y y := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem CtxEq.symm {y y' : CExpr S} (e : CtxEq X ws σ y y') : CtxEq X ws σ y' y :=
  ⟨e.1.symm, e.2.1.symm, fun m hm => (e.2.2 m (e.pvc ▸ hm)).symm⟩

theorem CtxEq.trans {y y' y'' : CExpr S} (e₁ : CtxEq X ws σ y y') (e₂ : CtxEq X ws σ y' y'') :
    CtxEq X ws σ y y'' :=
  ⟨e₁.1.trans e₂.1, e₁.2.1.trans e₂.2.1, fun m hm => (e₁.2.2 m hm).trans (e₂.2.2 m (e₁.pvc ▸ hm))⟩

theorem CtxEq.tensor {a a' b b' : CExpr S} (ea : CtxEq X ws σ a a') (eb : CtxEq X ws σ b b') :
    CtxEq X ws σ (.tensor a b) (.tensor a' b') := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [CExpr.ctgt, wordPerm_append, ea.1, eb.1]
  · simp only [plusVarLeaves, ea.2.1, eb.2.1]
  · intro m hm
    simp only [plusVarCount] at hm
    simp only [CExpr.cctx]
    have hpa := ea.pvc
    by_cases hma : m < plusVarCount a
    · rw [getD_append_lt _ _ _ (by simp [length_cctx]; exact hma),
        getD_append_lt _ _ _ (by simp [length_cctx]; rw [← hpa]; exact hma),
        getD_map_ctx _ _ _ (by rw [length_cctx]; exact hma),
        getD_map_ctx _ _ _ (by rw [length_cctx, ← hpa]; exact hma), eb.1, ea.2.2 m hma]
    · rw [getD_append_ge _ _ _ (by simp [length_cctx]; omega),
        getD_append_ge _ _ _ (by simp [length_cctx]; rw [← hpa]; omega)]
      simp only [List.length_map, length_cctx, ← hpa]
      exact eb.2.2 _ (by omega)

theorem CtxEq.comp {a a' b b' : CExpr S} (ea : CtxEq X ws σ a a') (eb : CtxEq X ws σ b b') :
    CtxEq X ws σ (.comp a b) (.comp a' b') := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [CExpr.ctgt, eb.1]
  · simp only [plusVarLeaves, ea.2.1, eb.2.1]
  · intro m hm
    simp only [plusVarCount] at hm
    simp only [CExpr.cctx]
    have hpa := ea.pvc
    by_cases hma : m < plusVarCount a
    · rw [getD_append_lt _ _ _ (by simp [length_cctx]; exact hma),
        getD_append_lt _ _ _ (by simp [length_cctx]; rw [← hpa]; exact hma), ea.2.2 m hma]
    · rw [getD_append_ge _ _ _ (by simp [length_cctx]; omega),
        getD_append_ge _ _ _ (by simp [length_cctx]; rw [← hpa]; omega)]
      simp only [length_cctx, ← hpa]
      exact eb.2.2 _ (by omega)

theorem CtxEq.assoc (a b c : CExpr S) : CtxEq X ws σ (.tensor (.tensor a b) c) (.tensor a (.tensor b c)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [CExpr.ctgt, List.append_assoc]
  · simp only [plusVarLeaves, List.append_assoc]
  · intro m _
    have e : CExpr.cctx X ws (.tensor (.tensor a b) c) = CExpr.cctx X ws (.tensor a (.tensor b c)) := by
      simp [CExpr.cctx, CExpr.ctgt, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
    rw [e]

theorem leaves_nil_of_pvc {z : CExpr S} (hz : plusVarCount z = 0) : plusVarLeaves z = [] := by
  rw [plusVarCount_eq_length, List.length_eq_zero_iff] at hz
  exact hz

theorem CtxEq.unit_left {z : CExpr S} (hz : plusVarCount z = 0) (hz₁ : wordPerm σ (CExpr.ctgt X ws z) = 1)
    (y : CExpr S) : CtxEq X ws σ (.tensor z y) y := by
  refine ⟨?_, ?_, ?_⟩
  · simp [CExpr.ctgt, wordPerm_append, hz₁]
  · simp [plusVarLeaves, leaves_nil_of_pvc hz]
  · intro m hm
    simp only [CExpr.cctx]
    rw [getD_append_ge _ _ _ (by simp [length_cctx, hz])]
    simp [length_cctx, hz]

theorem CtxEq.unit_right {z : CExpr S} (hz : plusVarCount z = 0) (hz₁ : wordPerm σ (CExpr.ctgt X ws z) = 1)
    (y : CExpr S) : CtxEq X ws σ (.tensor y z) y := by
  refine ⟨?_, ?_, ?_⟩
  · simp [CExpr.ctgt, wordPerm_append, hz₁]
  · simp [plusVarLeaves, leaves_nil_of_pvc hz]
  · intro m hm
    simp only [plusVarCount, hz, Nat.add_zero] at hm
    simp only [CExpr.cctx]
    rw [getD_append_lt _ _ _ (by simp [length_cctx]; exact hm), getD_map_ctx _ _ _ (by rw [length_cctx]; exact hm),
      hz₁, one_mul]

theorem CtxEq.comp_left {z : CExpr S} (hz : plusVarCount z = 0) (y : CExpr S) : CtxEq X ws σ (.comp z y) y := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [plusVarLeaves, leaves_nil_of_pvc hz]
  · intro m hm
    simp only [CExpr.cctx]
    rw [getD_append_ge _ _ _ (by simp [length_cctx, hz])]
    simp [length_cctx, hz]

/-- **The relation passes to a second expression with the same right contexts.** -/
theorem CtxLiftRel.of_ctxEqD {h : H} {x y y' : CExpr S} {k l : List PlusVarKey}
    (H₀ : CtxLiftRel X ws σ F Nt h x k y l) (e : CtxEq X ws σ y y') : CtxLiftRel X ws σ F Nt h x k y' l := by
  intro m m' key hm hm' hlm hkm hF ho
  rw [← e.2.2 m (e.pvc ▸ hm)]
  exact (H₀ m m' key (e.pvc ▸ hm) hm' hlm hkm hF (e.cocc ▸ ho))|> fun H => concl_map H (fun l => by rw [← e.2.1]; exact l) id
    (fun hh => ⟨natLeaf_of_leaves e.2.1 hh.1, hh.2⟩)

/-- **The relation passes to a first expression with the same right contexts.** -/
theorem CtxLiftRel.of_ctxEqT {h : H} {x x' y : CExpr S} {k l : List PlusVarKey}
    (H₀ : CtxLiftRel X ws σ F Nt h x k y l) (e : CtxEq X ws σ x x') : CtxLiftRel X ws σ F Nt h x' k y l := by
  intro m m' key hm hm' hlm hkm hF ho
  rw [← e.2.2 m' (e.pvc ▸ hm')]
  exact (H₀ m m' key hm (e.pvc ▸ hm') hlm hkm hF ho)|> fun H => concl_map H (fun l => by rw [← e.2.1]; exact l) id (fun hh => ⟨hh.1, natLeaf_of_leaves e.2.1 hh.2⟩)

/-! ## Arms without variables -/

theorem CtxLiftRel.compT_right {h : H} {x y z : CExpr S} {k l : List PlusVarKey} (hz : plusVarCount z = 0)
    (H₀ : CtxLiftRel X ws σ F Nt h x k y l) : CtxLiftRel X ws σ F Nt h (.comp x z) k y l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount, hz, Nat.add_zero] at hm'
  simp only [CExpr.cctx]
  rw [getD_append_lt _ _ _ (by rw [length_cctx]; exact hm')]
  exact (H₀ m m' key hm hm' hlm hkm hF ho)|> fun H => concl_map H (fun l => by rw [leafGet_left (c := CExpr.comp x z) (g := z) rfl hm']; exact l) id
    (fun hh => ⟨hh.1, natLeaf_append_left (g := z) rfl hh.2⟩)

theorem CtxLiftRel.compT_left {h : H} {x y z : CExpr S} {k l : List PlusVarKey} (hz : plusVarCount z = 0)
    (H₀ : CtxLiftRel X ws σ F Nt h x k y l) : CtxLiftRel X ws σ F Nt h (.comp z x) k y l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount, hz, Nat.zero_add] at hm'
  simp only [CExpr.cctx]
  rw [getD_append_ge _ _ _ (by rw [length_cctx, hz]; omega), length_cctx, hz, Nat.sub_zero]
  refine (H₀ m m' key hm hm' hlm hkm hF ho)|> fun H => concl_map H (fun l => by rw [leafGet_zero_left (c := CExpr.comp z x) rfl hz]; exact l) id (fun hh => ⟨hh.1, ?_⟩)
  have := natLeaf_append_right (f := z) (c := .comp z x) rfl hh.2
  rwa [hz, Nat.zero_add] at this

theorem CtxLiftRel.tensorT_left {h : H} {x y z : CExpr S} {k l : List PlusVarKey} (hz : plusVarCount z = 0)
    (H₀ : CtxLiftRel X ws σ F Nt (h * wordPerm σ (CExpr.ctgt X ws z)) x k y l) :
    CtxLiftRel X ws σ F Nt h (.tensor x z) k y l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount, hz, Nat.add_zero] at hm'
  simp only [CExpr.cctx]
  rw [getD_append_lt _ _ _ (by simp [length_cctx]; exact hm'), getD_map_ctx _ _ _ (by rw [length_cctx]; exact hm')]
  refine (H₀ m m' key hm hm' hlm hkm hF ho)|> fun H => concl_map H (fun l => by rw [leafGet_left (c := CExpr.tensor x z) (g := z) rfl hm']; exact l) (fun e => ?_)
    (fun hh => ⟨hh.1, natLeaf_append_left (g := z) rfl hh.2⟩)
  rw [e]; group

theorem CtxLiftRel.tensorT_right {h : H} {x y z : CExpr S} {k l : List PlusVarKey} (hz : plusVarCount z = 0)
    (H₀ : CtxLiftRel X ws σ F Nt h x k y l) : CtxLiftRel X ws σ F Nt h (.tensor z x) k y l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount, hz, Nat.zero_add] at hm'
  simp only [CExpr.cctx]
  rw [getD_append_ge _ _ _ (by simp [length_cctx, hz]), List.length_map, length_cctx, hz, Nat.sub_zero]
  refine (H₀ m m' key hm hm' hlm hkm hF ho)|> fun H => concl_map H (fun l => by rw [leafGet_zero_left (c := CExpr.tensor z x) rfl hz]; exact l) id (fun hh => ⟨hh.1, ?_⟩)
  have := natLeaf_append_right (f := z) (c := .tensor z x) rfl hh.2
  rwa [hz, Nat.zero_add] at this

theorem CtxLiftRel.compD_right {h : H} {x y z : CExpr S} {k l : List PlusVarKey} (hz : plusVarCount z = 0)
    (H₀ : CtxLiftRel X ws σ F Nt h x k y l) : CtxLiftRel X ws σ F Nt h x k (.comp y z) l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount, hz, Nat.add_zero] at hm
  simp only [CExpr.cctx, CExpr.cocc] at ho ⊢
  rw [getD_append_lt _ _ _ (by rw [length_cctx]; exact hm)]
  rw [List.getElem?_append_left (by rw [length_cocc]; exact hm)] at ho
  exact (H₀ m m' key hm hm' hlm hkm hF ho)|> fun H => concl_map H (fun l => by rw [leafGet_left (c := CExpr.comp y z) (g := z) rfl hm]; exact l) id
    (fun hh => ⟨natLeaf_append_left (g := z) rfl hh.1, hh.2⟩)

theorem CtxLiftRel.compD_left {h : H} {x y z : CExpr S} {k l : List PlusVarKey} (hz : plusVarCount z = 0)
    (H₀ : CtxLiftRel X ws σ F Nt h x k y l) : CtxLiftRel X ws σ F Nt h x k (.comp z y) l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount, hz, Nat.zero_add] at hm
  simp only [CExpr.cctx, CExpr.cocc] at ho ⊢
  rw [getD_append_ge _ _ _ (by rw [length_cctx, hz]; omega), length_cctx, hz, Nat.sub_zero]
  rw [List.getElem?_append_right (by rw [length_cocc, hz]; omega), length_cocc, hz, Nat.sub_zero] at ho
  refine (H₀ m m' key hm hm' hlm hkm hF ho)|> fun H => concl_map H (fun l => by rw [leafGet_zero_left (c := CExpr.comp z y) rfl hz]; exact l) id (fun hh => ⟨?_, hh.2⟩)
  have := natLeaf_append_right (f := z) (c := .comp z y) rfl hh.1
  rwa [hz, Nat.zero_add] at this

theorem CtxLiftRel.tensorD_left {h : H} {x y z : CExpr S} {k l : List PlusVarKey} (hz : plusVarCount z = 0)
    (H₀ : CtxLiftRel X ws σ F Nt ((wordPerm σ (CExpr.ctgt X ws z))⁻¹ * h) x k y l) :
    CtxLiftRel X ws σ F Nt h x k (.tensor y z) l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount, hz, Nat.add_zero] at hm
  simp only [CExpr.cctx, CExpr.cocc] at ho ⊢
  rw [List.getElem?_append_left (by rw [length_cocc]; exact hm)] at ho
  rw [getD_append_lt _ _ _ (by simp [length_cctx]; exact hm), getD_map_ctx _ _ _ (by rw [length_cctx]; exact hm)]
  refine (H₀ m m' key hm hm' hlm hkm hF ho)|> fun H => concl_map H (fun l => by rw [leafGet_left (c := CExpr.tensor y z) (g := z) rfl hm]; exact l) (fun e => ?_)
    (fun hh => ⟨natLeaf_append_left (g := z) rfl hh.1, hh.2⟩)
  rw [e]; group

theorem CtxLiftRel.tensorD_right {h : H} {x y z : CExpr S} {k l : List PlusVarKey} (hz : plusVarCount z = 0)
    (H₀ : CtxLiftRel X ws σ F Nt h x k y l) : CtxLiftRel X ws σ F Nt h x k (.tensor z y) l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount, hz, Nat.zero_add] at hm
  simp only [CExpr.cctx, CExpr.cocc] at ho ⊢
  rw [getD_append_ge _ _ _ (by simp [length_cctx, hz]), List.length_map, length_cctx, hz, Nat.sub_zero]
  rw [List.getElem?_append_right (by rw [length_cocc, hz]; omega), length_cocc, hz, Nat.sub_zero] at ho
  refine (H₀ m m' key hm hm' hlm hkm hF ho)|> fun H => concl_map H (fun l => by rw [leafGet_zero_left (c := CExpr.tensor z y) rfl hz]; exact l) id (fun hh => ⟨?_, hh.2⟩)
  have := natLeaf_append_right (f := z) (c := .tensor z y) rfl hh.1
  rwa [hz, Nat.zero_add] at this

/-! ## Other forms -/

theorem CtxLiftRel.of_count_zero {h : H} {x y : CExpr S} {k l : List PlusVarKey} (hy : plusVarCount y = 0) :
    CtxLiftRel X ws σ F Nt h x k y l := fun m _ _ hm => absurd hm (by omega)

theorem CtxLiftRel.congr {h h' : H} {x y : CExpr S} {k l : List PlusVarKey} (e : h = h')
    (H₀ : CtxLiftRel X ws σ F Nt h x k y l) : CtxLiftRel X ws σ F Nt h' x k y l := e ▸ H₀

/-- **An expression with keys listing its variables once each is related to itself at `h = 1`.** -/
theorem CtxLiftRel.refl {x : CExpr S} {k : List PlusVarKey} (hnd : k.Nodup) : CtxLiftRel X ws σ F Nt 1 x k x k := by
  intro m m' key hm hm' hlm hkm _ _
  have hmk : m < k.length := (List.getElem?_eq_some_iff.mp hlm).1
  have hmk' : m' < k.length := (List.getElem?_eq_some_iff.mp hkm).1
  have e : m = m' := (List.Nodup.getElem_inj_iff hnd).mp (by
    rw [List.getElem?_eq_getElem hmk] at hlm
    rw [List.getElem?_eq_getElem hmk'] at hkm
    exact (Option.some.inj hlm).trans (Option.some.inj hkm).symm)
  subst e
  exact ⟨rfl, Or.inl (one_mul _).symm⟩

/-- **Variables of the first expression placed after those of a related arm**, their keys meeting none of the keys of
the second expression outside `F`. -/
theorem CtxLiftRel.compT_extra {h : H} {x₁ x₂ y : CExpr S} {k₁ k₂ l : List PlusVarKey}
    (H₀ : CtxLiftRel X ws σ F Nt h x₁ k₁ y l) (hk : k₁.length = plusVarCount x₁)
    (hd : ∀ key ∈ l, key ∈ k₂ → F key) : CtxLiftRel X ws σ F Nt h (.comp x₁ x₂) (k₁ ++ k₂) y l := by
  intro m m' key hm hm' hlm hkm hF ho
  simp only [plusVarCount] at hm'
  simp only [CExpr.cctx]
  by_cases hmx : m' < plusVarCount x₁
  · rw [List.getElem?_append_left (by omega)] at hkm
    rw [getD_append_lt _ _ _ (by rw [length_cctx]; exact hmx)]
    exact (H₀ m m' key hm hmx hlm hkm hF ho)|> fun H => concl_map H (fun l => by rw [leafGet_left (c := CExpr.comp x₁ x₂) (g := x₂) rfl hmx]; exact l) id
      (fun hh => ⟨hh.1, natLeaf_append_left (g := x₂) rfl hh.2⟩)
  · rw [List.getElem?_append_right (by omega)] at hkm
    exact absurd (hd key (List.mem_of_getElem? hlm) (List.mem_of_getElem? hkm)) hF

end SymPlGH.Paper.Section14Record
