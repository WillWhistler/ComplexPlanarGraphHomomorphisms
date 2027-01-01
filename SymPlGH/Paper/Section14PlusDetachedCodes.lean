module

public import SymPlGH.Paper.Section14PlusPartialSim
public import SymPlGH.Paper.Section14PlusPartialDenInterchange

/-!
# The prescribed codes of a composite and of a tensor product, arm by arm (proof of Lemma 14.36)

The codes that a valuation prescribes in absolute names at the coordinates of the variables of an expression
(`PTData.keyCodesL`) split along the arms of a composite or a tensor product: the root carries none, the first arm
the codes of its own variables with the first part of the keys, read at the lift of the arm, and the second arm those
of its variables with the rest of the keys (`keyCodesL_zero`, `keyCodesL_armL`, `keyCodesL_armR`). The coordinates
are those of `CExpr.expandVars`: the variables of the first arm shifted by one, those of the second by one more than the
arity of the first arm.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

/-- **The key at a coordinate**: the key of the variable whose coordinate it is, where there is one. -/
def coordKey (ks : List PlusVarKey) (ps : List ℕ) (j : ℕ) : Option PlusVarKey :=
  if h : ∃ m : ℕ, ps[m]? = some j then ks[Classical.choose h]? else none

theorem choose_idx_of_nodup {ps : List ℕ} (hps : ps.Nodup) {j : ℕ} (h : ∃ m : ℕ, ps[m]? = some j) {m : ℕ}
    (hm : ps[m]? = some j) : Classical.choose h = m := by
  have hc := Classical.choose_spec h
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp hc
  obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.mp hm
  exact (hps.getElem_inj_iff).mp (e1.trans e2.symm)

theorem coordKey_of_get {ks : List PlusVarKey} {ps : List ℕ} (hps : ps.Nodup) {m j : ℕ} (hm : ps[m]? = some j) :
    coordKey ks ps j = ks[m]? := by
  unfold coordKey
  rw [dite_eq_left_of_eq_true (eq_true ⟨m, hm⟩), choose_idx_of_nodup hps ⟨m, hm⟩ hm]

theorem coordKey_of_not {ks : List PlusVarKey} {ps : List ℕ} {j : ℕ} (h : ∀ m : ℕ, ps[m]? ≠ some j) :
    coordKey ks ps j = none := by
  unfold coordKey
  rw [dite_eq_right_of_eq_false (eq_false (fun ⟨m, hm⟩ => h m hm))]

/-- The shifted coordinates of two arms. -/
def armCoords (a : ℕ) (pf pg : List ℕ) : List ℕ := pf.map (· + 1) ++ pg.map (· + (1 + a))

theorem nodup_armCoords {a : ℕ} {pf pg : List ℕ} (hf : pf.Nodup) (hg : pg.Nodup) (hb : ∀ p ∈ pf, p < a) :
    (armCoords a pf pg).Nodup := by
  unfold armCoords
  refine List.nodup_append.mpr ⟨hf.map (fun x y h => by simpa using h), hg.map (fun x y h => by simpa using h), ?_⟩
  intro x hx y hy hxy
  obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
  obtain ⟨y', -, rfl⟩ := List.mem_map.mp hy
  have := hb x' hx'
  omega

/-- The root of two arms carries no key. -/
theorem coordKey_armCoords_zero (ks : List PlusVarKey) (a : ℕ) (pf pg : List ℕ) :
    coordKey ks (armCoords a pf pg) 0 = none := by
  apply coordKey_of_not
  intro m hm
  have hmem := List.mem_of_getElem? hm
  unfold armCoords at hmem
  rcases List.mem_append.mp hmem with h | h
  · obtain ⟨x, -, hx⟩ := List.mem_map.mp h; omega
  · obtain ⟨x, -, hx⟩ := List.mem_map.mp h; omega

theorem armCoords_getElem?_cases {a : ℕ} {pf pg : List ℕ} {m x : ℕ} (hm : (armCoords a pf pg)[m]? = some x) :
    (∃ p, pf[m]? = some p ∧ x = p + 1) ∨ (pf.length ≤ m ∧ ∃ p, pg[m - pf.length]? = some p ∧ x = p + (1 + a)) := by
  unfold armCoords at hm
  by_cases hml : m < pf.length
  · rw [List.getElem?_append_left (by simpa using hml), List.getElem?_map] at hm
    left
    cases h : pf[m]? with
    | none => rw [h] at hm; cases hm
    | some p => rw [h] at hm; exact ⟨p, rfl, (Option.some.inj hm).symm⟩
  · rw [List.getElem?_append_right (by simpa using hml), List.getElem?_map, List.length_map] at hm
    right
    refine ⟨by omega, ?_⟩
    cases h : pg[m - pf.length]? with
    | none => rw [h] at hm; cases hm
    | some p => rw [h] at hm; exact ⟨p, rfl, (Option.some.inj hm).symm⟩

/-- **The keys of the first arm.** -/
theorem coordKey_armCoords_left {kf kg : List PlusVarKey} {a : ℕ} {pf pg : List ℕ} (hlen : kf.length = pf.length)
    (hf : pf.Nodup) (hg : pg.Nodup) (hb : ∀ p ∈ pf, p < a) (j : ℕ) (hj : j < a) :
    coordKey (kf ++ kg) (armCoords a pf pg) (1 + j) = coordKey kf pf j := by
  have hN := nodup_armCoords hf hg hb
  by_cases h : ∃ m : ℕ, pf[m]? = some j
  · obtain ⟨m, hm⟩ := h
    have hml : m < pf.length := (List.getElem?_eq_some_iff.mp hm).1
    rw [coordKey_of_get hf hm]
    have hm' : (armCoords a pf pg)[m]? = some (1 + j) := by
      unfold armCoords
      rw [List.getElem?_append_left (by simpa using hml), List.getElem?_map, hm]
      simp [Nat.add_comm]
    rw [coordKey_of_get hN hm', List.getElem?_append_left (by omega)]
  · rw [coordKey_of_not (fun m hm => h ⟨m, hm⟩)]
    apply coordKey_of_not
    intro m hm
    rcases armCoords_getElem?_cases hm with ⟨p, hp, e⟩ | ⟨-, p, -, e⟩
    · exact h ⟨m, by rw [hp]; congr 1; omega⟩
    · omega

/-- **The keys of the second arm.** -/
theorem coordKey_armCoords_right {kf kg : List PlusVarKey} {a : ℕ} {pf pg : List ℕ} (hlen : kf.length = pf.length)
    (hf : pf.Nodup) (hg : pg.Nodup) (hb : ∀ p ∈ pf, p < a) (j : ℕ) :
    coordKey (kf ++ kg) (armCoords a pf pg) (1 + a + j) = coordKey kg pg j := by
  have hN := nodup_armCoords hf hg hb
  by_cases h : ∃ m : ℕ, pg[m]? = some j
  · obtain ⟨m, hm⟩ := h
    rw [coordKey_of_get hg hm]
    have hm' : (armCoords a pf pg)[pf.length + m]? = some (1 + a + j) := by
      unfold armCoords
      rw [List.getElem?_append_right (by simp), List.getElem?_map, List.length_map,
        Nat.add_sub_cancel_left, hm]
      simp only [Option.map_some, Option.some.injEq]
      omega
    rw [coordKey_of_get hN hm', List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  · rw [coordKey_of_not (fun m hm => h ⟨m, hm⟩)]
    apply coordKey_of_not
    intro m hm
    rcases armCoords_getElem?_cases hm with ⟨p, hp, e⟩ | ⟨-, p, hp, e⟩
    · have := hb p (List.mem_of_getElem? hp)
      omega
    · exact h ⟨m - pf.length, by rw [hp]; congr 1; omega⟩

theorem coordKey_of_ge {ks : List PlusVarKey} {ps : List ℕ} {a : ℕ} (hb : ∀ p ∈ ps, p < a) {j : ℕ} (hj : a ≤ j) :
    coordKey ks ps j = none := by
  apply coordKey_of_not
  intro m hm
  have := hb j (List.mem_of_getElem? hm)
  omega

/-! ## The codes in absolute names -/

theorem coordCoupon_comp_left {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) {j : ℕ}
    (hj : j < Expr.arity f) : Expr.coordCoupon (Expr.comp f g) (1 + j) = Expr.coordCoupon f j := by
  rw [Nat.add_comm, Expr.coordCoupon, if_pos hj]

theorem coordCoupon_comp_right {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (j : ℕ) :
    Expr.coordCoupon (Expr.comp f g) (1 + Expr.arity f + j) = Expr.coordCoupon g j := by
  rw [show 1 + Expr.arity f + j = (Expr.arity f + j) + 1 by omega, Expr.coordCoupon, if_neg (by omega),
    Nat.add_sub_cancel_left]

theorem coordCoupon_tensor_left {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') {j : ℕ}
    (hj : j < Expr.arity f) : Expr.coordCoupon (Expr.tensor f g) (1 + j) = Expr.coordCoupon f j := by
  rw [Nat.add_comm, Expr.coordCoupon, if_pos hj]

theorem coordCoupon_tensor_right {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (j : ℕ) :
    Expr.coordCoupon (Expr.tensor f g) (1 + Expr.arity f + j) = Expr.coordCoupon g j := by
  rw [show 1 + Expr.arity f + j = (Expr.arity f + j) + 1 by omega, Expr.coordCoupon, if_neg (by omega),
    Nat.add_sub_cancel_left]

variable (Dt : PTData S d)

/-- The codes in absolute names through the key at a coordinate. -/
theorem keyCodesL_eq (ρ : Dt.H) {u v : List (Fin n)} (e : Expr S u v) (α : PlusVarKey → Option (Fin d))
    (ks : List PlusVarKey) (ps : List ℕ) (j : ℕ) :
    Dt.keyCodesL ρ e α ks ps j = ((coordKey ks ps j).bind α).map fun x =>
      if (Expr.coordCoupon e j).isSome then Dt.occMove (@coordLift n S Dt.H Dt.grp Dt.σ ρ u v e j) x else x := by
  unfold PTData.keyCodesL coordKey
  split_ifs <;> rfl

/-- **The root of a composite carries no prescribed code.** -/
theorem keyCodesL_comp_zero (ρ : Dt.H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (α : PlusVarKey → Option (Fin d)) (ks : List PlusVarKey) (pf pg : List ℕ) :
    Dt.keyCodesL ρ (Expr.comp f g) α ks (armCoords (Expr.arity f) pf pg) 0 = none := by
  rw [keyCodesL_eq, coordKey_armCoords_zero]; rfl

/-- **The root of a tensor product carries no prescribed code.** -/
theorem keyCodesL_tensor_zero (ρ : Dt.H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (α : PlusVarKey → Option (Fin d)) (ks : List PlusVarKey) (pf pg : List ℕ) :
    Dt.keyCodesL ρ (Expr.tensor f g) α ks (armCoords (Expr.arity f) pf pg) 0 = none := by
  rw [keyCodesL_eq, coordKey_armCoords_zero]; rfl

/-- **The codes of the first arm of a composite.** -/
theorem keyCodesL_comp_armL (ρ : Dt.H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (α : PlusVarKey → Option (Fin d)) {kf kg : List PlusVarKey} {pf pg : List ℕ} (hlen : kf.length = pf.length)
    (hf : pf.Nodup) (hg : pg.Nodup) (hb : ∀ p ∈ pf, p < Expr.arity f) :
    cArmL f (Dt.keyCodesL ρ (Expr.comp f g) α (kf ++ kg) (armCoords (Expr.arity f) pf pg)) =
      Dt.keyCodesL ρ f α kf pf := by
  funext j
  unfold cArmL
  split_ifs with hj
  · rw [keyCodesL_eq, keyCodesL_eq, coordKey_armCoords_left hlen hf hg hb j hj, coordCoupon_comp_left f g hj]
    let _ := Dt.grp
    rw [coordLift_comp_left Dt.σ ρ f g hj]
  · rw [keyCodesL_eq, coordKey_of_ge hb (not_lt.mp hj)]; rfl

/-- **The codes of the second arm of a composite.** -/
theorem keyCodesL_comp_armR (ρ : Dt.H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (α : PlusVarKey → Option (Fin d)) {kf kg : List PlusVarKey} {pf pg : List ℕ} (hlen : kf.length = pf.length)
    (hf : pf.Nodup) (hg : pg.Nodup) (hb : ∀ p ∈ pf, p < Expr.arity f) :
    cArmR f (Dt.keyCodesL ρ (Expr.comp f g) α (kf ++ kg) (armCoords (Expr.arity f) pf pg)) =
      Dt.keyCodesL ρ g α kg pg := by
  funext j
  unfold cArmR
  rw [keyCodesL_eq, keyCodesL_eq, coordKey_armCoords_right hlen hf hg hb j, coordCoupon_comp_right f g j]
  let _ := Dt.grp
  rw [coordLift_comp_right Dt.σ ρ f g j]

/-- **The codes of the first arm of a tensor product**, read at the left lift past the output of the second arm. -/
theorem keyCodesL_tensor_armL (ρ : Dt.H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (α : PlusVarKey → Option (Fin d)) {kf kg : List PlusVarKey} {pf pg : List ℕ} (hlen : kf.length = pf.length)
    (hf : pf.Nodup) (hg : pg.Nodup) (hb : ∀ p ∈ pf, p < Expr.arity f) :
    cArmL f (Dt.keyCodesL ρ (Expr.tensor f g) α (kf ++ kg) (armCoords (Expr.arity f) pf pg)) =
      Dt.keyCodesL (@leftLift n Dt.H Dt.grp Dt.σ v' ρ) f α kf pf := by
  funext j
  unfold cArmL
  split_ifs with hj
  · rw [keyCodesL_eq, keyCodesL_eq, coordKey_armCoords_left hlen hf hg hb j hj, coordCoupon_tensor_left f g hj]
    let _ := Dt.grp
    rw [coordLift_tensor_left Dt.σ ρ f g hj]
  · rw [keyCodesL_eq, coordKey_of_ge hb (not_lt.mp hj)]; rfl

/-- **The codes of the second arm of a tensor product.** -/
theorem keyCodesL_tensor_armR (ρ : Dt.H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (α : PlusVarKey → Option (Fin d)) {kf kg : List PlusVarKey} {pf pg : List ℕ} (hlen : kf.length = pf.length)
    (hf : pf.Nodup) (hg : pg.Nodup) (hb : ∀ p ∈ pf, p < Expr.arity f) :
    cArmR f (Dt.keyCodesL ρ (Expr.tensor f g) α (kf ++ kg) (armCoords (Expr.arity f) pf pg)) =
      Dt.keyCodesL ρ g α kg pg := by
  funext j
  unfold cArmR
  rw [keyCodesL_eq, keyCodesL_eq, coordKey_armCoords_right hlen hf hg hb j, coordCoupon_tensor_right f g j]
  let _ := Dt.grp
  rw [coordLift_tensor_right Dt.σ ρ f g j]

/-- **The codes of a composite as the codes of a node with two arms.** -/
theorem keyCodesL_comp_nodeCodes (ρ : Dt.H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (α : PlusVarKey → Option (Fin d)) {kf kg : List PlusVarKey} {pf pg : List ℕ} (hlen : kf.length = pf.length)
    (hf : pf.Nodup) (hg : pg.Nodup) (hb : ∀ p ∈ pf, p < Expr.arity f) :
    Dt.keyCodesL ρ (Expr.comp f g) α (kf ++ kg) (armCoords (Expr.arity f) pf pg) =
      nodeCodes (Expr.arity f) (Dt.keyCodesL ρ f α kf pf) (Dt.keyCodesL ρ g α kg pg) := by
  funext j
  cases j with
  | zero => exact keyCodesL_comp_zero Dt ρ f g α _ pf pg
  | succ j =>
    simp only [nodeCodes]
    split_ifs with hj
    · have := congrFun (keyCodesL_comp_armL Dt ρ f g α (kg := kg) hlen hf hg hb) j
      unfold cArmL at this
      rw [if_pos hj, Nat.add_comm] at this
      exact this
    · have := congrFun (keyCodesL_comp_armR Dt ρ f g α (kg := kg) hlen hf hg hb) (j - Expr.arity f)
      unfold cArmR at this
      rw [show 1 + Expr.arity f + (j - Expr.arity f) = j + 1 by omega] at this
      exact this

/-- **The codes of a tensor product as the codes of a node with two arms**, the first at the left lift. -/
theorem keyCodesL_tensor_nodeCodes (ρ : Dt.H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (α : PlusVarKey → Option (Fin d)) {kf kg : List PlusVarKey} {pf pg : List ℕ} (hlen : kf.length = pf.length)
    (hf : pf.Nodup) (hg : pg.Nodup) (hb : ∀ p ∈ pf, p < Expr.arity f) :
    Dt.keyCodesL ρ (Expr.tensor f g) α (kf ++ kg) (armCoords (Expr.arity f) pf pg) =
      nodeCodes (Expr.arity f) (Dt.keyCodesL (@leftLift n Dt.H Dt.grp Dt.σ v' ρ) f α kf pf)
        (Dt.keyCodesL ρ g α kg pg) := by
  funext j
  cases j with
  | zero => exact keyCodesL_tensor_zero Dt ρ f g α _ pf pg
  | succ j =>
    simp only [nodeCodes]
    split_ifs with hj
    · have := congrFun (keyCodesL_tensor_armL Dt ρ f g α (kg := kg) hlen hf hg hb) j
      unfold cArmL at this
      rw [if_pos hj, Nat.add_comm] at this
      exact this
    · have := congrFun (keyCodesL_tensor_armR Dt ρ f g α (kg := kg) hlen hf hg hb) (j - Expr.arity f)
      unfold cArmR at this
      rw [show 1 + Expr.arity f + (j - Expr.arity f) = j + 1 by omega] at this
      exact this

/-- **No keys, no codes.** -/
theorem keyCodesL_nil (ρ : Dt.H) {u v : List (Fin n)} (e : Expr S u v) (α : PlusVarKey → Option (Fin d))
    (ps : List ℕ) : Dt.keyCodesL ρ e α [] ps = noCodes := by
  funext j
  rw [keyCodesL_eq]
  unfold coordKey
  split_ifs <;> rfl

end SymPlGH.Paper.Section14Record
