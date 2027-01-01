module

public import SymPlGH.Paper.Section14PlusPartialDen
public import SymPlGH.Evaluation.Odd.Record.Consistency
public import SymPlGH.Paper.Section14PlusPartialSim

/-!
# A natural local tensor in the summed term at the unit (proof of Lemma 14.36, with Lemma 14.43, 'Trees')

The equality tensor of two legs of a detached tree, `A^∨ A → []`, is natural at every lift. Read at the unit with a
prescribed list, a natural coupon is its conjugated value at the list `1` and vanishes at every other list
(`partDen_coupon_natural`, Lemma 13.27, rule 1); so its code is forced, and the value it contributes commutes with the
left action of `R` (`partDen_coupon_natural_twisted`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators Kronecker

attribute [local instance] Classical.propDecidable

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
  {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {H : Type} [Group H] (σ : Fin n → H)
  (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
  (B : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ}
  (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **A natural coupon with a prescribed list, at the unit** (Lemma 13.27, rule 1): its conjugated value at the list
`1`, zero at every other list. -/
theorem partDen_coupon_natural (hB : ∀ t, B t * R.adj (B t) = 1) (ρ : H) (k : Fin S.coupons)
    (hk : R.LiftNatural laws dim σ P mat B ρ k) (c : ℕ → Option (Fin d)) (g : R.Perms)
    (h0 : c 0 = some (code g)) (hc : ∀ j, 0 < j → c j = none) :
    partDen R laws dim σ P mat B Θ code hr ρ (Expr.coupon k) c =
      if g = 1 then
        conjugate (wordPassageAt σ P (S.input k) (leftLift σ (S.input k) ρ))
          (wordPassageAt σ P (S.output k) (leftLift σ (S.output k) ρ)) (mat k)
      else 0 := by
  unfold partDen
  rw [partTerm_coupon code hr _ dim σ P mat _ Θ ρ k c g h0 hc]
  change atUnit (R.regAlgebra laws) (Expr.resolve (R.conjResolution (B _) g)
    (completion (R.regAlgebra laws) _ _ (mat k))) = _
  rw [completion_eq_leftExtend]
  have hU : R.TwistedBy laws (R.slotAction 1 * B (nodeTwist σ (S.input k) (S.output k) ρ))
      (conjugate (wordPassageAt σ P (S.input k) (leftLift σ (S.input k) ρ))
        (wordPassageAt σ P (S.output k) (leftLift σ (S.output k) ρ)) (mat k)) := by
    rw [laws.slotAction_one, Matrix.one_mul]
    exact hk
  rw [R.atUnit_resolve_twistedBy (hB _) hU g]
  by_cases h : g = 1
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **At a list other than `1` a natural coupon vanishes at the unit.** -/
theorem partDen_coupon_natural_ne (hB : ∀ t, B t * R.adj (B t) = 1) (ρ : H) (k : Fin S.coupons)
    (hk : R.LiftNatural laws dim σ P mat B ρ k) (c : ℕ → Option (Fin d)) (g : R.Perms)
    (h0 : c 0 = some (code g)) (hc : ∀ j, 0 < j → c j = none) (hg : g ≠ 1) :
    partDen R laws dim σ P mat B Θ code hr ρ (Expr.coupon k) c = 0 := by
  rw [partDen_coupon_natural R laws dim σ P mat B Θ code hr hB ρ k hk c g h0 hc]
  simp [hg]

/-- **At the list `1` a natural coupon of twist one commutes with the left action at the unit.** -/
theorem partDen_coupon_natural_twisted (hB : ∀ t, B t * R.adj (B t) = 1) (hB1 : B 1 = 1) (ρ : H)
    (k : Fin S.coupons) (hk : R.LiftNatural laws dim σ P mat B ρ k)
    (ht : nodeTwist σ (S.input k) (S.output k) ρ = 1) (c : ℕ → Option (Fin d))
    (h0 : c 0 = some (code 1)) (hc : ∀ j, 0 < j → c j = none) :
    R.TwistedBy laws 1 (partDen R laws dim σ P mat B Θ code hr ρ (Expr.coupon k) c) := by
  rw [partDen_coupon_natural R laws dim σ P mat B Θ code hr hB ρ k hk c 1 h0 hc]
  simp only [↓reduceIte]
  have := hk
  unfold LiftNatural at this
  rwa [ht, hB1] at this

/-- **The forced code is kept by the move to a lift**: if the move of codes to a lift fixes the code of `1` and is
injective, a moved code is that of `1` exactly when the code is. -/
theorem move_code_one_iff (move : Fin d → Fin d) (hinj : Function.Injective move) (h1 : move (code 1) = code 1)
    (x : Fin d) : move x = code 1 ↔ x = code 1 := by
  constructor
  · intro h
    exact hinj (h.trans h1.symm)
  · rintro rfl
    exact h1

/-! ## A natural coupon at the list `1` is read as a free part -/

/-- The summed term at the resolutions read through `B`. -/
local notation "𝐏𝐓" => partTerm code hr (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) Θ

/-- **No prescribed code at the roots of composites and tensor products.** -/
def NoInner : ∀ {u v : List (Fin n)}, Expr S u v → (ℕ → Option (Fin d)) → Prop
  | _, _, .comp f g, c => c 0 = none ∧ NoInner f (cArmL f c) ∧ NoInner g (cArmR f c)
  | _, _, .tensor f g, c => c 0 = none ∧ NoInner f (cArmL f c) ∧ NoInner g (cArmR f c)
  | _, _, _, _ => True

/-- **Two prescriptions of codes differing only at natural coupons**, which carry the list `1` in the first and no code
in the second. -/
def NatCodes (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (c c' : ℕ → Option (Fin d)) : Prop :=
  ∀ j, c j = c' j ∨ (c j = some (code 1) ∧ c' j = none ∧
    ∃ k, Expr.coordCoupon e j = some k ∧ R.LiftNatural laws dim σ P mat B (coordLift σ ρ e j) k)

/-- A coupon with a prescribed code past its label has no agreeing labelling. -/
theorem partTerm_coupon_of_tail (ρ : H) (k : Fin S.coupons) (c : ℕ → Option (Fin d)) {j : ℕ} {x : Fin d}
    (hj : c (j + 1) = some x) : 𝐏𝐓 ρ (Expr.coupon k) c = 0 := by
  unfold partTerm
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [if_neg]
  intro ha
  have := ha (j + 1) x hj
  simp [Expr.encode] at this

/-- **A natural coupon at the list `1` is its completed value**: the resolution of its reference edge at `1` keeps it. -/
theorem liftTerm_coupon_natural_one (hB : ∀ t, B t * R.adj (B t) = 1) (ρ : H) (k : Fin S.coupons)
    (hk : R.LiftNatural laws dim σ P mat B ρ k) :
    Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ
        (Expr.coupon k) (1 : R.Perms) =
      completion (R.regAlgebra laws) (wordPassageAt σ P (S.input k) (leftLift σ (S.input k) ρ))
        (wordPassageAt σ P (S.output k) (leftLift σ (S.output k) ρ)) (mat k) := by
  rw [eq_leftExtend_atUnit laws (liftTerm_leftLinear laws dim σ P mat B readers Θ ρ (Expr.coupon k) 1),
    completion_eq_leftExtend]
  congr 1
  change atUnit (R.regAlgebra laws) (Expr.resolve (R.conjResolution (B _) 1)
    (completion (R.regAlgebra laws) _ _ (mat k))) = _
  rw [completion_eq_leftExtend]
  have hU : R.TwistedBy laws (R.slotAction 1 * B (nodeTwist σ (S.input k) (S.output k) ρ))
      (conjugate (wordPassageAt σ P (S.input k) (leftLift σ (S.input k) ρ))
        (wordPassageAt σ P (S.output k) (leftLift σ (S.output k) ρ)) (mat k)) := by
    rw [laws.slotAction_one, Matrix.one_mul]
    exact hk
  rw [R.atUnit_resolve_twistedBy (hB _) hU 1]
  simp

/-- **A natural coupon at another list vanishes.** -/
theorem liftTerm_coupon_natural_ne (hB : ∀ t, B t * R.adj (B t) = 1) (ρ : H) (k : Fin S.coupons)
    (hk : R.LiftNatural laws dim σ P mat B ρ k) (g : R.Perms) (hg : g ≠ 1) :
    Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ
        (Expr.coupon k) g = 0 := by
  rw [eq_leftExtend_atUnit laws (liftTerm_leftLinear laws dim σ P mat B readers Θ ρ (Expr.coupon k) g)]
  change leftExtend (R.regAlgebra laws) (atUnit (R.regAlgebra laws) (Expr.resolve (R.conjResolution (B _) g)
    (completion (R.regAlgebra laws) _ _ (mat k)))) = 0
  rw [completion_eq_leftExtend]
  have hU : R.TwistedBy laws (R.slotAction 1 * B (nodeTwist σ (S.input k) (S.output k) ρ))
      (conjugate (wordPassageAt σ P (S.input k) (leftLift σ (S.input k) ρ))
        (wordPassageAt σ P (S.output k) (leftLift σ (S.output k) ρ)) (mat k)) := by
    rw [laws.slotAction_one, Matrix.one_mul]
    exact hk
  rw [R.atUnit_resolve_twistedBy (hB _) hU g, if_neg (Ne.symm hg)]
  ext p q
  simp [leftExtend]

/-- Where no coordinate carries a coupon, two prescriptions differing only at natural coupons agree. -/
theorem natCodes_eq_of_noCoupon (ρ : H) {u v : List (Fin n)} (e : Expr S u v) {c c' : ℕ → Option (Fin d)}
    (h : NatCodes R laws dim σ P mat B code ρ e c c') (hno : ∀ j, Expr.coordCoupon e j = none) : c = c' := by
  funext j
  rcases h j with h | ⟨-, -, k, hk, -⟩
  · exact h
  · rw [hno j] at hk; cases hk

theorem natCodes_armL (ρ ρf : H) {u v : List (Fin n)} (e : Expr S u v) {u₁ v₁ : List (Fin n)} (f : Expr S u₁ v₁)
    {c c' : ℕ → Option (Fin d)} (h : NatCodes R laws dim σ P mat B code ρ e c c')
    (hcc : ∀ j, j < Expr.arity f → Expr.coordCoupon e (1 + j) = Expr.coordCoupon f j)
    (hcl : ∀ j, j < Expr.arity f → coordLift σ ρ e (1 + j) = coordLift σ ρf f j) :
    NatCodes R laws dim σ P mat B code ρf f (cArmL f c) (cArmL f c') := by
  intro j
  unfold cArmL
  split_ifs with hj
  · rcases h (1 + j) with h' | ⟨h1, h2, k, hk, hn⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h1, h2, k, by rw [← hcc j hj]; exact hk, by rw [← hcl j hj]; exact hn⟩
  · exact Or.inl rfl

theorem natCodes_armR (ρ ρg : H) {u v : List (Fin n)} (e : Expr S u v) {u₁ v₁ : List (Fin n)} (f : Expr S u₁ v₁)
    {u₂ v₂ : List (Fin n)} (g : Expr S u₂ v₂)
    {c c' : ℕ → Option (Fin d)} (h : NatCodes R laws dim σ P mat B code ρ e c c')
    (hcc : ∀ j, Expr.coordCoupon e (1 + Expr.arity f + j) = Expr.coordCoupon g j)
    (hcl : ∀ j, coordLift σ ρ e (1 + Expr.arity f + j) = coordLift σ ρg g j) :
    NatCodes R laws dim σ P mat B code ρg g (cArmR f c) (cArmR f c') := by
  intro j
  unfold cArmR
  rcases h (1 + Expr.arity f + j) with h' | ⟨h1, h2, k, hk, hn⟩
  · exact Or.inl h'
  · exact Or.inr ⟨h1, h2, k, by rw [← hcc j]; exact hk, by rw [← hcl j]; exact hn⟩

/-- **A natural coupon at the list `1` is read as a free part**: the summed term is the same when the natural coupons
carrying the list `1` carry no prescribed code. -/
theorem partTerm_natCodes (hB : ∀ t, B t * R.adj (B t) = 1)
    (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (c c' : ℕ → Option (Fin d)),
      NoInner e c → NoInner e c' → NatCodes R laws dim σ P mat B code ρ e c c' → 𝐏𝐓 ρ e c = 𝐏𝐓 ρ e c'
  | ρ, _, _, .coupon k, c, c', _, _, h => by
      have htail : ∀ j, c (j + 1) = c' (j + 1) := fun j => by
        rcases h (j + 1) with h' | ⟨-, -, k', hk', -⟩
        · exact h'
        · simp [Expr.coordCoupon] at hk'
      rcases h 0 with h0 | ⟨h1, h2, k', hk', hn⟩
      · have : c = c' := by
          funext j
          cases j with
          | zero => exact h0
          | succ j => exact htail j
        rw [this]
      · by_cases hz : ∃ j x, c (j + 1) = some x
        · obtain ⟨j, x, hx⟩ := hz
          rw [partTerm_coupon_of_tail R laws dim σ P mat B Θ code hr ρ k c hx,
            partTerm_coupon_of_tail R laws dim σ P mat B Θ code hr ρ k c' ((htail j).symm.trans hx)]
        · have hnone : ∀ j, 0 < j → c j = none := by
            intro j hj
            obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            cases hcj : c (j' + 1) with
            | none => rfl
            | some x => exact absurd ⟨j', x, hcj⟩ hz
          have hnone' : c' = fun _ => none := by
            funext j
            cases j with
            | zero => exact h2
            | succ j => rw [← htail j]; exact hnone (j + 1) (by omega)
          simp only [Expr.coordCoupon, Option.some.injEq] at hk'
          subst hk'
          rw [hnone', partTerm_free code hr _ dim σ P mat _ Θ complete readers_complete ρ,
            partTerm_coupon code hr _ dim σ P mat _ Θ ρ k c 1 h1 hnone]
          exact liftTerm_coupon_natural_one R laws dim σ P mat B Θ hB ρ k hn
  | ρ, _, _, .id w, c, c', _, _, h => by
      rw [natCodes_eq_of_noCoupon R laws dim σ P mat B code ρ _ h (fun j => by cases j <;> rfl)]
  | ρ, _, _, .read a, c, c', _, _, h => by
      rw [natCodes_eq_of_noCoupon R laws dim σ P mat B code ρ _ h (fun j => by cases j <;> rfl)]
  | ρ, _, _, .comp f g, c, c', hc, hc', h => by
      obtain ⟨h0, hf, hg⟩ := hc
      obtain ⟨h0', hf', hg'⟩ := hc'
      rw [partTerm_comp code hr _ dim σ P mat _ Θ complete ρ f g c h0,
        partTerm_comp code hr _ dim σ P mat _ Θ complete ρ f g c' h0',
        partTerm_natCodes hB complete readers_complete ρ f _ _ hf hf'
          (natCodes_armL R laws dim σ P mat B code ρ ρ _ f h
            (fun j hj => by rw [Nat.add_comm, Expr.coordCoupon, if_pos hj])
            (fun j hj => coordLift_comp_left σ ρ f g hj)),
        partTerm_natCodes hB complete readers_complete ρ g _ _ hg hg'
          (natCodes_armR R laws dim σ P mat B code ρ ρ _ f g h
            (fun j => by rw [show 1 + Expr.arity f + j = (Expr.arity f + j) + 1 by omega, Expr.coordCoupon,
              if_neg (by omega), Nat.add_sub_cancel_left])
            (fun j => coordLift_comp_right σ ρ f g j))]
  | ρ, _, _, .tensor (v' := v') f g, c, c', hc, hc', h => by
      obtain ⟨h0, hf, hg⟩ := hc
      obtain ⟨h0', hf', hg'⟩ := hc'
      rw [partTerm_tensor code hr _ dim σ P mat _ Θ complete ρ f g c h0,
        partTerm_tensor code hr _ dim σ P mat _ Θ complete ρ f g c' h0',
        partTerm_natCodes hB complete readers_complete (leftLift σ v' ρ) f _ _ hf hf'
          (natCodes_armL R laws dim σ P mat B code ρ (leftLift σ v' ρ) _ f h
            (fun j hj => by rw [Nat.add_comm, Expr.coordCoupon, if_pos hj])
            (fun j hj => coordLift_tensor_left σ ρ f g hj)),
        partTerm_natCodes hB complete readers_complete ρ g _ _ hg hg'
          (natCodes_armR R laws dim σ P mat B code ρ ρ _ f g h
            (fun j => by rw [show 1 + Expr.arity f + j = (Expr.arity f + j) + 1 by omega, Expr.coordCoupon,
              if_neg (by omega), Nat.add_sub_cancel_left])
            (fun j => coordLift_tensor_right σ ρ f g j))]

/-- **The same at the unit.** -/
theorem partDen_natCodes (hB : ∀ t, B t * R.adj (B t) = 1)
    (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (c c' : ℕ → Option (Fin d))
    (hc : NoInner e c) (hc' : NoInner e c') (h : NatCodes R laws dim σ P mat B code ρ e c c') :
    partDen R laws dim σ P mat B Θ code hr ρ e c = partDen R laws dim σ P mat B Θ code hr ρ e c' := by
  unfold partDen
  rw [partTerm_natCodes R laws dim σ P mat B Θ code hr hB complete readers_complete ρ e c c' hc hc' h]

/-- **A natural coupon at a list other than `1` makes the summed term vanish.** -/
theorem partTerm_natural_zero (hB : ∀ t, B t * R.adj (B t) = 1)
    (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (c : ℕ → Option (Fin d)), NoInner e c →
      ∀ j k g, Expr.coordCoupon e j = some k → R.LiftNatural laws dim σ P mat B (coordLift σ ρ e j) k →
        c j = some (code g) → g ≠ 1 → 𝐏𝐓 ρ e c = 0
  | ρ, _, _, .coupon k, c, _, j, k', g, hk, hn, hc, hg => by
      cases j with
      | succ j => simp [Expr.coordCoupon] at hk
      | zero =>
        simp only [Expr.coordCoupon, Option.some.injEq] at hk
        subst hk
        by_cases hz : ∃ j x, c (j + 1) = some x
        · obtain ⟨j, x, hx⟩ := hz
          exact partTerm_coupon_of_tail R laws dim σ P mat B Θ code hr ρ _ c hx
        · have hnone : ∀ j, 0 < j → c j = none := by
            intro j hj
            obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            cases hcj : c (j' + 1) with
            | none => rfl
            | some x => exact absurd ⟨j', x, hcj⟩ hz
          rw [partTerm_coupon code hr _ dim σ P mat _ Θ ρ _ c g hc hnone]
          exact liftTerm_coupon_natural_ne R laws dim σ P mat B Θ hB ρ _ hn g hg
  | ρ, _, _, .id w, c, _, j, k, g, hk, _, _, _ => by cases j <;> simp [Expr.coordCoupon] at hk
  | ρ, _, _, .read a, c, _, j, k, g, hk, _, _, _ => by cases j <;> simp [Expr.coordCoupon] at hk
  | ρ, _, _, .comp f g', c, hin, j, k, g, hk, hn, hc, hg => by
      obtain ⟨h0, hf, hg'⟩ := hin
      rw [partTerm_comp code hr _ dim σ P mat _ Θ complete ρ f g' c h0]
      cases j with
      | zero => simp [Expr.coordCoupon] at hk
      | succ j =>
        by_cases hj : j < Expr.arity f
        · have hk' : Expr.coordCoupon f j = some k := by
            rw [Expr.coordCoupon, if_pos hj] at hk; exact hk
          have hn' : R.LiftNatural laws dim σ P mat B (coordLift σ ρ f j) k := by
            rw [coordLift, if_pos hj] at hn; exact hn
          rw [partTerm_natural_zero hB complete ρ f (cArmL f c) hf j k g hk' hn'
            (by unfold cArmL; rw [if_pos hj, Nat.add_comm]; exact hc) hg]
          exact partTerm_compNode_zero_right _ _
        · have hk' : Expr.coordCoupon g' (j - Expr.arity f) = some k := by
            rw [Expr.coordCoupon, if_neg hj] at hk; exact hk
          have hn' : R.LiftNatural laws dim σ P mat B (coordLift σ ρ g' (j - Expr.arity f)) k := by
            rw [coordLift, if_neg hj] at hn; exact hn
          rw [partTerm_natural_zero hB complete ρ g' (cArmR f c) hg' (j - Expr.arity f) k g hk' hn'
            (by unfold cArmR; rw [show 1 + Expr.arity f + (j - Expr.arity f) = j + 1 by omega]; exact hc) hg]
          exact partTerm_compNode_zero_left _ _
  | ρ, _, _, .tensor (v' := v') f g', c, hin, j, k, g, hk, hn, hc, hg => by
      obtain ⟨h0, hf, hg'⟩ := hin
      rw [partTerm_tensor code hr _ dim σ P mat _ Θ complete ρ f g' c h0]
      cases j with
      | zero => simp [Expr.coordCoupon] at hk
      | succ j =>
        by_cases hj : j < Expr.arity f
        · have hk' : Expr.coordCoupon f j = some k := by
            rw [Expr.coordCoupon, if_pos hj] at hk; exact hk
          have hn' : R.LiftNatural laws dim σ P mat B (coordLift σ (leftLift σ v' ρ) f j) k := by
            rw [coordLift, if_pos hj] at hn; exact hn
          rw [partTerm_natural_zero hB complete (leftLift σ v' ρ) f (cArmL f c) hf j k g hk' hn'
            (by unfold cArmL; rw [if_pos hj, Nat.add_comm]; exact hc) hg,
            partTerm_tensorNodeAt_zero_left, Matrix.submatrix_zero]
          rfl
        · have hk' : Expr.coordCoupon g' (j - Expr.arity f) = some k := by
            rw [Expr.coordCoupon, if_neg hj] at hk; exact hk
          have hn' : R.LiftNatural laws dim σ P mat B (coordLift σ ρ g' (j - Expr.arity f)) k := by
            rw [coordLift, if_neg hj] at hn; exact hn
          rw [partTerm_natural_zero hB complete ρ g' (cArmR f c) hg' (j - Expr.arity f) k g hk' hn'
            (by unfold cArmR; rw [show 1 + Expr.arity f + (j - Expr.arity f) = j + 1 by omega]; exact hc) hg,
            partTerm_tensorNodeAt_zero_right, Matrix.submatrix_zero]
          rfl

end SymPlGH.Paper.Section14Record
