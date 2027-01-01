module

public import SymPlGH.Paper.Section14Names
public import SymPlGH.Paper.Section14DiscRules

/-!
# The lists of the discs (Lemma 14.45, the preamble and (NR3))

The list of a node `u → v` of a term with lifts, at the right lift `ρ` and at its labels, is the stored list of its
label on the global slots at the twist of the node, `slotListAt τ σ ρ e μ = twSlotList τ (top e μ) (nodeTwist σ u v ρ)`;
by `twSlotList_nodeTwist` it is the renumbering of the edge in names, `(ς⁺)⁻¹ g ς⁻`.

* `exists_unique_slotList`: a map of the numbers is the list of a renumbering at a twist `t` if and only if it is a
  bijection whose values lie in the wires (the sorts) of the numbers moved by `τ t`, and then of exactly one.
* `slotListAt_comp`, `slotListAt_tensor`: where the labels are consistent, the list of a composite is the product of the
  lists of its two maps, that of the later map standing first, and the list of a juxtaposition is the product of the
  lists of its two maps, left before right.
* `slotListAt_eq_one_of_passes`: an expression of identities, readers and coupons that commute with the passages and
  keep the shift (`PassesLists`) has the list `1` at consistent labels.
* `c1Lists`: the lists of the discs of an arrangement of a construction (C1), in their order;
  `slotListAt_c1Front`: the list of the arrangement is their product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Names

open SymPlGH.Evaluation.Odd.Record Matrix SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]

/-! ## A renumbering is determined by its list -/

theorem permApplyInv {α : Type} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x := Equiv.apply_symm_apply f x

theorem permInvApply {α : Type} (f : Equiv.Perm α) (x : α) : f⁻¹ (f x) = x := Equiv.symm_apply_apply f x

section Renumbering

variable (R)

/-- The component of a global slot in its sort, transported to a sort equal to its own. -/
def fibreSlot {s : R.sorts} (y : Σ s, Fin (R.slots s)) (h : y.1 = s) : Fin (R.slots s) := h ▸ y.2

theorem sigma_fibreSlot {s : R.sorts} (y : Σ s, Fin (R.slots s)) (h : y.1 = s) :
    (⟨s, fibreSlot R y h⟩ : Σ s, Fin (R.slots s)) = y := by
  obtain ⟨s', j⟩ := y
  cases h
  rfl

theorem fibreSlot_eq_of_eq {s : R.sorts} {y : Σ s, Fin (R.slots s)} (h : y.1 = s) {j : Fin (R.slots s)}
    (hy : y = ⟨s, j⟩) : fibreSlot R y h = j := by
  subst hy
  rfl

variable {R}

/-- **A bijection of the global slots that keeps every sort is a slot permutation.** -/
theorem exists_slotSigma_eq (f : Equiv.Perm (Σ s, Fin (R.slots s))) (hf : ∀ y, (f y).1 = y.1) :
    ∃ g : R.Perms, R.slotSigma g = f := by
  have hfi : ∀ y, (f⁻¹ y).1 = y.1 := fun y => by
    have := hf (f⁻¹ y)
    rw [permApplyInv] at this
    exact this.symm
  refine ⟨fun s => {
      toFun := fun i => fibreSlot R (f ⟨s, i⟩) (hf ⟨s, i⟩)
      invFun := fun i => fibreSlot R (f⁻¹ ⟨s, i⟩) (hfi ⟨s, i⟩)
      left_inv := fun i => ?_
      right_inv := fun i => ?_ }, ?_⟩
  · apply fibreSlot_eq_of_eq
    rw [sigma_fibreSlot R (f ⟨s, i⟩) (hf ⟨s, i⟩)]
    exact permInvApply f _
  · apply fibreSlot_eq_of_eq
    rw [sigma_fibreSlot R (f⁻¹ ⟨s, i⟩) (hfi ⟨s, i⟩)]
    exact permApplyInv f _
  · refine Equiv.ext fun y => ?_
    obtain ⟨s, i⟩ := y
    exact sigma_fibreSlot R (f ⟨s, i⟩) (hf ⟨s, i⟩)

/-- A slot permutation is determined by the bijection of the global slots that it induces. -/
theorem slotSigma_injective : Function.Injective (fun g : R.Perms => R.slotSigma g) := by
  intro g g' h
  funext s
  refine Equiv.ext fun i => ?_
  have := congrArg (fun f : Equiv.Perm (Σ s, Fin (R.slots s)) => f ⟨s, i⟩) h
  simp only [RecordDatum.slotSigma, Equiv.sigmaCongrRight_apply] at this
  exact eq_of_heq (Sigma.mk.inj this).2

omit [Group H] in
/-- The stored list of a twisted node is the slot permutation after the twist of the copies. -/
theorem twSlotList_eq_mul (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (g : R.Perms) (t : H) :
    twSlotList τ g t = R.slotSigma g * τ t := by
  ext x <;> rfl

/-- **The labels at a leaf form the list of exactly one renumbering** (Lemma 14.45, preamble): at the twist `t` of the
leaf (the quotient of the offsets of its two gaps, moving the numbers by `τ t`), a map `z` of the numbers is the list
of a renumbering if and only if it is a bijection whose values lie in the wires of their positions, the wire of the
number `τ t x` at the position `x`; and then of exactly one renumbering. -/
theorem exists_unique_slotList (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (t : H)
    (z : (Σ s, Fin (R.slots s)) → Σ s, Fin (R.slots s)) :
    (Function.Bijective z ∧ ∀ x, (z x).1 = (τ t x).1) ↔ ∃! g : R.Perms, ⇑(twSlotList τ g t) = z := by
  constructor
  · rintro ⟨hb, hw⟩
    let f : Equiv.Perm (Σ s, Fin (R.slots s)) := Equiv.ofBijective z hb * (τ t)⁻¹
    have hf : ∀ y, (f y).1 = y.1 := fun y => by
      change (z ((τ t)⁻¹ y)).1 = y.1
      rw [hw, permApplyInv]
    obtain ⟨g, hg⟩ := exists_slotSigma_eq f hf
    refine ⟨g, ?_, fun g' hg' => ?_⟩
    · show ⇑(twSlotList τ g t) = z
      rw [twSlotList_eq_mul, hg]
      funext x
      change z ((τ t)⁻¹ (τ t x)) = z x
      rw [permInvApply]
    · apply slotSigma_injective
      change R.slotSigma g' = R.slotSigma g
      rw [hg]
      refine Equiv.ext fun y => ?_
      have h1 := congrFun hg' ((τ t)⁻¹ y)
      rw [twSlotList_eq_mul, Equiv.Perm.mul_apply, permApplyInv] at h1
      exact h1
  · rintro ⟨g, hg, -⟩
    rw [← hg]
    exact ⟨(twSlotList τ g t).bijective, fun x => rfl⟩

end Renumbering

/-! ## The lists of composites and juxtapositions -/

section Lists

variable {T : LiftedLetters R n H} {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))} {S : CouponSignature n}

variable (τ) in
/-- **The list of a node** `u → v` at the right lift `ρ` and its labels: the stored list of its label on the global
slots at the twist of the node, the renumbering of its edge in names (`twSlotList_nodeTwist`). -/
def slotListAt (σ : Fin n → H) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (μ : Expr.Labels R.Perms readers e) : Equiv.Perm (Σ s, Fin (R.slots s)) :=
  twSlotList τ (Expr.top e μ) (nodeTwist σ u v ρ)

theorem slotSigma_act (hτ : SlotTwist T A act readers hreaders τ) (t : H) (g : R.Perms) :
    R.slotSigma (act t g) = τ t * R.slotSigma g * (τ t)⁻¹ := by
  rw [hτ.act t g]
  group

theorem slotSigma_one : R.slotSigma (1 : R.Perms) = 1 := by
  ext x <;> rfl

/-- **The list of a composite** at consistent labels: `𝐠_(f ; g) = 𝐠_g 𝐠_f`. -/
theorem slotListAt_comp (hτ : SlotTwist T A act readers hreaders τ) (ρ : H) {u v w : List (Fin n)}
    (f : Expr S u v) (g : Expr S v w) (ℓ : Expr.Labels R.Perms readers (Expr.comp f g))
    (hc : ℓ.1 = Expr.top g ℓ.2.2 * act (nodeTwist T.σ v w ρ) (Expr.top f ℓ.2.1)) :
    slotListAt τ T.σ ρ (Expr.comp f g) ℓ = slotListAt τ T.σ ρ g ℓ.2.2 * slotListAt τ T.σ ρ f ℓ.2.1 := by
  simp only [slotListAt, twSlotList_eq_mul]
  change R.slotSigma ℓ.1 * τ (nodeTwist T.σ u w ρ) = _
  rw [hc, R.slotSigma_mul, slotSigma_act hτ, nodeTwist_comp T.σ u v w ρ, hτ.mul]
  group

/-- **The list of a juxtaposition** at consistent labels: `𝐠_(f ⊗ g) = 𝐠_f 𝐠_g`, the left map read at the lift to the
left of the target of the right one. -/
theorem slotListAt_tensor (hτ : SlotTwist T A act readers hreaders τ) (ρ : H) {u v u' v' : List (Fin n)}
    (f : Expr S u v) (g : Expr S u' v') (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g))
    (hc : ℓ.1 = Expr.top f ℓ.2.1 * act (nodeTwist T.σ u v (leftLift T.σ v' ρ)) (Expr.top g ℓ.2.2)) :
    slotListAt τ T.σ ρ (Expr.tensor f g) ℓ =
      slotListAt τ T.σ (leftLift T.σ v' ρ) f ℓ.2.1 * slotListAt τ T.σ ρ g ℓ.2.2 := by
  simp only [slotListAt, twSlotList_eq_mul]
  change R.slotSigma ℓ.1 * τ (nodeTwist T.σ (u ++ u') (v ++ v') ρ) = _
  rw [hc, R.slotSigma_mul, slotSigma_act hτ, nodeTwist_tensor T.σ u v u' v' ρ, hτ.mul]
  group

/-- **The list of an identity** at consistent labels is `1`. -/
theorem slotListAt_id (hτ : SlotTwist T A act readers hreaders τ) (ρ : H) (w : List (Fin n)) (g : R.Perms)
    (hg : g = 1) : slotListAt τ T.σ ρ (Expr.id (S := S) w) (readers := readers) g = 1 := by
  simp only [slotListAt, twSlotList_eq_mul]
  change R.slotSigma g * τ (nodeTwist T.σ w w ρ) = 1
  rw [hg, nodeTwist_self, hτ.one, slotSigma_one, mul_one]

variable (T) in
/-- **An expression that passes the lists**: identities, readers, and coupons that keep the shift (the two words have
one permutation) and commute with the passages at every lift (`LiftNatural`): the bends, crossings and pairings of
the constructions (C2) and (C3), and the legs of a local tensor in the front in (C1). -/
def PassesLists (laws : R.Laws) (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (A : H → Matrix R.Reg R.Reg L.K) : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon k => wordPerm T.σ (S.input k) = wordPerm T.σ (S.output k) ∧
      ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k
  | _, _, .id _ => True
  | _, _, .read _ => True
  | _, _, .comp f g => PassesLists laws mat A f ∧ PassesLists laws mat A g
  | _, _, .tensor f g => PassesLists laws mat A f ∧ PassesLists laws mat A g

/-- **An expression that passes the lists has the list `1`** at consistent labels. -/
theorem slotListAt_eq_one_of_passes (laws : R.Laws)
    {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
    (hτ : SlotTwist T A act readers hreaders τ) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (μ : Expr.Labels R.Perms readers e),
      PassesLists T laws mat A e → R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e μ →
      slotListAt τ T.σ ρ e μ = 1
  | ρ, _, _, .coupon k, g, hp, hc => by
      have hg : g = 1 := hc (hp.2 ρ)
      have ht : nodeTwist T.σ (S.input k) (S.output k) ρ = 1 := by
        simp only [nodeTwist, leftLift, hp.1]
        group
      simp only [slotListAt, twSlotList_eq_mul]
      change R.slotSigma g * τ (nodeTwist T.σ (S.input k) (S.output k) ρ) = 1
      rw [hg, ht, hτ.one, slotSigma_one, mul_one]
  | ρ, _, _, .id w, g, _, hc => slotListAt_id hτ ρ w g hc
  | ρ, _, _, .read a, ℓ, _, hc => by
      simp only [slotListAt, twSlotList_eq_mul]
      change R.slotSigma ℓ.1 * τ (nodeTwist T.σ [a] [a] ρ) = 1
      rw [show ℓ.1 = 1 from hc, nodeTwist_self, hτ.one, slotSigma_one, mul_one]
  | ρ, _, _, .comp f g, ℓ, hp, hc => by
      rw [slotListAt_comp hτ ρ f g ℓ hc.2.2, slotListAt_eq_one_of_passes laws hτ ρ f ℓ.2.1 hp.1 hc.1,
        slotListAt_eq_one_of_passes laws hτ ρ g ℓ.2.2 hp.2 hc.2.1, mul_one]
  | ρ, _, _, .tensor (v' := v') f g, ℓ, hp, hc => by
      rw [slotListAt_tensor hτ ρ f g ℓ hc.2.2,
        slotListAt_eq_one_of_passes laws hτ (leftLift T.σ v' ρ) f ℓ.2.1 hp.1 hc.1,
        slotListAt_eq_one_of_passes laws hτ ρ g ℓ.2.2 hp.2 hc.2.1, mul_one]

/-! ## The lists of the discs of a construction (C1) -/

variable (τ T) in
/-- **The lists of the discs of an arrangement** of a construction (C1), in their order from left to right, each disc
at its right lift. -/
def c1Lists : (ρ : H) → {u v : List (Fin n)} → (F : C1Front S u v) → F.Local readers R.Perms →
    F.Filling readers R.Perms → List (Equiv.Perm (Σ s, Fin (R.slots s)))
  | ρ, _, _, .disc _ _, _, x => [slotListAt τ T.σ ρ x.1 x.2]
  | _, _, _, .leg _, _, _ => []
  | ρ, _, _, .tensor (v' := v') F₁ F₂, lab, x =>
      c1Lists (leftLift T.σ v' ρ) F₁ lab.2.1 x.1 ++ c1Lists ρ F₂ lab.2.2 x.2

/-- One list for each disc of the arrangement. -/
theorem length_c1Lists : ∀ (ρ : H) {u v : List (Fin n)} (F : C1Front S u v) (lab : F.Local readers R.Perms)
    (x : F.Filling readers R.Perms), (c1Lists T τ ρ F lab x).length = F.holes
  | _, _, _, .disc _ _, _, _ => rfl
  | _, _, _, .leg _, _, _ => rfl
  | ρ, _, _, .tensor (v' := v') F₁ F₂, lab, x => by
      simp only [c1Lists, List.length_append, C1Front.holes, length_c1Lists (leftLift T.σ v' ρ) F₁ lab.2.1 x.1,
        length_c1Lists ρ F₂ lab.2.2 x.2]

variable (T) in
/-- **The legs of the local tensor in the front pass the lists** (they are identities in the construction (C1)). -/
def C1LegsPass (laws : R.Laws) (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (A : H → Matrix R.Reg R.Reg L.K) : ∀ {u v : List (Fin n)}, C1Front S u v → Prop
  | _, _, .disc _ _ => True
  | _, _, .leg E => PassesLists T laws mat A E
  | _, _, .tensor F₁ F₂ => C1LegsPass laws mat A F₁ ∧ C1LegsPass laws mat A F₂

/-- **The list of an arrangement is the product of the lists of its discs**, in their order, at consistent labels. -/
theorem slotListAt_c1Front (laws : R.Laws)
    {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
    (hτ : SlotTwist T A act readers hreaders τ) :
    ∀ (ρ : H) {u v : List (Fin n)} (F : C1Front S u v) (lab : F.Local readers R.Perms)
      (x : F.Filling readers R.Perms), C1LegsPass T laws mat A F →
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (F.expr x) (F.labels lab x) →
      slotListAt τ T.σ ρ (F.expr x) (F.labels lab x) = (c1Lists T τ ρ F lab x).prod
  | ρ, _, _, .disc _ _, _, x, _, _ => by
      simp only [c1Lists, List.prod_singleton]
      rfl
  | ρ, _, _, .leg E, lab, _, hp, hc => by
      simp only [c1Lists, List.prod_nil]
      exact slotListAt_eq_one_of_passes laws hτ ρ E lab.1 hp hc
  | ρ, _, _, .tensor (v' := v') F₁ F₂, lab, x, hp, hc => by
      rcases x with ⟨x₁, x₂⟩
      rcases lab with ⟨g, l₁, l₂⟩
      change slotListAt τ T.σ ρ (Expr.tensor (F₁.expr x₁) (F₂.expr x₂)) (g, F₁.labels l₁ x₁, F₂.labels l₂ x₂) =
        (c1Lists T τ (leftLift T.σ v' ρ) F₁ l₁ x₁ ++ c1Lists T τ ρ F₂ l₂ x₂).prod
      have hc' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
          (Expr.tensor (F₁.expr x₁) (F₂.expr x₂)) (g, F₁.labels l₁ x₁, F₂.labels l₂ x₂) := hc
      rw [slotListAt_tensor hτ ρ (F₁.expr x₁) (F₂.expr x₂) (g, F₁.labels l₁ x₁, F₂.labels l₂ x₂) hc'.2.2,
        slotListAt_c1Front laws hτ (leftLift T.σ v' ρ) F₁ l₁ x₁ hp.1 hc'.1,
        slotListAt_c1Front laws hτ ρ F₂ l₂ x₂ hp.2 hc'.2.1, List.prod_append]


/-! ## The lists of the discs of the constructions (C1), (C2), (C3) -/

section Constructions

variable (laws : R.Laws) {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (hτ : SlotTwist T A act readers hreaders τ)
include hτ

/-- The list of a node `w → w` whose label is `1` is `1`. -/
theorem slotListAt_eq_one_of_top (ρ : H) {w : List (Fin n)} (e : Expr S w w) (μ : Expr.Labels R.Perms readers e)
    (h : Expr.top e μ = 1) : slotListAt τ T.σ ρ e μ = 1 := by
  simp only [slotListAt, twSlotList_eq_mul]
  rw [h, nodeTwist_self, hτ.one, slotSigma_one, mul_one]

/-- **(NR3) in (C1)**: `T_Δ = (T_{Δ₁} ⊗ ⋯ ⊗ T_{Δₘ}) ∘ Λ'` has the list `𝐠_{Δ₁} ⋯ 𝐠_{Δₘ} 𝐠_Λ` at consistent labels. -/
theorem slotListAt_c1 (ρ : H) {u w v : List (Fin n)} (Λ' : Expr S u w) (μΛ : Expr.Labels R.Perms readers Λ')
    (F : C1Front S w v) (lab : F.Local readers R.Perms) (x : F.Filling readers R.Perms) (g : R.Perms)
    (hF : C1LegsPass T laws mat A F)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp Λ' (F.expr x))
      (g, μΛ, F.labels lab x)) :
    slotListAt τ T.σ ρ (Expr.comp Λ' (F.expr x)) (g, μΛ, F.labels lab x) =
      (c1Lists T τ ρ F lab x).prod * slotListAt τ T.σ ρ Λ' μΛ := by
  rw [slotListAt_comp hτ ρ Λ' (F.expr x) (g, μΛ, F.labels lab x) hc.2.2]
  exact congrArg (· * slotListAt τ T.σ ρ Λ' μΛ) (slotListAt_c1Front laws hτ ρ F lab x hF hc.2.1)

/-- **(NR3) in (C2)**: `T_Δ = (1_X ⊗ T_{Δ'} ⊗ 1_{X^∨}) ∘ (χ ⊗ 1_{X^∨}) ∘ (1 ⊗ cup of X)`, with the crossings and the cup
passing the lists, has the list `𝐠_{Δ'}` at consistent labels, `Δ'` read at its right lift. -/
theorem slotListAt_c2 (ρ : H) {P Q Xw P' F' Xd : List (Fin n)} (c : Expr S P Q) (χ : Expr S Q (Xw ++ (P' ++ Xd)))
    (Δ' : Expr S P' F') (μc : Expr.Labels R.Perms readers c) (μχ : Expr.Labels R.Perms readers χ)
    (μ' : Expr.Labels R.Perms readers Δ') (g₀ g₁ g₂ gX g₃ gXd : R.Perms)
    (hpc : PassesLists T laws mat A c) (hpχ : PassesLists T laws mat A χ)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp (Expr.comp c χ) (Expr.tensor (Expr.id Xw) (Expr.tensor Δ' (Expr.id Xd))))
      (g₀, (g₁, μc, μχ), (g₂, gX, (g₃, μ', gXd)))) :
    slotListAt τ T.σ ρ (Expr.comp (Expr.comp c χ) (Expr.tensor (Expr.id Xw) (Expr.tensor Δ' (Expr.id Xd))))
        (g₀, (g₁, μc, μχ), (g₂, gX, (g₃, μ', gXd))) = slotListAt τ T.σ (leftLift T.σ Xd ρ) Δ' μ' := by
  obtain ⟨hcc, ⟨hX, ⟨hΔ, hXd, e₃⟩, e₂⟩, e₀⟩ := hc
  rw [slotListAt_comp hτ ρ (Expr.comp c χ) (Expr.tensor (Expr.id Xw) (Expr.tensor Δ' (Expr.id Xd)))
    (g₀, (g₁, μc, μχ), (g₂, gX, (g₃, μ', gXd))) e₀]
  rw [slotListAt_eq_one_of_passes laws hτ ρ (Expr.comp c χ) (g₁, μc, μχ) ⟨hpc, hpχ⟩ hcc, mul_one]
  rw [slotListAt_tensor hτ ρ (Expr.id Xw) (Expr.tensor Δ' (Expr.id Xd)) (g₂, gX, (g₃, μ', gXd)) e₂]
  rw [slotListAt_id hτ _ Xw gX hX, one_mul]
  rw [slotListAt_tensor hτ ρ Δ' (Expr.id Xd) (g₃, μ', gXd) e₃]
  rw [slotListAt_id hτ ρ Xd gXd hXd, mul_one]

/-- **(NR3) in (C3), the pairing**: `T_{Δ'}` followed by a pairing of its front that passes the lists has the list
`𝐠_{Δ'}` at consistent labels. -/
theorem slotListAt_c3_pairing (ρ : H) {P F' F : List (Fin n)} (Δ' : Expr S P F') (p : Expr S F' F)
    (μ' : Expr.Labels R.Perms readers Δ') (μp : Expr.Labels R.Perms readers p) (g : R.Perms)
    (hp : PassesLists T laws mat A p)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp Δ' p) (g, μ', μp)) :
    slotListAt τ T.σ ρ (Expr.comp Δ' p) (g, μ', μp) = slotListAt τ T.σ ρ Δ' μ' := by
  obtain ⟨-, hcp, e⟩ := hc
  rw [slotListAt_comp hτ ρ Δ' p (g, μ', μp) e]
  rw [slotListAt_eq_one_of_passes laws hτ ρ p μp hp hcp, one_mul]

/-- **(NR3) in (C3), a wire of the port bent into the front**: `(T_{Δ'} ⊗ 1) ∘ (1 ⊗ cup)` has the list `𝐠_{Δ'}` at
consistent labels, `Δ'` read at its right lift. -/
theorem slotListAt_c3_front (ρ : H) {P P' F' Z : List (Fin n)} (c : Expr S P (P' ++ Z)) (Δ' : Expr S P' F')
    (μc : Expr.Labels R.Perms readers c) (μ' : Expr.Labels R.Perms readers Δ') (g g₁ gZ : R.Perms)
    (hp : PassesLists T laws mat A c)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp c (Expr.tensor Δ' (Expr.id Z))) (g, μc, (g₁, μ', gZ))) :
    slotListAt τ T.σ ρ (Expr.comp c (Expr.tensor Δ' (Expr.id Z))) (g, μc, (g₁, μ', gZ)) =
      slotListAt τ T.σ (leftLift T.σ Z ρ) Δ' μ' := by
  obtain ⟨hcc, ⟨-, hZ, e₁⟩, e⟩ := hc
  rw [slotListAt_comp hτ ρ c (Expr.tensor Δ' (Expr.id Z)) (g, μc, (g₁, μ', gZ)) e]
  rw [slotListAt_eq_one_of_passes laws hτ ρ c μc hp hcc, mul_one]
  rw [slotListAt_tensor hτ ρ Δ' (Expr.id Z) (g₁, μ', gZ) e₁]
  rw [slotListAt_id hτ ρ Z gZ hZ, mul_one]

/-- **(NR3) in (C3), the mirror image**: `(1 ⊗ T_{Δ'}) ∘ (cup ⊗ 1)` has the list `𝐠_{Δ'}` at consistent labels. -/
theorem slotListAt_c3_mirror (ρ : H) {P P' F' Z : List (Fin n)} (c : Expr S P (Z ++ P')) (Δ' : Expr S P' F')
    (μc : Expr.Labels R.Perms readers c) (μ' : Expr.Labels R.Perms readers Δ') (g g₁ gZ : R.Perms)
    (hp : PassesLists T laws mat A c)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp c (Expr.tensor (Expr.id Z) Δ')) (g, μc, (g₁, gZ, μ'))) :
    slotListAt τ T.σ ρ (Expr.comp c (Expr.tensor (Expr.id Z) Δ')) (g, μc, (g₁, gZ, μ')) =
      slotListAt τ T.σ ρ Δ' μ' := by
  obtain ⟨hcc, ⟨hZ, -, e₁⟩, e⟩ := hc
  rw [slotListAt_comp hτ ρ c (Expr.tensor (Expr.id Z) Δ') (g, μc, (g₁, gZ, μ')) e]
  rw [slotListAt_eq_one_of_passes laws hτ ρ c μc hp hcc, mul_one]
  rw [slotListAt_tensor hτ ρ (Expr.id Z) Δ' (g₁, gZ, μ') e₁]
  rw [slotListAt_id hτ _ Z gZ hZ, one_mul]

end Constructions

/-! ## Terms vanish off the consistent labels -/

variable (T) in
/-- **A term with lifts vanishes where its lists do not compose** (Lemma 13.27 at every node, in the labelled frame of
Section 14). -/
theorem twTerm_eq_zero_of_not_consistent (laws : R.Laws)
    {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
    (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (μ : Expr.Labels R.Perms readers e)
    (h : ¬ R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e μ) :
    twTerm R laws T mat A readers (T.liftedReader readers hreaders) ρ e μ = 0 := by
  change Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
    (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) ρ e μ = 0
  exact R.liftTerm_eq_zero_of_not_consistentNode laws T.dim T.σ (T.passage laws) mat A act readers
    (T.liftedReader readers hreaders) hA.one hA.mul hA.mul_adj hA.mul_hom hA.slotAction (T.passLeft_passage laws)
    (fun w b d g => wordPassageAt_twist hT hA w b d g)
    (fun l a i => T.twistedBy_liftedReader laws readers hreaders l a i) ρ e μ h

end Lists

end SymPlGH.Paper.Names
