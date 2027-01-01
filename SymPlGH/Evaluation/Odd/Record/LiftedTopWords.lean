module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLifted
public import SymPlGH.Evaluation.Odd.Record.GlobalSlotTwist
public import SymPlGH.Evaluation.Odd.Record.TwistSupportData
public import SymPlGH.Even.Direct.RecordTextDomain
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomain

/-!
# The top labels of the evaluator at the lifts as group words in the stored lists

Section 12 (a position computed from a start by successive lists or inverse lists is a homomorphism on `Z`), read in
the labelled frame of Section 14 (the stored lists compose in the semidirect product).

The top label `topCL` of a node at a right lift, with the twist of the node, acts on the global slots as the stored list
`α_g A_t`. It is the product of the stored lists of the occurrences of the node in the order of the root word
(`CExpr.rootListAt`): a composite `f ; g` reads `g` then `f`, a tensor product `f ⊗ g` reads `f`, at the left lift of
the output of `g`, then `g`; every occurrence acts by its list at the twist of its coupon at its right lift, the other
leaves being untwisted (`twSlotList_topCL_eq_rootListAt`). So it is the value of the straight-line program of the root
word (`CExpr.rootProgram`) at the stored lists of the occurrences (`twSlotList_topCL_eq_rootProgram`).

* `permTwist_comp`, `permTwist_tensor`, `permTwist_self`: the twists of a composite and of a tensor product, and of a
  node with equal input and output permutations.
* `twSlotList_eq`, `twSlotList_one`, `twSlotList_mul`: the stored list of a label and a twist is `α_g A_t`, the stored
  list of `1` is the twist, and the stored lists compose in the semidirect product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram GroupWordNode groupWordValue)

/-! ## The twists of the nodes -/

section Twists

variable {H : Type} [Group H]

/-- **The twist of a composite** is the twist of its second arm after the twist of its first. -/
theorem permTwist_comp (p q r ρ : H) : permTwist p r ρ = permTwist q r ρ * permTwist p q ρ := by
  unfold permTwist permLift
  group

/-- **The twist of a tensor product** is the twist of its first arm, at the left lift of the output of the second,
before the twist of its second arm. -/
theorem permTwist_tensor (p q p' q' ρ : H) :
    permTwist (p' * p) (q' * q) ρ = permTwist p q (permLift q' ρ) * permTwist p' q' ρ := by
  unfold permTwist permLift
  group

/-- The twist between a lift and itself is the identity. -/
theorem permTwist_self (p ρ : H) : permTwist p p ρ = 1 := by
  unfold permTwist
  group

end Twists

/-! ## The stored lists -/

section Lists

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H]
  (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (act : H → R.Perms → R.Perms)

omit [Group H] in
/-- **The stored list of a label and a twist is `α_g A_t`.** -/
theorem twSlotList_eq (g : R.Perms) (t : H) : twSlotList τ g t = R.slotSigma g * τ t := rfl

omit [Group H] in
/-- **The stored list of `1` is the twist.** -/
theorem twSlotList_one (t : H) : twSlotList τ 1 t = τ t := by
  ext x
  · rfl
  · rfl

/-- **The stored lists compose in the semidirect product** (for Theorem 11.1), when the twists conjugate the slot
permutations by `act` and act as a group. -/
theorem twSlotList_mul (hact : ∀ t g, τ t * R.slotSigma g = R.slotSigma (act t g) * τ t)
    (hmul : ∀ t u, τ (t * u) = τ t * τ u) (g g' : R.Perms) (t t' : H) :
    twSlotList τ (g * act t g') (t * t') = twSlotList τ g t * twSlotList τ g' t' := by
  rw [twSlotList_eq, twSlotList_eq, twSlotList_eq, R.slotSigma_mul, hmul]
  rw [mul_assoc (R.slotSigma g) (τ t), ← mul_assoc (τ t), hact t g']
  simp only [mul_assoc]

/-- A multiplicative map of groups sends the identity to the identity. -/
theorem twist_one_of_mul (hmul : ∀ t u, τ (t * u) = τ t * τ u) : τ 1 = 1 := by
  have h := hmul 1 1
  rw [mul_one] at h
  exact (mul_eq_left.mp h.symm)

end Lists

/-! ## The top labels as root words -/

section Top

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) {X : CompressedExpansion S} {ws : WordProgram} {lift : Fin n → H}

/-- **The top label of a node with its twist is the root word of the stored lists of its occurrences** (Sections 12
and 14): at a right lift `ρ`, when every occurrence variable `vb + i` carries the list read at its variable and the
twist of its coupon at its right lift (`CExpr.occLifts`), and the leaves other than the occurrences have equal input
and
output permutations. -/
theorem twSlotList_topCL_eq_rootListAt (hact : ∀ t g, τ t * R.slotSigma g = R.slotSigma (act t g) * τ t)
    (hmul : ∀ t u, τ (t * u) = τ t * τ u)
    (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      inProgram c = wordPerm lift E.1)
    (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      outP c = wordPerm lift E.2.1)
    (hleafU : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → wordPerm lift E.1 = wordPerm lift E.2.1)
    (leafV : ℕ → R.Perms × H) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (y : List (Fin d)) (vb : ℕ),
        (∀ i k ρ', (CExpr.occLifts outP ρ c)[i]? = some (some (k, ρ')) →
          leafV (vb + i) = (((y[i]?).bind (Expr.decodePerm code)).getD 1, nodeTwist lift (S.input k) (S.output k) ρ')) →
        twSlotList τ (topCL code act inProgram outP c y ρ) (permTwist (inProgram c) (outP c) ρ) =
          CExpr.rootListAt c (fun j => twSlotList τ (leafV j).1 (leafV j).2) vb
  | .occ k, E, ps, hE, ρ, y, vb, hleaf => by
      have hin := hinP (.occ k) hE
      have hout := houtP (.occ k) hE
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      have h0 := hleaf 0 k ρ rfl
      rw [Nat.add_zero] at h0
      change twSlotList τ (((y.head?).bind (Expr.decodePerm code)).getD 1)
          (permTwist (inProgram (.occ k)) (outP (.occ k)) ρ) = twSlotList τ (leafV vb).1 (leafV vb).2
      rw [h0, hin, hout, permTwist_wordPerm, List.head?_eq_getElem?]
  | .read a, E, ps, hE, ρ, _, _, _ => by
      have hu := hleafU (.read a) trivial (fun _ h => by cases h) hE
      rw [hinP (.read a) hE, houtP (.read a) hE, hu, permTwist_self]
      change twSlotList τ 1 1 = 1
      rw [twSlotList_one, twist_one_of_mul τ hmul]
  | .select ls, E, ps, hE, ρ, _, _, _ => by
      have hu := hleafU (.select ls) trivial (fun _ h => by cases h) hE
      rw [hinP (.select ls) hE, houtP (.select ls) hE, hu, permTwist_self]
      change twSlotList τ 1 1 = 1
      rw [twSlotList_one, twist_one_of_mul τ hmul]
  | .table l s t, E, ps, hE, ρ, _, _, _ => by
      have hu := hleafU (.table l s t) trivial (fun _ h => by cases h) hE
      rw [hinP (.table l s t) hE, houtP (.table l s t) hE, hu, permTwist_self]
      change twSlotList τ 1 1 = 1
      rw [twSlotList_one, twist_one_of_mul τ hmul]
  | .identity w, E, ps, hE, ρ, _, _, _ => by
      have hu := hleafU (.identity w) trivial (fun _ h => by cases h) hE
      rw [hinP (.identity w) hE, houtP (.identity w) hE, hu, permTwist_self]
      change twSlotList τ 1 1 = 1
      rw [twSlotList_one, twist_one_of_mul τ hmul]
  | .cup w, E, ps, hE, ρ, _, _, _ => by
      have hu := hleafU (.cup w) trivial (fun _ h => by cases h) hE
      rw [hinP (.cup w) hE, houtP (.cup w) hE, hu, permTwist_self]
      change twSlotList τ 1 1 = 1
      rw [twSlotList_one, twist_one_of_mul τ hmul]
  | .cap w, E, ps, hE, ρ, _, _, _ => by
      have hu := hleafU (.cap w) trivial (fun _ h => by cases h) hE
      rw [hinP (.cap w) hE, houtP (.cap w) hE, hu, permTwist_self]
      change twSlotList τ 1 1 = 1
      rw [twSlotList_one, twist_one_of_mul τ hmul]
  | .comp f g, E, ps, hE, ρ, y, vb, hleaf => by
      have hin := hinP (.comp f g) hE
      have hout := houtP (.comp f g) hE
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE with hv
        subst hv
        have hcs : SymPlGH.Record.Direct.castSource (rfl : v = v) e' = e' := rfl
        simp only [hcs, Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have hinf := hinP f hf
        have houtf := houtP f hf
        have hing := hinP g hg
        have houtg := houtP g hg
        have hlen : (CExpr.occLifts outP ρ f).length = nVars f := CExpr.length_occLifts outP ρ f
        have ihf := twSlotList_topCL_eq_rootListAt hact hmul hinP houtP hleafU leafV f hf ρ (y.take (nVars f)) vb
          (fun i k ρ' h => by
            have hi : i < nVars f := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp h).1
            have h' : (CExpr.occLifts outP ρ (.comp f g))[i]? = some (some (k, ρ')) := by
              change (CExpr.occLifts outP ρ f ++ CExpr.occLifts outP ρ g)[i]? = _
              rw [List.getElem?_append_left (by rw [hlen]; exact hi)]
              exact h
            rw [hleaf i k ρ' h', List.getElem?_take_of_lt hi])
        have ihg := twSlotList_topCL_eq_rootListAt hact hmul hinP houtP hleafU leafV g hg ρ (y.drop (nVars f))
          (vb + nVars f) (fun i k ρ' h => by
            have h' : (CExpr.occLifts outP ρ (.comp f g))[nVars f + i]? = some (some (k, ρ')) := by
              change (CExpr.occLifts outP ρ f ++ CExpr.occLifts outP ρ g)[nVars f + i]? = _
              rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]
              exact h
            rw [Nat.add_assoc, hleaf _ k ρ' h', List.getElem?_drop])
        change twSlotList τ (topCL code act inProgram outP g (y.drop (nVars f)) ρ *
            act (permTwist (outP f) (outP g) ρ) (topCL code act inProgram outP f (y.take (nVars f)) ρ))
            (permTwist (inProgram (.comp f g)) (outP (.comp f g)) ρ) =
          CExpr.rootListAt g (fun j => twSlotList τ (leafV j).1 (leafV j).2) (vb + (CExpr.varKinds f).length) *
            CExpr.rootListAt f (fun j => twSlotList τ (leafV j).1 (leafV j).2) vb
        rw [hin, hout, ← hinf, ← houtg, permTwist_comp (inProgram f) (outP f) (outP g) ρ, twSlotList_mul τ act hact hmul,
          ← ihf, ← ihg]
        have e1 : outP f = inProgram g := by rw [houtf, hing]
        rw [e1]
      · exact absurd hE (by simp)
  | .tensor f g, E, ps, hE, ρ, y, vb, hleaf => by
      have hin := hinP (.tensor f g) hE
      have hout := houtP (.tensor f g) hE
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have hinf := hinP f hf
        have houtf := houtP f hf
        have hing := hinP g hg
        have houtg := houtP g hg
        have hlen : (CExpr.occLifts outP ((outP g)⁻¹ * ρ) f).length = nVars f :=
          CExpr.length_occLifts outP _ f
        have ihf := twSlotList_topCL_eq_rootListAt hact hmul hinP houtP hleafU leafV f hf (permLift (outP g) ρ)
          (y.take (nVars f)) vb (fun i k ρ' h => by
            have hi : i < nVars f := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp h).1
            have h' : (CExpr.occLifts outP ρ (.tensor f g))[i]? = some (some (k, ρ')) := by
              change (CExpr.occLifts outP ((outP g)⁻¹ * ρ) f ++ CExpr.occLifts outP ρ g)[i]? = _
              rw [List.getElem?_append_left (by rw [hlen]; exact hi)]
              exact h
            rw [hleaf i k ρ' h', List.getElem?_take_of_lt hi])
        have ihg := twSlotList_topCL_eq_rootListAt hact hmul hinP houtP hleafU leafV g hg ρ (y.drop (nVars f))
          (vb + nVars f) (fun i k ρ' h => by
            have h' : (CExpr.occLifts outP ρ (.tensor f g))[nVars f + i]? = some (some (k, ρ')) := by
              change (CExpr.occLifts outP ((outP g)⁻¹ * ρ) f ++ CExpr.occLifts outP ρ g)[nVars f + i]? = _
              rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]
              exact h
            rw [Nat.add_assoc, hleaf _ k ρ' h', List.getElem?_drop])
        change twSlotList τ (topCL code act inProgram outP f (y.take (nVars f)) (permLift (outP g) ρ) *
            act (permTwist (inProgram f) (outP f) (permLift (outP g) ρ)) (topCL code act inProgram outP g (y.drop (nVars f)) ρ))
            (permTwist (inProgram (.tensor f g)) (outP (.tensor f g)) ρ) =
          CExpr.rootListAt f (fun j => twSlotList τ (leafV j).1 (leafV j).2) vb *
            CExpr.rootListAt g (fun j => twSlotList τ (leafV j).1 (leafV j).2) (vb + (CExpr.varKinds f).length)
        have e2 : inProgram (.tensor f g) = inProgram g * inProgram f := by rw [hin, hinf, hing, wordPerm_append]
        have e3 : outP (.tensor f g) = outP g * outP f := by rw [hout, houtf, houtg, wordPerm_append]
        rw [e2, e3, permTwist_tensor, twSlotList_mul τ act hact hmul, ← ihf, ← ihg]
      · exact absurd hE (by simp)

end Top

end SymPlGH.Evaluation.Odd.Record
