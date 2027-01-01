module

public import SymPlGH.Paper.Section13StepsNumbering
public import SymPlGH.Paper.Section13StepsClosedValue

/-!
# Lemmas 13.20, 13.21 and 13.24 as printed: the numbered wires and the right action, identities at
# numbered wires, closure and trace

The setting is that of `SymPlGH.Paper.StepsNumbering`: `L` is the code `s` of a family `F` of label
wires with `d = n + 2 ≥ 2` labels (`full`), whose self-passage fixes the copying tensor; `N` is the
algebra of numberings, `γ_i = slotMat F s n i` the label numbered `i`, and
`β_i (η ⊗ v) = η γ_i(v)`.

* `right_action` (**Lemma 13.20**): the equation `γ_i(v) η' = ∑_k η'_k γ_i(v_k)`; the unitary of
  Lemma 13.20(c) commutes with the right action of `N`; the formula for `β_i^*`, and `β_i^*` commutes
  with both actions.
* `numbered_identities` (**Lemma 13.21**, clauses (a)-(c)).
* `closure_and_trace` (**Lemma 13.24**): for a label wire `Y` of the family, the closure of a map that
  commutes with both actions is the multiplication by a central element, with the trace formula and
  the positivity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsNumbering

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.NumberedWires
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

/-- **Lemma 13.20 (the numbered wires and the right action).** Let `L` be a label wire with
`n + 2 ≥ 2` labels whose self-passage fixes the copying tensor, and let `v ⊗ η' ↦ ∑_k η'_k ⊗ v_k`
be the passage of `L` through the list wire (`F.framePass s (n + 2)`). Then
* `γ_i(v) η' = ∑_k η'_k γ_i(v_k)` for every number `i`, as maps of `L ⊗ N`:
  `m (γ_i ⊗ 1) = m (1 ⊗ γ_i) P`;
* consequently the unitary of Lemma 13.20(c), made of the maps `β_i`, commutes with the right
  action of `N` as well, the right action on each summand `N` being the multiplication from the
  right;
* `β_i^*(η) = ∑_a η γ_i(e_a) ⊗ e_a`, and each `β_i^* : N → N ⊗ L` commutes with both actions. -/
theorem right_action (full : Fintype.card (F.X s) = n + 2) :
    (∀ i : Fin (n + 2), F.regularMul s n * (slotMat F s n i ⊗ₖ (1 : Matrix (Fin (n + 2) → F.X s)
        (Fin (n + 2) → F.X s) ℂ)) =
      F.regularMul s n * ((1 : Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ) ⊗ₖ
        slotMat F s n i) * F.framePass s (n + 2)) ∧
    (∀ (i : Fin (n + 2)) (w : (Fin (n + 2) → F.X s) → ℂ), InN F s n w →
      numberedBeta F s n i * lineRightAct F s n w =
        rightMulM (F.regularMul s n) w * numberedBeta F s n i) ∧
    (∀ (i : Fin (n + 2)) (η : Fin (n + 2) → F.X s) (a : F.X s) (k : Fin (n + 2) → F.X s),
      (numberedBeta F s n i)ᴴ (η, a) k = rightImage F s n a i η k) ∧
    (∀ (i : Fin (n + 2)) (w : (Fin (n + 2) → F.X s) → ℂ), InN F s n w →
      leftAct F s n w * (numberedBeta F s n i)ᴴ =
          (numberedBeta F s n i)ᴴ * leftMulM (F.regularMul s n) w ∧
        lineRightAct F s n w * (numberedBeta F s n i)ᴴ =
          (numberedBeta F s n i)ᴴ * rightMulM (F.regularMul s n) w) :=
  ⟨fun i => slotImage_mul_eq F s n full i,
    fun i w hw => numberedBeta_rightAction F s n full i w hw,
    fun i η a k => numberedBeta_adjoint_apply F s n i η a k,
    fun i w hw => numberedBeta_adjoint_actions F s n full i w hw⟩

/-- **Lemma 13.21 (identities at numbered wires).** Let `L` be a label wire with `n + 2 ≥ 2`
labels whose self-passage fixes the copying tensor, and for numbers `j_1, …, j_k` let
`β_{j_1 ⋯ j_k} (η ⊗ v_1 ⊗ ⋯ ⊗ v_k) = η γ_{j_1}(v_1) ⋯ γ_{j_k}(v_k)` (`betaWord`).
* (a) `β_{j_1 ⋯ j_k}` and its adjoint
  `β^*(η) = ∑ η γ_{j_k}(e_{a_k}) ⋯ γ_{j_1}(e_{a_1}) ⊗ e_{a_1} ⊗ ⋯ ⊗ e_{a_k}` commute with both
  actions of `N`;
* (b) for a map `t : L^k ⊗ X → Y` that commutes with the passages of `L`, the map
  `t_{j_1 ⋯ j_k} = (1 ⊗ t)(β^* ⊗ 1)` commutes with both actions and is linear in `t`;
* (c) a label leg led across a wire by the passage before its numbered wire is taken gives the same
  map as when the numbered wire is taken first and then led across:
  `P_{NY} (γ_i ⊗ 1) = (1 ⊗ γ_i) P_{LY}`. -/
theorem numbered_identities (full : Fintype.card (F.X s) = n + 2) :
    -- (a)
    (∀ (k : ℕ) (J : Fin (k + 1) → Fin (n + 2)),
      (∀ η a b, (betaWord F s n k J)ᴴ (η, a) b = rprodRev F s n k J a η b) ∧
      ∀ w : (Fin (n + 2) → F.X s) → ℂ, InN F s n w →
        betaWord F s n k J * leftAct F s n w = leftMulM (F.regularMul s n) w * betaWord F s n k J ∧
        betaWord F s n k J * rightAct F s n (F.framePass s (k + 1)) w =
          rightMulM (F.regularMul s n) w * betaWord F s n k J ∧
        leftAct F s n w * (betaWord F s n k J)ᴴ =
          (betaWord F s n k J)ᴴ * leftMulM (F.regularMul s n) w ∧
        rightAct F s n (F.framePass s (k + 1)) w * (betaWord F s n k J)ᴴ =
          (betaWord F s n k J)ᴴ * rightMulM (F.regularMul s n) w) ∧
    -- (b)
    (∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      (P : F.Carrier X) (Q : F.Carrier Y) (k : ℕ) (J : Fin (k + 1) → Fin (n + 2)),
      (∀ t : Matrix Y (Lw F s k × X) ℂ,
        PassesMap F s (successiveCarrierPassage (F.framePass s (k + 1)) (P.pass s)) (Q.pass s) t →
          CommutesBoth F s n (P.pass s) (Q.pass s) (numberedMap F s n k J t)) ∧
      ∀ (c : ℂ) (t t' : Matrix Y (Lw F s k × X) ℂ),
        numberedMap F s n k J (c • t + t') =
          c • numberedMap F s n k J t + numberedMap F s n k J t') ∧
    -- (c)
    (∀ {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (i : Fin (n + 2)),
      numPass F s n (P.pass s) * (slotMat F s n i ⊗ₖ (1 : Matrix Y Y ℂ)) =
        ((1 : Matrix Y Y ℂ) ⊗ₖ slotMat F s n i) * P.pass s) :=
  ⟨fun k J => ⟨betaWord_adjoint_apply F s n k J, fun w hw => betaWord_actions F s n full k J w hw⟩,
    fun P Q k J => ⟨fun t ht => numberedMap_actions F s n full P Q k J t ht,
      fun c t t' => numberedMap_linear F s n k J c t t'⟩,
    fun P i => numPass_slotMat F s n full P i⟩

/-- **Lemma 13.24 (closure and trace).** Let `L` be a label wire with `n + 2 ≥ 2` labels whose
self-passage fixes the copying tensor, let `Y` be a label wire of the family (the code `t`), which
`L` passes by the passage `cross s t` between label wires satisfying the Yang-Baxter relation with
the self-passage, and let `T` be a map of `N ⊗ Y` that commutes with both actions. Then the map
`cup_Y^* (T ⊗ 1) cup_Y` of `N` (`closedValue`) is the multiplication by the element
`cl(T) = closedValue T 1_N` of the centre of `N`; for every central `k`,
`tr(T lm_k) = tr_N(lm_{k cl(T)})`; and if `T` is positive semidefinite and `k` is a central
projection, then `tr_N(lm_{k cl(T)}) ≥ 0`, with equality only if `T lm_k = 0`. -/
theorem closure_and_trace_core (t : σ)
    (T : Matrix ((Fin (n + 2) → F.X s) × F.X t) ((Fin (n + 2) → F.X s) × F.X t) ℂ)
    (hT : CommutesBoth F s n ((F.lineCarrier t).pass s) ((F.lineCarrier t).pass s) T) :
    IsCentral F s n (closedValue F s n T *ᵥ F.regularUnit s n) ∧
      closedValue F s n T =
        leftMulM (F.regularMul s n) (closedValue F s n T *ᵥ F.regularUnit s n) *
          F.regularProjection s n ∧
      (∀ k, IsCentral F s n k →
        (T * leftAct F s n k).trace =
          (leftMulM (F.regularMul s n) (prod F s n k (closedValue F s n T *ᵥ F.regularUnit s n)) *
            F.regularProjection s n).trace) ∧
      (T.PosSemidef → ∀ k, IsCentralProjection F s n k →
        0 ≤ (leftMulM (F.regularMul s n)
            (prod F s n k (closedValue F s n T *ᵥ F.regularUnit s n)) *
              F.regularProjection s n).trace ∧
          ((leftMulM (F.regularMul s n)
              (prod F s n k (closedValue F s n T *ᵥ F.regularUnit s n)) *
                F.regularProjection s n).trace = 0 → T * leftAct F s n k = 0)) := by
  have h := closure F s n (F.lineCarrier t) (cupPasses_lineCarrier F s n t) T hT
  exact ⟨h.1, h.2.1, h.2.2, fun hpos k hk =>
    closure_nonneg F s n (F.lineCarrier t) (cupPasses_lineCarrier F s n t) T hT hpos k hk⟩

end SymPlGH.Paper.StepsNumbering
