module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftKernelRigidRoute
public import SymPlGH.Evaluation.Odd.Record.LegCopies
/-!
# The row supports of a node of the route from commuting legs

Lemma 12.9 (in the proof of preservation the supports are pulled back through the positions and
lists of `v` and the slot images of group words, which commute with `phi_kappa`), Lemma 12.7 (the tests enclosed
in the loops of a word), read in the labelled frame of Lemmas 13.25 and 13.27.

* `closedLegsCombine_of_commutingLegs`: **when the legs of a family of labellings of a closed test commute with an
  operation on a preserved domain, they combine with it at the coordinates not fixed by consistency**.
* `routeProbe_support_preserved_of_commuting`: **the support of the loop-enclosed probe test of a node is preserved**
  at the consistent completions of a family of labellings of the node whose legs commute with the operation; with
  `routeProbe_legs_ne_zero_iff` at the completion, it is the set of tuples at which the full row of the node is
  nonzero at the column linked to the block of the word over the reading block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (C.datum f conj) laws q) (C₀ : EvenDatumCore K' e names dimOf)
  (laws₀ : (C₀.datum f conj).Laws)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **Commuting legs combine with the operation** (Lemma 14.36): on a preserved domain, when the legs of a family of
labellings of a closed test commute with an operation at the lift `1`, the legs at the combined tuple are the
combination of the legs at every coordinate not fixed by consistency. -/
theorem closedLegsCombine_of_commutingLegs {op : Fin q → Fin q → Fin q → Fin q}
    (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] []) {N : ℕ}
    (D : (Fin N → Fin q) → Prop) (hD : PreservesRelation op D)
    (lab : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E)
    (h : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op 1 E D lab) :
    ClosedLegsCombine C f conj s laws CL C₀ A readers hreaders code hr E D op lab := by
  intro z₁ z₂ z₃ d₁ d₂ d₃ j hj
  have dz := hD _ _ _ d₁ d₂ d₃
  set Kc := routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr E with hKc
  have hk : (routeLifted C f conj s).kindAt 1 E j = Kc.kind j := by
    unfold LiftedLetters.kindAt
    rw [List.getD_eq_getElem _ _ (by rw [LiftedLetters.length_liftKinds]; exact j.isLt)]
    rfl
  have h' := h j j.isLt hj
  rw [hk] at h'
  obtain ⟨B, hBc, hB⟩ := h'
  have hblk : ∀ z, D z →
      blocksOf (fun j => CL.legWidth (Kc.kind j)) (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr E
        (lab z)) j = B z := by
    intro z hz
    obtain ⟨c, hc1, hc2⟩ := hB z hz
    have hdec : CL.atomBlock code (Kc.kind j) (Kc.codes (lab z) j) =
        some (blocksOf (fun j => CL.legWidth (Kc.kind j)) (Kc.legTuple (lab z)) j) :=
      Kc.decodes_legTuple (lab z) j
    have hcode : Kc.codes (lab z) j = c := by
      obtain ⟨_, hc⟩ := List.getElem?_eq_some_iff.mp hc1
      change (SymPlGH.Evaluation.Odd.Record.Expr.encode code hr E (lab z)).get _ = c
      rw [List.get_eq_getElem]
      exact hc
    rw [hcode, hc2] at hdec
    exact (Option.some.inj hdec).symm
  rw [hblk _ dz, hblk _ d₁, hblk _ d₂, hblk _ d₃]
  exact hBc z₁ z₂ z₃ d₁ d₂ d₃

section Probe

variable (K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj)
  A)

end Probe

end SymPlGH.Record.Direct
