module

public import SymPlGH.Evaluation.Parity.LoopValue

/-!
# The physical value of the triangle chain

Section 16: the
triangle chain of a sorted incidence, with every conjugate side
taken `N - 1` times and loops correcting the degrees, has physical value
`c^{#} ∏ β_{y_i}^{d_i} t^{|Y|}` times the chain value with the moment
`W(2 d)` at every private left vertex of incidence degree `d`
(`chainPinnedValue_eq`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom SymPlGH SymPlGH.ProjectingSpider SymPlGH.TwoSorted PlanarCounting.Statement
open scoped BigOperators Classical

variable {W0 R E : Type} [Fintype W0] [Fintype R] [Fintype E]

omit [Fintype E] in
/-- The pinned chain value sums over the private left colourings. -/
theorem rowBoundaryChainValue_eq {n : ℕ} {I : Incidence (Fin 2 ⊕ W0) R E} (order : ChainLegOrder I)
    (H Hbar : Matrix (Fin n) (Fin n) ℂ) (field : Fin 2 ⊕ W0 → Fin n → ℂ) (pin : Fin 2 → Fin n) :
    order.rowBoundaryChainValue (fun i : Fin 2 => (Sum.inl i : Fin 2 ⊕ W0)) H Hbar field pin =
      ∑ a : W0 → Fin n, (∏ l, field l (Sum.elim pin a l)) *
        ∑ z : (Σ r : R, Fin (chainInternalCount order.legs r)) → Fin n,
          ∏ e : ChainTriangle order.legs × Fin 3, (if e.2 = 1 then Hbar else H)
            (Sum.elim (Sum.elim pin a) z ((chainGraph I order.legs).src e))
            (Sum.elim (Sum.elim pin a) z ((chainGraph I order.legs).dst e)) := by
  unfold ChainLegOrder.rowBoundaryChainValue
  convert pinnedSum_eq pin _ (fun X => Iff.rfl) (fun X => (∏ l, field l (X l)) *
    ∑ z : (Σ r : R, Fin (chainInternalCount order.legs r)) → Fin n,
      ∏ e : ChainTriangle order.legs × Fin 3, (if e.2 = 1 then Hbar else H)
        (Sum.elim X z ((chainGraph I order.legs).src e))
        (Sum.elim X z ((chainGraph I order.legs).dst e))) using 3
  ext X
  simp

/-- The class moment of the squared phases is the moment of twice the degree. -/
theorem classMoment_sq {q n : ℕ} (cls : Fin q → Fin n) (β : Fin q → ℂ) (i : Fin n) (d : ℕ) :
    classMoment cls (fun x => β x ^ 2) i d = classMoment cls β i (2 * d) := by
  simp only [classMoment, ← pow_mul]

variable (I : Incidence (Fin 2 ⊕ W0) R E) (order : ChainLegOrder I)

/-- The conjugate sides of the triangle chain. -/
def chainConj (e : ChainTriangle order.legs × Fin 3) : Bool := decide (e.2 = 1)

/-- Twice the incidence degree at the private left vertices. -/
def chainTarget (w : W0) : ℕ := 2 * leftDegree I (.inr w)

/-- **The physical value of the corrected triangle chain.** -/
theorem chainPinnedValue_eq {q n : ℕ} [DecidableEq W0] [DecidableEq R] (N : ℕ) (hN : Even N) (h2 : 2 ≤ N)
    (heven : ∀ v : (Fin 2 ⊕ W0) ⊕ (Σ r : R, Fin (chainInternalCount order.legs r)),
      Even ((Finset.univ.filter fun e =>
      (toPlanarHomGraph (chainGraph I order.legs)).src e = v).card +
      (Finset.univ.filter fun e => (toPlanarHomGraph (chainGraph I order.legs)).dst e = v).card))
    (cls : Fin q → Fin n) (β : Fin q → ℂ) (S : Fin n → Fin n → ℂ) (c t : ℂ)
    (hβ : ∀ x, β x ^ N = 1) (hdiag : ∀ a, S a a = 1) (hconj : ∀ a a', S a a' ^ (N - 1) = star (S a a'))
    (ht : ∀ i, classMoment cls β i 0 = t) (y : Fin 2 → Fin q) :
    pinnedPlaneGraphValue (withLoops (toPlanarHomGraph (chainGraph I order.legs)))
        (fun e => Matrix.of fun x x' => physicalEdge cls β S c x x' ^
          allCopies (toPlanarHomGraph (chainGraph I order.legs)) (chainConj I order) N (chainTarget I) e)
        (loopPorts (W0 := W0) (Y := Σ r : R, Fin (chainInternalCount order.legs r))) y =
      c ^ (∑ e, allCopies (toPlanarHomGraph (chainGraph I order.legs)) (chainConj I order) N (chainTarget I) e) *
        (∏ i, β (y i) ^ weightedDegree (withLoops (toPlanarHomGraph (chainGraph I order.legs)))
          (allCopies (toPlanarHomGraph (chainGraph I order.legs)) (chainConj I order) N (chainTarget I))
            (.inl (.inl i))) *
        t ^ Fintype.card (Σ r : R, Fin (chainInternalCount order.legs r)) *
        order.rowBoundaryChainValue (fun i : Fin 2 => (Sum.inl i : Fin 2 ⊕ W0)) (Matrix.of S)
          (Matrix.of fun a a' => star (S a a')) (classField cls (fun x => β x ^ 2) I) (fun i => cls (y i)) := by
  refine (pinnedValue_looped (toPlanarHomGraph (chainGraph I order.legs)) (chainConj I order) N
    (chainTarget I) cls β S c t hN h2 (fun w => ⟨_, two_mul _⟩) heven hβ hdiag hconj ht y).trans ?_
  rw [rowBoundaryChainValue_eq]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr (by congr!) fun a _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  · rw [Fintype.prod_sum_type]
    simp only [classField, Sum.elim_inr, Finset.prod_const_one, one_mul, classMoment_sq]
    rfl
  · refine Finset.sum_congr (by congr!) fun z _ => Finset.prod_congr rfl fun e _ => ?_
    by_cases h : e.2 = 1
    · simp [chainConj, h]
      rfl
    · simp [chainConj, h]
      rfl

end SymPlGH.Evaluation.Parity
