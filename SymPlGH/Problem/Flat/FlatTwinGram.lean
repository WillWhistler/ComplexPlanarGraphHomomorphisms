module

public import SymPlGH.Problem.TwoSorted.TwoSortedSideGaugeMoments

/-!
# The balanced twin Gram of a phased block

The Gram over physical colours reads the core Gram with the common
opposite-shore multiplicity. Orthogonality leaves just a scalar and
the physical phases on the same-class blocks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

variable {K : Type} [Field K] {l r c d : ℕ}

/-- If the right phases are `(exponent + 1)`-th roots of unity, every right colour class has
    `colourMultiplicity` members, and the core rows are orthogonal with scale `gramScale`, then the
    powered row Gram entry of the phased block at `(a, a')` is `leftPhase a * leftPhase a' ^
    exponent` times `colourMultiplicity * gramScale` when `a` and `a'` have the same class, and `0`
    otherwise. -/
theorem phasedBlock_poweredRowGram
    (leftClass : Fin l → Fin c) (rightClass : Fin r → Fin d)
    (core : Fin c → Fin d → K) (leftPhase : Fin l → K) (rightPhase : Fin r → K)
    (colourMultiplicity gramScale : K) (exponent : ℕ)
    (unit : ∀ b, rightPhase b ^ (exponent+1) = 1)
    (multiplicity : ∀ j : Fin d,
      (∑ b : Fin r with rightClass b = j, (1 : K)) = colourMultiplicity)
    (orthogonal : ∀ i i' : Fin c,
      (∑ j : Fin d, core i j * core i' j ^ exponent) = if i = i' then gramScale else 0)
    (a a' : Fin l) :
    (∑ b : Fin r, phasedBlock leftClass rightClass core leftPhase rightPhase a b *
      phasedBlock leftClass rightClass core leftPhase rightPhase a' b ^ exponent) =
      leftPhase a * leftPhase a' ^ exponent *
        (if leftClass a = leftClass a' then colourMultiplicity * gramScale else 0) := by
  let term (j : Fin d) := core (leftClass a) j * core (leftClass a') j ^ exponent
  have grouped : (∑ b : Fin r, term (rightClass b)) = colourMultiplicity * ∑ j : Fin d, term j := by
    rw [← Finset.sum_fiberwise Finset.univ rightClass (fun b => term (rightClass b)),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← multiplicity j,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b hb
    rw [(Finset.mem_filter.mp hb).2,one_mul]
  have entry (b : Fin r) :
      phasedBlock leftClass rightClass core leftPhase rightPhase a b *
        phasedBlock leftClass rightClass core leftPhase rightPhase a' b ^ exponent =
        (leftPhase a * leftPhase a' ^ exponent) * term (rightClass b) := by
    have neutral : rightPhase b * rightPhase b ^ exponent = 1 := by
      rw [← pow_succ',unit b]
    simp only [phasedBlock,mul_pow,term]
    calc
      _ = leftPhase a * leftPhase a' ^ exponent *
        (core (leftClass a) (rightClass b) * core (leftClass a') (rightClass b) ^ exponent) *
        (rightPhase b * rightPhase b ^ exponent) := by ac_rfl
      _ = _ := by rw [neutral,mul_one]
  simp only [entry,← Finset.mul_sum,grouped,term,orthogonal]
  split <;> simp

end SymPlGH.TwoSorted
