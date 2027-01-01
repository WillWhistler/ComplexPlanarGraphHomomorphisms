module

public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundle

/-!
# One finite sum for an actual positive–negative operator bundle

The recursive adjacent closures of an `m`-port operator interface
are a single sum over assignments to its `m` internal wires. The
expansion below records the exact order of the surviving outer ports
and of the restored middle labels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

variable {F : Type} [Field F] {d : ℕ}

/-- Restore all paired boundary values from the final outer
assignment and one label per contracted wire. The first restored
label is adjacent to the positive–negative middle seam. -/
def positiveNegativePositiveExpandedAssignment (a b : ℕ) :
    (m : ℕ) →
      (Fin ((a+0)+(0+b)) → Domain d) →
      (Fin m → Domain d) →
      Fin ((a+m)+(m+b)) → Domain d
  | 0, outer, _middle => outer
  | m+1, outer, middle =>
      let smaller := positiveNegativePositiveExpandedAssignment a b m
        outer (middle ∘ Fin.succ)
      let left : Fin (a+m) → Domain d :=
        smaller ∘ Fin.castAdd (m+b)
      let right : Fin (m+b) → Domain d :=
        smaller ∘ Fin.natAdd (a+m)
      (Fin.append (Fin.snoc left (middle 0))
        (Fin.cons (middle 0) right)) ∘
          Fin.cast (by omega : (a+(m+1))+((m+1)+b) =
            ((a+m)+1)+((m+b)+1))

/-- The recursive physical bundle contraction is exactly one finite
sum over the full internal input word. -/
theorem positiveNegativePositiveBundleContract_eq_sum
    (a b : ℕ) :
    ∀ (m : ℕ)
      (value : (Fin ((a+m)+(m+b)) → Domain d) → F)
      (outer : Fin ((a+0)+(0+b)) → Domain d),
      positiveNegativePositiveBundleContract a b m value outer =
        ∑ middle : Fin m → Domain d,
          value (positiveNegativePositiveExpandedAssignment
            a b m outer middle) := by
  intro m
  induction m with
  | zero =>
      intro value outer
      simp [positiveNegativePositiveBundleContract,
        positiveNegativePositiveExpandedAssignment]
  | succ m ih =>
      intro value outer
      let next : (Fin ((a+m)+(m+b)) → Domain d) → F :=
        fun assignment =>
          let left : Fin (a+m) → Domain d :=
            assignment ∘ Fin.castAdd (m+b)
          let right : Fin (m+b) → Domain d :=
            assignment ∘ Fin.natAdd (a+m)
          ∑ x : Domain d,
            value ((Fin.append (Fin.snoc left x)
              (Fin.cons x right)) ∘
                Fin.cast (by omega : (a+(m+1))+((m+1)+b) =
                  ((a+m)+1)+((m+b)+1)))
      change positiveNegativePositiveBundleContract a b m next outer = _
      rw [ih]
      let reindex :
          ((Fin m → Domain d) × Domain d) ≃
            (Fin (m+1) → Domain d) :=
        (Equiv.prodComm _ _).trans
          (Fin.consEquiv (fun _ => Domain d))
      calc
        (∑ tail : Fin m → Domain d,
          next (positiveNegativePositiveExpandedAssignment
            a b m outer tail)) =
          ∑ tail : Fin m → Domain d,
            ∑ x : Domain d,
              value (positiveNegativePositiveExpandedAssignment
                a b (m+1) outer (Fin.cons x tail)) := by
                  apply Finset.sum_congr rfl
                  intro tail _
                  apply Finset.sum_congr rfl
                  intro x _
                  rfl
        _ = ∑ choice : (Fin m → Domain d) × Domain d,
              value (positiveNegativePositiveExpandedAssignment
                a b (m+1) outer (Fin.cons choice.2 choice.1)) := by
                  rw [Fintype.sum_prod_type]
        _ = ∑ middle : Fin (m+1) → Domain d,
              value (positiveNegativePositiveExpandedAssignment
                a b (m+1) outer middle) := by
                  apply Fintype.sum_equiv reindex
                  intro choice
                  congr 1

/-- The restored assignment has four ordered blocks: outer host
prefix, the internal word in reverse order at the host, the internal
word in forward order at the operator, and outer operator output. -/
theorem positiveNegativePositiveExpandedAssignment_blocks
    (a b : ℕ) (hostPrefix : Fin a → Domain d)
    (operatorOutput : Fin b → Domain d) :
    ∀ (m : ℕ) (middle : Fin m → Domain d),
      positiveNegativePositiveExpandedAssignment a b m
          ((Fin.append hostPrefix operatorOutput) ∘
            Fin.cast (by omega : (a+0)+(0+b) = a+b)) middle =
        Fin.append
          (Fin.append hostPrefix (middle ∘ Fin.revPerm))
          (Fin.append middle operatorOutput) := by
  intro m
  induction m with
  | zero =>
      intro middle
      funext i
      simp only [positiveNegativePositiveExpandedAssignment,
        Function.comp_apply, Fin.append_right_nil, Fin.append_left_nil]
      cases i using Fin.addCases with
      | left j =>
          rw [Fin.append_left]
          have hj : Fin.cast (by omega : (a+0)+(0+b) = a+b)
              (Fin.castAdd (0+b) j) =
            Fin.castAdd b (Fin.cast (by omega : a+0=a) j) := Fin.ext rfl
          rw [hj, Fin.append_left]
          rfl
      | right j =>
          rw [Fin.append_right]
          have hj : Fin.cast (by omega : (a+0)+(0+b) = a+b)
              (Fin.natAdd (a+0) j) =
            Fin.natAdd a (Fin.cast (by omega : 0+b=b) j) := Fin.ext rfl
          rw [hj, Fin.append_right]
          rfl
  | succ m ih =>
      intro middle
      change
        (Fin.append
          (Fin.snoc
            (positiveNegativePositiveExpandedAssignment a b m
              ((Fin.append hostPrefix operatorOutput) ∘
                Fin.cast (by omega : (a+0)+(0+b) = a+b))
              (middle ∘ Fin.succ) ∘ Fin.castAdd (m+b))
            (middle 0))
          (Fin.cons (middle 0)
            (positiveNegativePositiveExpandedAssignment a b m
              ((Fin.append hostPrefix operatorOutput) ∘
                Fin.cast (by omega : (a+0)+(0+b) = a+b))
              (middle ∘ Fin.succ) ∘ Fin.natAdd (a+m)))) ∘
            Fin.cast (by omega : (a+(m+1))+((m+1)+b) =
              ((a+m)+1)+((m+b)+1)) = _
      rw [ih (middle ∘ Fin.succ)]
      let tail : Fin m → Domain d := middle ∘ Fin.succ
      have hleft :
          Fin.append (Fin.append hostPrefix (tail ∘ Fin.revPerm))
              (Fin.append tail operatorOutput) ∘ Fin.castAdd (m+b) =
            Fin.append hostPrefix (tail ∘ Fin.revPerm) := by
        funext i
        exact Fin.append_left _ _ i
      have hright :
          Fin.append (Fin.append hostPrefix (tail ∘ Fin.revPerm))
              (Fin.append tail operatorOutput) ∘ Fin.natAdd (a+m) =
            Fin.append tail operatorOutput := by
        funext i
        exact Fin.append_right _ _ i
      change
        (Fin.append
          (Fin.snoc
            (Fin.append (Fin.append hostPrefix (tail ∘ Fin.revPerm))
              (Fin.append tail operatorOutput) ∘ Fin.castAdd (m+b))
            (middle 0))
          (Fin.cons (middle 0)
            (Fin.append (Fin.append hostPrefix (tail ∘ Fin.revPerm))
              (Fin.append tail operatorOutput) ∘ Fin.natAdd (a+m)))) ∘
            Fin.cast (by omega : (a+(m+1))+((m+1)+b) =
              ((a+m)+1)+((m+b)+1)) = _
      rw [hleft, hright]
      have hmiddle : middle = Fin.cons (middle 0) tail := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      have hreverse : middle ∘ Fin.revPerm =
          Fin.snoc (tail ∘ Fin.revPerm) (middle 0) := by
        rw [hmiddle]
        exact Fin.cons_comp_rev (middle 0) tail
      rw [hreverse, Fin.append_snoc]
      rw [hmiddle, Fin.append_cons]
      funext i
      cases i using Fin.addCases with
      | left j =>
          simp only [Function.comp_apply, Fin.append_left]
          have hj : Fin.cast (by omega : (a+(m+1))+((m+1)+b) =
              ((a+m)+1)+((m+b)+1))
              (Fin.castAdd ((m+1)+b) j) =
            Fin.castAdd ((m+b)+1)
              (Fin.cast (by omega : a+(m+1) = (a+m)+1) j) := Fin.ext rfl
          rw [hj, Fin.append_left]
          congr 1
      | right j =>
          simp only [Function.comp_apply, Fin.append_right]
          have hj : Fin.cast (by omega : (a+(m+1))+((m+1)+b) =
              ((a+m)+1)+((m+b)+1))
              (Fin.natAdd (a+(m+1)) j) =
            Fin.natAdd ((a+m)+1)
              (Fin.cast (by omega : (m+1)+b = (m+b)+1) j) := Fin.ext rfl
          rw [hj, Fin.append_right]
          congr 1

/-- The actual operator application is ordinary matrix-vector
multiplication with the operator's negative input in boundary order.
The host block is reversed because adjacent gluing starts at the
host's last port and the operator's first negative port. -/
theorem applyLastPositiveBlockOperator_sum_value
    (a m b : ℕ) (ha : 0 < a) (palette : Palette F d)
    (host : PaletteFormalBoundary palette
      (fun _ : Fin (a+m) => true))
    (operator : PaletteFormalBoundary palette
      (oppositeParallelWord m b))
    (hostPrefix : Fin a → Domain d)
    (operatorOutput : Fin b → Domain d) :
    (applyLastPositiveBlockOperator a m b ha palette host operator).sourceValue
        (Fin.append hostPrefix operatorOutput) =
      ∑ middle : Fin m → Domain d,
        host.sourceValue
            (Fin.append hostPrefix (middle ∘ Fin.revPerm)) *
          operator.sourceValue
            (Fin.append middle operatorOutput) := by
  rw [applyLastPositiveBlockOperator_value,
    positiveNegativePositiveBundleContract_eq_sum]
  apply Finset.sum_congr rfl
  intro middle _
  rw [positiveNegativePositiveExpandedAssignment_blocks
    a b hostPrefix operatorOutput m middle]
  unfold juxtaposeBoundaryTensor
  have hleft :
      Fin.append (Fin.append hostPrefix (middle ∘ Fin.revPerm))
          (Fin.append middle operatorOutput) ∘ Fin.castAdd (m+b) =
        Fin.append hostPrefix (middle ∘ Fin.revPerm) := by
    funext i
    exact Fin.append_left _ _ i
  have hright :
      Fin.append (Fin.append hostPrefix (middle ∘ Fin.revPerm))
          (Fin.append middle operatorOutput) ∘ Fin.natAdd (a+m) =
        Fin.append middle operatorOutput := by
    funext i
    exact Fin.append_right _ _ i
  rw [hleft, hright]

end SymPlGH.Bridge
