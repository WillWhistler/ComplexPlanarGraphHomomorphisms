module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualUnaryPowers
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuWeightedTwoCopyPhysical

/-!
# Powered weighted equality wire from one named unary

A left equality corolla of degree `2 + copies` has two retained
positive ports. Capping all other ports with copies of one actual
right unary produces the diagonal connector at the corresponding
power, with its exact projective scale. This is the physical wire
needed by the cube-root crossed-Gram symmetric seed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

/-- Repeated right-unary caps on a left equality corolla realize a
two-port positive weighted equality table at the chosen power. -/
theorem caiFuPoweredWeightedCopyWire_actual
    (P : Presentation 2)
    (copies : ℕ)
    (copy : PaletteFormalBoundary P.palette
      (fun _ : Fin (2 + copies) => true))
    (rightUnary : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => false))
    (hcopy : ∀ (boundary : Fin 2 → Fin 2)
        (internal : Fin copies → Fin 2),
      copy.sourceValue (Fin.append boundary internal) =
        if boundary 0 = boundary 1 ∧
          internal = (fun _ => boundary 0) then 1 else 0)
    (scalar weight : P.K)
    (htable : ∀ state : Fin 2,
      rightUnary.sourceValue ![state] =
        scalar * (if state = 0 then 1 else weight)) :
    (fun boundary : Fin 2 → Fin 2 =>
      if boundary 0 = boundary 1 then
        scalar ^ copies *
          (if boundary 0 = 0 then 1 else weight ^ copies)
      else 0) ∈
      actualBoundaryValues P.palette 2 (fun _ => true) := by
  let probes : Fin copies → Fin 2 → P.K :=
    fun _ state => rightUnary.sourceValue ![state]
  have hprobes : ∀ j : Fin copies,
      unaryBoundaryValue (probes j) ∈
        actualBoundaryValues P.palette 1
          ![!(fun _ : Fin (2 + copies) => true)
              (retainedSuffixPort 2 copies j)] := by
    intro j
    have hprobe : unaryBoundaryValue (probes j) =
        rightUnary.sourceValue := by
      funext bits
      have hbits : bits = ![bits 0] := by
        funext port
        fin_cases port
        rfl
      rw [hbits]
      rfl
    rw [hprobe]
    have hword :
        (![!(fun _ : Fin (2 + copies) => true)
            (retainedSuffixPort 2 copies j)] : Fin 1 → Bool) =
          (fun _ => false) := by
      funext port
      fin_cases port
      rfl
    rw [hword]
    exact rightUnary.sourceValue_mem
  have hphysical := actualBoundaryValues_retainedPrefixSum
    P.palette 2 copies (fun _ : Fin (2 + copies) => true)
    copy.sourceValue probes copy.sourceValue_mem hprobes
  have hvalue :
      (fun boundary : Fin 2 → Fin 2 =>
        ∑ internal : Fin copies → Fin 2,
          (∏ j : Fin copies, probes j (internal j)) *
            copy.sourceValue
              (retainedPrefixFill 2 copies boundary internal)) =
      (fun boundary : Fin 2 → Fin 2 =>
        if boundary 0 = boundary 1 then
          scalar ^ copies *
            (if boundary 0 = 0 then 1 else weight ^ copies)
        else 0) := by
    funext boundary
    by_cases hab : boundary 0 = boundary 1
    · have hsum :
          (∑ internal : Fin copies → Fin 2,
            (∏ j : Fin copies, probes j (internal j)) *
              copy.sourceValue
                (retainedPrefixFill 2 copies boundary internal)) =
          ∏ j : Fin copies, probes j (boundary 0) := by
        calc
          _ = (∏ j : Fin copies,
                probes j ((fun _ : Fin copies => boundary 0) j)) *
              copy.sourceValue
                (retainedPrefixFill 2 copies boundary
                  (fun _ : Fin copies => boundary 0)) := by
            apply Finset.sum_eq_single (fun _ : Fin copies => boundary 0)
            · intro internal _ hne
              have hzero :
                  copy.sourceValue
                    (retainedPrefixFill 2 copies boundary internal) = 0 := by
                have hcond : ¬ (boundary 0 = boundary 1 ∧
                    internal = fun _ => boundary 0) := by
                  intro h
                  exact hne h.2
                change copy.sourceValue
                  (Fin.append boundary internal) = 0
                rw [hcopy]
                simp [hcond]
              simp [hzero]
            · intro hnotmem
              exact False.elim (hnotmem (Finset.mem_univ _))
          _ = ∏ j : Fin copies, probes j (boundary 0) := by
            have hone : copy.sourceValue
                (Fin.append boundary
                  (fun _ : Fin copies => boundary 0)) = 1 := by
              rw [hcopy]
              simp [hab]
            change (∏ j : Fin copies, probes j (boundary 0)) *
              copy.sourceValue
                (Fin.append boundary
                  (fun _ : Fin copies => boundary 0)) = _
            rw [hone, mul_one]
      rw [hsum]
      simp only [hab, ite_true]
      simp [probes, htable, mul_pow]
    · have hzero (internal : Fin copies → Fin 2) :
          copy.sourceValue
            (retainedPrefixFill 2 copies boundary internal) = 0 := by
        have hcond : ¬ (boundary 0 = boundary 1 ∧
            internal = fun _ => boundary 0) := by
          intro h
          exact hab h.1
        change copy.sourceValue
          (Fin.append boundary internal) = 0
        rw [hcopy]
        simp [hcond]
      simp [hzero, hab]
  rw [← hvalue]
  have hword :
      (fun j : Fin 2 =>
        (fun _ : Fin (2 + copies) => true)
          (retainedPrefixPort 2 copies j)) =
        (fun _ => true) := by
    funext j
    rfl
  simpa only [hword] using hphysical

/-- Two powered wires join two right ternary copies in the
outer-plane crossed network. The exact scale is squared because the
network uses two independent copies of the same powered connector. -/
theorem caiFuPoweredWeightedCrossedGram_scaledActual
    (P : Presentation 2)
    (copies : ℕ)
    (source : PaletteFormalBoundary P.palette
      (fun _ : Fin 3 => false))
    (copy : PaletteFormalBoundary P.palette
      (fun _ : Fin (2 + copies) => true))
    (rightUnary : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => false))
    (hcopy : ∀ (boundary : Fin 2 → Fin 2)
        (internal : Fin copies → Fin 2),
      copy.sourceValue (Fin.append boundary internal) =
        if boundary 0 = boundary 1 ∧
          internal = (fun _ => boundary 0) then 1 else 0)
    (scalar weight : P.K)
    (htable : ∀ state : Fin 2,
      rightUnary.sourceValue ![state] =
        scalar * (if state = 0 then 1 else weight)) :
    (fun bits : Fin 2 → Fin 2 =>
      (scalar ^ copies) ^ 2 *
        caiFuThreeProbeWeightedCrossedGram
          source.sourceValue (weight ^ copies) bits) ∈
      actualBoundaryValues P.palette 2
        (fun _ => false) := by
  let wireTable : (Fin 2 → Fin 2) → P.K :=
    fun boundary =>
      if boundary 0 = boundary 1 then
        scalar ^ copies *
          (if boundary 0 = 0 then 1 else weight ^ copies)
      else 0
  have hwire : wireTable ∈ actualBoundaryValues
      P.palette 2 (fun _ => true) :=
    caiFuPoweredWeightedCopyWire_actual P copies copy
      rightUnary hcopy scalar weight htable
  obtain ⟨gadget, hplane, ⟨cert, hword⟩, heval⟩ :=
    (mem_actualBoundaryValues_iff P.palette 2
      (fun _ : Fin 2 => true) wireTable).mp hwire
  let wire : PaletteFormalBoundary P.palette
      (fun _ : Fin 2 => true) :=
    ⟨gadget, hplane, cert, hword⟩
  have hwireTable (a b : Fin 2) :
      wire.sourceValue ![a, b] =
        if a = b then
          scalar ^ copies *
            (if a = 0 then 1 else weight ^ copies)
        else 0 := by
    have h := congrFun heval ![a, b]
    change gadget.evaluate ![a, b] = _
    exact h
  have hvalue := caiFuTwoCopyPhysical_weightedValue
    P source wire (scalar ^ copies) (weight ^ copies)
      hwireTable
  have hmem :=
    (caiFuTwoCopyPhysical P.palette source source wire wire).sourceValue_mem
  rw [hvalue] at hmem
  exact hmem

end SymPlGH.Bridge
