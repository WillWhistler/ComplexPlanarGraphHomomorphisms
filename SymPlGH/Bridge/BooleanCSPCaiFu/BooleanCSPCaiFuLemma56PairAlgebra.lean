module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma53PhysicalPairFlip
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuArityFourRegularMGIChart
public import SymPlGH.Problem.Binary.BinaryAffineSupportOrbit

/-!
# The signed two-copy pair selector of Cai–Fu Lemma 5.6

The literal planar pair construction has two internal Boolean states.
The negative diagonal weights the first of them. This module proves
the finite algebra that selects a nonzero occupied pair after the
vacuum cancels; the physical construction is in the companion module.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core.CaiFu
open SymPlGH.GHStatement
open scoped BigOperators

variable {K : Type} [Field K]

/-- The ordered two-copy table with a negative diagonal on the
first internal state. -/
def caiFuLemma56SignedChild (table : (Fin 4 → Fin 2) → K)
    (bits : Fin 4 → Fin 2) : K :=
  ∑ w : Fin 2, ∑ a : Fin 2,
    table ![bits 0,bits 1,a,w] *
      table ![bits 2,bits 3,w,a] *
        (if a = 0 then 1 else -1)

private theorem child_expand
    (table : (Fin 4 → Fin 2) → K) (bits : Fin 4 → Fin 2) :
    caiFuLemma56SignedChild table bits =
      table ![bits 0,bits 1,0,0] * table ![bits 2,bits 3,0,0] +
      table ![bits 0,bits 1,1,0] * table ![bits 2,bits 3,0,1] * (-1) +
      table ![bits 0,bits 1,0,1] * table ![bits 2,bits 3,1,0] +
      table ![bits 0,bits 1,1,1] * table ![bits 2,bits 3,1,1] * (-1) := by
  simp [caiFuLemma56SignedChild, Fin.sum_univ_two]
  ring

/-- For an even quaternary table with value `1` at `0000`, its signed child at `0000` is `1 - t^2`,
    where `t` is the table value at `0011`. -/
theorem caiFuLemma56SignedChild_vacuum
    (table : (Fin 4 → Fin 2) → K)
    (even : FourEvenSupport table)
    (vacuum : table ![0,0,0,0] = 1) :
    caiFuLemma56SignedChild table ![0,0,0,0] =
      1 - (table ![0,0,1,1]) ^ 2 := by
  have h0010 : table ![0,0,1,0] = 0 := even _ (by decide)
  have h0001 : table ![0,0,0,1] = 0 := even _ (by decide)
  rw [child_expand]
  simp [vacuum, h0010, h0001]
  ring

/-- The signed child at `(0, 0, 1, 1)` is `t(1100) - t(0011) * t(1111)`. -/
theorem caiFuLemma56SignedChild_outerPair
    (table : (Fin 4 → Fin 2) → K)
    (even : FourEvenSupport table)
    (vacuum : table ![0,0,0,0] = 1) :
    caiFuLemma56SignedChild table ![0,0,1,1] =
      table ![1,1,0,0] -
        table ![0,0,1,1] * table ![1,1,1,1] := by
  have h0010 : table ![0,0,1,0] = 0 := even _ (by decide)
  have h0001 : table ![0,0,0,1] = 0 := even _ (by decide)
  rw [child_expand]
  simp [vacuum, h0010, h0001]
  ring

/-- The signed child at `(0, 1, 1, 0)` is minus the inner determinant of the table. -/
theorem caiFuLemma56SignedChild_innerPair
    (table : (Fin 4 → Fin 2) → K)
    (even : FourEvenSupport table) :
    caiFuLemma56SignedChild table ![0,1,1,0] =
      -(caiFuFourInnerDet table) := by
  have h0100 : table ![0,1,0,0] = 0 := even _ (by decide)
  have h0111 : table ![0,1,1,1] = 0 := even _ (by decide)
  rw [child_expand]
  simp [h0100, h0111, caiFuFourInnerDet]
  ring

/-- The signed two-copy child has even support whenever its source
does. No scalar normalization is used here. -/
theorem caiFuLemma56SignedChild_even
    (table : (Fin 4 → Fin 2) → K)
    (even : FourEvenSupport table) :
    FourEvenSupport (caiFuLemma56SignedChild table) := by
  intro bits odd
  have hsplit : ∀ (u v : Fin 2),
      table ![bits 0,bits 1,u,v] = 0 ∨
      table ![bits 2,bits 3,v,u] = 0 := by
    intro u v
    by_cases h : booleanHammingWeight ![bits 0,bits 1,u,v] % 2 = 1
    · exact Or.inl (even _ h)
    · right
      apply even
      have hw : booleanHammingWeight bits =
          (bits 0).val + (bits 1).val + (bits 2).val + (bits 3).val := by
        simp [booleanHammingWeight, Fin.sum_univ_succ]
        omega
      simp [booleanHammingWeight, Fin.sum_univ_succ] at h odd ⊢
      omega
  unfold caiFuLemma56SignedChild
  apply Finset.sum_eq_zero
  intro v _
  apply Finset.sum_eq_zero
  intro u _
  rcases hsplit u v with h | h
  · simp [h]
  · simp [h]

/-- If the adjacent source pair is a sign, either an outer child
pair survives, or the nonzero matchgate determinant defect forces
an inner child pair to survive. -/
theorem caiFuLemma56SignedChild_exists_nonzero_pair
    (table : (Fin 4 → Fin 2) → K)
    (even : FourEvenSupport table)
    (vacuum : table ![0,0,0,0] = 1)
    (adjacentSquare : (table ![0,0,1,1]) ^ 2 = 1)
    (defect : caiFuFourOuterDet table -
      caiFuFourInnerDet table ≠ 0) :
    ∃ i j : Fin 4, i < j ∧
      caiFuLemma56SignedChild table
        (binaryWordOfSupport {i,j}) ≠ 0 := by
  by_cases outer : table ![1,1,0,0] -
      table ![0,0,1,1] * table ![1,1,1,1] ≠ 0
  · refine ⟨2, 3, by decide, ?_⟩
    have hbits : binaryWordOfSupport ({2,3} : Finset (Fin 4)) = ![0,0,1,1] := by
      funext k
      fin_cases k <;> decide
    rw [hbits, caiFuLemma56SignedChild_outerPair table even vacuum]
    exact outer
  · refine ⟨1, 2, by decide, ?_⟩
    have hbits : binaryWordOfSupport ({1,2} : Finset (Fin 4)) = ![0,1,1,0] := by
      funext k
      fin_cases k <;> decide
    rw [hbits, caiFuLemma56SignedChild_innerPair table even]
    have houter : caiFuFourOuterDet table = 0 := by
      have hc : table ![1,1,0,0] =
          table ![0,0,1,1] * table ![1,1,1,1] := by
        exact sub_eq_zero.mp (not_not.mp outer)
      simp [caiFuFourOuterDet, vacuum, hc]
      calc
        table ![1,1,1,1] -
            table ![0,0,1,1] *
              (table ![0,0,1,1] * table ![1,1,1,1]) =
            (1 - (table ![0,0,1,1]) ^ 2) *
              table ![1,1,1,1] := by ring
        _ = 0 := by rw [adjacentSquare]; ring
    have hinner : caiFuFourInnerDet table ≠ 0 := by
      intro zero
      apply defect
      rw [houter, zero]
      ring
    exact neg_ne_zero.mpr hinner

end SymPlGH.Bridge
