module

public import SymPlGH.Problem.CaiChen.CaiChenSurvivingClassStatesProgram
public import SymPlGH.Problem.CaiChen.CaiChenUnionExpandedFrameSemantic
public import SymPlGH.Complexity.Structured.MalTsevDropLastFrameProgram

/-!
# One descending row packet and its cancellation test

This packet describes one already constructed higher marginal. It
has no data for lower marginals: each higher row is either zero or a
nonzero scale times its class's representative vector. The coordinate
sum decides whether that class survives one suffix summation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open scoped BigOperators

/-- Exact local row data at one higher marginal level. The class
names and vectors are finite fixed-domain data; constructing them
from the public source is a separate step. -/
structure LocalHigherRowPacket
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K) where
  label : (Fin n → Fin d) → Option (Fin d)
  vector : Fin d → Fin d → P.K
  scale : (Fin n → Fin d) → P.K
  row_zero : ∀ pre, label pre = none →
    ∀ colour, f (Fin.snoc pre colour) = 0
  row_some : ∀ pre j, label pre = some j →
    scale pre ≠ 0 ∧
      ∀ colour,
        f (Fin.snoc pre colour) =
          scale pre * vector j colour

/-- Sum one final coordinate of the higher marginal. -/
noncomputable def sumLastRow
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pre : Fin n → Fin d) : P.K :=
  ∑ colour : Fin d, f (Fin.snoc pre colour)

/-- A higher class survives precisely when its representative vector has
nonzero sum. In particular, a nonzero higher row can disappear by
cancellation. -/
theorem LocalHigherRowPacket.sumLastRow_ne_zero_iff
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (packet : LocalHigherRowPacket P f)
    (pre : Fin n → Fin d) :
    sumLastRow P f pre ≠ 0 ↔
      ∃ j : Fin d, packet.label pre = some j ∧
        (∑ colour : Fin d, packet.vector j colour) ≠ 0 := by
  cases hlabel : packet.label pre with
  | none =>
      have hzero : sumLastRow P f pre = 0 := by
        unfold sumLastRow
        exact Finset.sum_eq_zero fun colour _ =>
          packet.row_zero pre hlabel colour
      simp [hzero]
  | some j =>
      obtain ⟨hscale, hrow⟩ :=
        packet.row_some pre j hlabel
      have hsum : sumLastRow P f pre =
          packet.scale pre *
            ∑ colour : Fin d, packet.vector j colour := by
        unfold sumLastRow
        simp_rw [hrow]
        rw [Finset.mul_sum]
      rw [hsum]
      constructor
      · intro hnonzero
        refine ⟨j, rfl, ?_⟩
        intro hsumZero
        exact hnonzero (by rw [hsumZero, mul_zero])
      · rintro ⟨j', hj', hsumNonzero⟩
        have hj : j = j' := Option.some.inj hj'
        subst j'
        exact mul_ne_zero hscale hsumNonzero

end SymPlGH.Problem.CaiChen
