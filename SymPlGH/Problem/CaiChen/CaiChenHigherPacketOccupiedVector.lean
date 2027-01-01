module

public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketNormalization
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalHigherPacket

/-!
# Nonzero physical vectors of occupied higher classes

The split-certified ray table labels only supported original-marginal
rows. Its local row equation has a nonzero scale, so the physical
representative vector of any occupied class is nonzero.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A labelled higher packet has a nonzero vector. -/
theorem originalMarginalHigherPacket_at_vector_ne_zero_of_label
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (source : ExactOriginalRaySource P L scalar)
    (pre : Fin (originalMarginalPrefixArity P L
      source.val.val.1) → Fin d)
    (classId : Fin d)
    (hlabel :
      (originalMarginalHigherPacketAt P L scalar fallback
        source.val source.property.1 source.property.2).label
          pre = some classId) :
    (originalMarginalHigherPacketAt P L scalar fallback
      source.val source.property.1 source.property.2).vector
        classId ≠ 0 := by
  let packet := originalMarginalHigherPacketAt P L scalar
    fallback source.val source.property.1 source.property.2
  have hsupport : OriginalMarginalRowSupported P L
      source.val.val.1 pre :=
    (originalMarginalHigherPacket_at_label_iff P L scalar
      fallback source.val source.property.1 source.property.2
      pre classId).mp hlabel |>.1
  obtain ⟨_, hrow⟩ := packet.row_some pre classId hlabel
  intro hvectorZero
  have hrowZero :
      nonplanarRowVector
        (originalSplitMarginal P L source.val.val.1
          source.property.1) pre = 0 := by
    funext colour
    change (originalSplitMarginal P L source.val.val.1
      source.property.1) (Fin.snoc pre colour) = 0
    rw [hrow colour, hvectorZero]
    simp
  have hvalueZero : originalMarginalRowValue P L
      source.val.val.1 pre = 0 := by
    rw [originalSplitMarginal_row P L source.val.val.1
      source.property.1 pre]
    exact hrowZero
  exact hsupport hvalueZero

end SymPlGH.Problem.CaiChen
