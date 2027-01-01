module

public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketFromSweep
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalRowBridge

/-!
# Source-paid packet equations at one completed original marginal

The tagged class entries are physical input to the selector. At the
split represented by a checked ray-table source, their local packet
equations become exact original-language suffix-marginal equations.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A completed higher class family gives exact zero/pivot equations
for every valid query prefix. The entries remain encoded runtime
input to the selector program. -/
theorem higherClassNormalizedPacketSelector_exactAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (source : ExactOriginalRaySource P L scalar)
    (entries : List (SplitLocalClassEntry P))
    (hentries : IsPhysicalHigherClassEntryFamily
      P (originalSplitMarginal P L source.val.val.1
        source.property.1)
      (originalMarginalHigherPacketAt P L scalar fallback
        source.val source.property.1 source.property.2)
      operation entries)
    (pre : Fin (originalMarginalPrefixArity P L
      source.val.val.1) → Fin d) :
    let base := source.val.val.1
    let output :=
      (higherClassNormalizedPacketSelectorProgram
        P fallback operation).run (List.ofFn pre, entries)
    (output = none →
      ∀ child : Fin d,
        suffixMarginal (rawListWeight L base.1) base.2
          (List.ofFn pre ++ [child]) = 0) ∧
    (∀ (pivot : Fin d) (printed : List P.K),
      output = some (pivot, printed) →
        ∃ vector : Fin d → P.K,
          printed = List.ofFn vector ∧
          ∀ child : Fin d,
            suffixMarginal (rawListWeight L base.1) base.2
              (List.ofFn pre ++ [child]) =
            suffixMarginal (rawListWeight L base.1) base.2
              (List.ofFn pre ++ [pivot]) * vector child) := by
  dsimp only
  let base := source.val.val.1
  let f := originalSplitMarginal P L base
    source.property.1
  let packet := originalMarginalHigherPacketAt P L
    scalar fallback source.val source.property.1
      source.property.2
  have hcoord (child : Fin d) :
      suffixMarginal (rawListWeight L base.1) base.2
        (List.ofFn pre ++ [child]) =
      f (Fin.snoc pre child) := by
    have hword : List.ofFn (Fin.snoc pre child) =
        List.ofFn pre ++ [child] := by
      rw [List.ofFn_succ']
      simp
    rw [← hword]
    exact rawListWeight_suffixMarginal_eq_nonplanarMarginal
      L base.1
        (originalMarginalPrefixArity P L base + 1)
        base.2 source.property.1
        (Fin.snoc pre child)
  obtain ⟨hzero, hsome⟩ :=
    higherClassNormalizedPacketSelector_localRows
      P f packet fallback operation hmalTsev entries
        hentries pre
  constructor
  · intro hnone child
    rw [hcoord child]
    exact hzero hnone child
  · intro pivot printed hpacketOutput
    obtain ⟨vector, hprinted, hrow⟩ :=
      hsome pivot printed hpacketOutput
    refine ⟨vector, hprinted, ?_⟩
    intro child
    rw [hcoord child, hcoord pivot]
    exact hrow child

end SymPlGH.Problem.CaiChen
