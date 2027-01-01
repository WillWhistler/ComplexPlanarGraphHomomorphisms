module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitScalarQuery
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalWeightedReturns
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveTerminalCacheMiss
/-!
A checked supported terminal query miss returns the exact row of the original split marginal.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A checked supported terminal query miss returns the exact
singleton weighted type of its full prefix. The returned registry
extends the input registry, so ancestor names remain stable. -/
theorem publicAdaptiveTerminalResolvedQueryProgram_exact_miss_row_of_frame_at
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
    (hpreserves : PreservesRelation operation
      (OriginalMarginalRowSupported P L base))
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = originalMarginalPrefixArity P L base)
    (hframe : MalTsevFrame
      (OriginalMarginalRowSupported P L base)
      (fun tuple => List.ofFn tuple ∈ rows))
    (tuple : Fin
      (originalMarginalPrefixArity P L base) → Fin d)
    (hsupported : OriginalMarginalRowSupported
      P L base tuple)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (hmiss :
      ((adaptiveMarginalPrefixTypeQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows),
              List.ofFn tuple)), cache),
            registry.rows.map List.ofFn)).2.2.2 =
              none) :
    ∃ updated : ActualMarginalRayRegistry P
        (originalSplitMarginal P L base hcount),
      let source :=
        (((base, ((markers, rows),
            List.ofFn tuple)), cache),
          registry.rows.map List.ofFn)
      let answer :=
        (adaptiveMarginalPrefixTypeQueryProgram
          P L default operation scalar).run source
      let result :=
        (publicAdaptiveTerminalResolvedQueryProgram
          P L default).run (source, answer)
      result.1 = updated.rows.map List.ofFn ∧
      registry.rows <+: updated.rows ∧
      IsExactAdaptiveTypeRow P
        (originalSplitMarginal P L base hcount)
        updated (List.ofFn tuple) result.2.2 := by
  obtain ⟨fullRow, chosen, hchosen, hquery,
    hprinted, hrowPrefix⟩ :=
    adaptiveMarginalPrefixTypeQueryProgram_typedAt
      P L hfinite default operation hmalTsev
      scalar base hcount hscalar hpreserves
      markers hlen rows hrows hframe
      (List.ofFn tuple) tuple hsupported
      (by simp) cache registry
  have hchosenEq : chosen = tuple := by
    apply List.ofFn_injective
    have htake : (List.ofFn chosen).take
        (List.ofFn tuple).length =
          List.ofFn chosen := by
      simpa only [List.length_ofFn] using
        (List.take_length (l := List.ofFn chosen))
    calc
      List.ofFn chosen =
          (List.ofFn chosen).take
            (List.ofFn tuple).length := htake.symm
      _ = List.ofFn tuple := by
        rw [hprinted]
        exact hrowPrefix
  subst chosen
  let f := originalSplitMarginal P L base hcount
  let hf := originalSplitMarginal_realizable
    P L base hcount
  let selected := registry.register P L hfinite
    f hf tuple hchosen
  have hselected :
      (publicAdaptiveTerminalResolvedQueryProgram
        P L default).run
          ((((base, ((markers, rows),
              List.ofFn tuple)), cache),
            registry.rows.map List.ofFn),
            (adaptiveMarginalPrefixTypeQueryProgram
              P L default operation scalar).run
                (((base, ((markers, rows),
                    List.ofFn tuple)), cache),
                  registry.rows.map List.ofFn)) =
        (selected.1.rows.map List.ofFn,
          ((insertPhysicalTypeProgram d).run
            (((List.ofFn tuple).length,
              [selected.2]), cache),
            [selected.2])) := by
    rw [publicAdaptiveTerminalResolvedQueryProgram_miss
      P L default
        (((base, ((markers, rows),
            List.ofFn tuple)), cache),
          registry.rows.map List.ofFn)
        ((adaptiveMarginalPrefixTypeQueryProgram
          P L default operation scalar).run
            (((base, ((markers, rows),
                List.ofFn tuple)), cache),
              registry.rows.map List.ofFn)) hmiss]
    rw [publicAdaptiveTerminalCacheMissProgram_run,
      hquery, boundedLabelProgram_of_fin]
    rfl
  refine ⟨selected.1, ?_⟩
  dsimp only
  rw [hselected]
  exact ⟨rfl,
    registry.rows_prefix_register P L hfinite f hf
      tuple hchosen,
    adaptiveTerminalType_exact P L hfinite f hf
      registry tuple hchosen⟩

end SymPlGH.Problem.CaiChen
