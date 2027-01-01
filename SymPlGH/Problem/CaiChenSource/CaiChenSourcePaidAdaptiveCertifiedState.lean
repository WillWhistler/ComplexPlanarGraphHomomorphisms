module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveFold
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedFold

/-!
# Certified state for source-paid adaptive successor search

The runtime state uses the stored packet stack and its lower support
frame. Its semantic invariant is the exact adaptive
registry/cache/stack invariant at the marginal split determined by
that stack. The source packet remains a literal field of every
physical state.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Certification at one fixed runtime successor split. The second
field reuses the original-language semantic adaptive invariant on
the projected base, with no scalar Program stored in the state. -/
def IsCertifiedSourcePaidAdaptiveFoldState
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (default : Fin d)
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation) : Prop :=
  state.1 = (source, (markers, rows)) ∧
    IsCertifiedAdaptivePhysicalFoldState P L
      (source.val.1, source.val.2.length) hcount
      markers rows default operation
      (((source.val.1, source.val.2.length),
        (markers, rows)), state.2)

/-- The physical root from an actual lower frame starts with an
empty registry and the exact empty partial cache. -/
theorem sourcePaidAdaptiveInitialStateProgram_certified
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (markers : List Unit)
    (hlen : markers.length =
      sourcePaidSuccessorPrefixArity P L fallback operation
        source)
    (rows : List (List (Fin d)))
    (default : Fin d) :
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source hcount markers rows default
      ((sourcePaidAdaptiveInitialStateProgram P L fallback
        operation).run (source, (markers, rows))) := by
  rw [sourcePaidAdaptiveInitialStateProgram_run]
  refine ⟨rfl, ?_⟩
  have h := publicAdaptivePhysicalInitialStateProgram_certified
    P L (source.val.1, source.val.2.length) hcount markers
      hlen rows default operation
  simpa only [publicAdaptivePhysicalInitialStateProgram_run]
    using h

/-- The source-built packet supplies the marker equation required
for the root's semantic certification. -/
theorem builtSourcePaidAdaptiveInitialState_certified
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (source : BuiltSourcePaidSuccessorSource P L hfinite
      fallback operation hmalTsev) :
    let frame := (builtSourcePaidSuccessorFrameProgram P L hfinite
      fallback operation hmalTsev defaultRecord).run source
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source.val
      (builtSourcePaidSuccessorSource_count P L hfinite fallback
        operation hmalTsev source)
      frame.2.1 frame.2.2 default
      ((sourcePaidAdaptiveInitialStateProgram P L fallback
        operation).run frame) := by
  exact sourcePaidAdaptiveInitialStateProgram_certified P L
    fallback operation source.val
    (builtSourcePaidSuccessorSource_count P L hfinite fallback
      operation hmalTsev source) _
    (builtSourcePaidSuccessorFrameProgram_markers P L hfinite
      fallback operation hmalTsev defaultRecord source) _ default

/-- Every certified state over the packet-derived lower frame fits
the unary cap printed from the original checked CSP. -/
theorem IsCertifiedSourcePaidAdaptiveFoldState.size_le_cap
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (source : BuiltSourcePaidSuccessorSource P L hfinite
      fallback operation hmalTsev)
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (hcert : let frame :=
        (builtSourcePaidSuccessorFrameProgram P L hfinite
          fallback operation hmalTsev defaultRecord).run source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (builtSourcePaidSuccessorSource_count P L hfinite fallback
          operation hmalTsev source)
        frame.2.1 frame.2.2 default state) :
    (sourcePaidAdaptiveControllerStateEncoding P L fallback
      operation).size state ≤
      (sourcePaidAdaptiveCapProgram P L hfinite fallback
        operation hmalTsev).run source := by
  let frame := (builtSourcePaidSuccessorFrameProgram P L hfinite
    fallback operation hmalTsev defaultRecord).run source
  rcases state with
    ⟨static, ⟨printed, ⟨⟨stack, cache⟩, lastRow⟩⟩⟩
  rcases hcert with ⟨hstatic, hOld⟩
  obtain ⟨registry, hsearch, _, _, _, _, hlast⟩ := hOld.2
  obtain ⟨hprinted, hcache, hstack⟩ := hsearch
  simp only [Prod.fst, Prod.snd] at hstatic hprinted hcache hstack hlast
  subst static
  subst printed
  simpa only [frame, builtSourcePaidSuccessorFrameProgram_run,
    Prod.mk.eta] using
    sourcePaidAdaptiveBuiltState_size_le_capProgram P L
    certificate hfinite fallback operation hmalTsev hcommon
    defaultRecord source registry stack hstack cache hcache
    lastRow hlast

end SymPlGH.Problem.CaiChen
