module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalStep
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalSearchMarkers
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeInitialState
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Uniform costed fold of adaptive physical stack steps

The public CSP code, suffix, and frame build an empty-registry root
state. A fixed-domain polynomial marker writer pays for the number
of controller actions. The capped threaded fold executes the
concrete source-carrying controller once per marker and is
polynomial-time on all encoded inputs. Its unary payload-size cap
remains explicit: exact number-field coordinate growth requires a
separate bit-cost proof before the cap can be generated from source.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev F_caiChenAdaptivePhysicalFold (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdaptivePhysicalFold (d : ℕ) := listBitEncoding (F_caiChenAdaptivePhysicalFold d)
abbrev Rows_caiChenAdaptivePhysicalFold (d : ℕ) := listBitEncoding (Row_caiChenAdaptivePhysicalFold d)
abbrev CaiChenAdaptivePhysicalFold.Frame (d : ℕ) :=
  prodBitEncoding (listBitEncoding unitBitEncoding) (Rows_caiChenAdaptivePhysicalFold d)
open CaiChenAdaptivePhysicalFold
noncomputable abbrev CaiChenAdaptivePhysicalFold.Registry {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
noncomputable abbrev Base_caiChenAdaptivePhysicalFold {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (checkedRawCSPBitEncoding L) natBitEncoding
noncomputable abbrev CaiChenAdaptivePhysicalFold.Static {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Base_caiChenAdaptivePhysicalFold P L) (Frame d)
noncomputable abbrev CaiChenAdaptivePhysicalFold.Full {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  publicAdaptivePhysicalFullStateEncoding P L
noncomputable abbrev Input_caiChenAdaptivePhysicalFold {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding unaryNatBitEncoding (Static P L)

/-- An exact empty-registry initial state, with the ordinary
source-built root frame when the supplied support frame is nonempty. -/
noncomputable def publicAdaptivePhysicalInitialStateProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program
      ((CheckedRawCSP L × ℕ) ×
        (List Unit × List (List (Fin d))))
      (PublicAdaptivePhysicalFullState P L)
      (Static P L) (Full P L) := by
  let In := Static P L
  let S := physicalTypeSearchStateEncoding d
  let G := Registry P
  let static : Program _ _ In In :=
    Program.identity In
  let ordinary : Program _
      (((CheckedRawCSP L × ℕ) ×
          (List Unit × List (List (Fin d)))) ×
        PhysicalTypeSearchState d)
      In (prodBitEncoding In S) :=
    physicalTypeInitialStateProgram (Base_caiChenAdaptivePhysicalFold P L) d
  let physical : Program _
      (PhysicalTypeSearchState d) In S :=
    (projectSecond In S).comp ordinary
  let emptyRegistry : Program _
      (List (List P.K)) In G :=
    constant In G []
  exact static.fanout
    (emptyRegistry.fanout physical)

/-- The initial state of the adaptive physical fold has an empty ray registry, a stack holding the
    root frame when there is at least one row (and empty otherwise), the empty type cache with one
    level per marker, and an empty last row. -/
@[simp] theorem publicAdaptivePhysicalInitialStateProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    (publicAdaptivePhysicalInitialStateProgram
      P L).run (base, (markers, rows)) =
      ((base, (markers, rows)),
        ([],
          (((if rows.head?.isSome then
              [physicalTypeRootFrame d] else []),
            emptyPhysicalTypeCache d markers.length),
            []))) := by
  simp [publicAdaptivePhysicalInitialStateProgram]

/-- One unit-marker client for the concrete adaptive physical step. -/
noncomputable def publicAdaptivePhysicalStepClientProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalFold d)) P.bitEncoding) :
    Program
      (PublicAdaptivePhysicalFullState P L × Unit)
      (PublicAdaptivePhysicalFullState P L)
      (prodBitEncoding (Full P L) unitBitEncoding)
      (Full P L) :=
  (publicAdaptivePhysicalStepProgram
    P L default operation scalar).comp
      (projectFirst (Full P L) unitBitEncoding)

/-- The step client ignores its marker and performs one adaptive physical stack step on the state. -/
@[simp] theorem publicAdaptivePhysicalStepClientProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalFold d)) P.bitEncoding)
    (state : PublicAdaptivePhysicalFullState P L)
    (marker : Unit) :
    (publicAdaptivePhysicalStepClientProgram
      P L default operation scalar).run
        (state, marker) =
      (publicAdaptivePhysicalStepProgram
        P L default operation scalar).run state := by
  rfl

/-- One uniform polynomial-time capped fold for every encoded
source and literal unary cap. The cap protects all-input runtime;
exactness on a given source requires that no actual prefix exceeds it. -/
noncomputable def publicAdaptivePhysicalCappedFoldProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalFold d)) P.bitEncoding)
    (reset : PublicAdaptivePhysicalFullState P L) :
    Program
      ((ℕ × PublicAdaptivePhysicalFullState P L) ×
        List Unit)
      (ℕ × PublicAdaptivePhysicalFullState P L)
      (inputEncoding
        (cappedThreadStateEncoding (Full P L))
        unitBitEncoding)
      (cappedThreadStateEncoding (Full P L)) :=
  cappedThreadFold (Full P L) unitBitEncoding
    (publicAdaptivePhysicalStepClientProgram
      P L default operation scalar) reset

/-- The public source and unary cap produce the exact initializer
and a source-paid fixed-domain number of physical action markers. -/
noncomputable def publicAdaptivePhysicalPreparedFoldProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalFold d)) P.bitEncoding)
    (reset : PublicAdaptivePhysicalFullState P L) :
    Program
      (ℕ × ((CheckedRawCSP L × ℕ) ×
        (List Unit × List (List (Fin d)))))
      (ℕ × PublicAdaptivePhysicalFullState P L)
      (Input_caiChenAdaptivePhysicalFold P L)
      (cappedThreadStateEncoding (Full P L)) := by
  let In := Input_caiChenAdaptivePhysicalFold P L
  let S := Static P L
  let H := Full P L
  let cap : Program _ ℕ In unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding S
  let source : Program _
      ((CheckedRawCSP L × ℕ) ×
        (List Unit × List (List (Fin d))))
      In S :=
    projectSecond unaryNatBitEncoding S
  let initial : Program _
      (PublicAdaptivePhysicalFullState P L)
      In H :=
    (publicAdaptivePhysicalInitialStateProgram
      P L).comp source
  let markers : Program _ (List Unit)
      In (listBitEncoding unitBitEncoding) :=
    (adaptivePhysicalSearchMarkersProgram
      (Base_caiChenAdaptivePhysicalFold P L) d).comp source
  let prepared : Program _
      ((ℕ × PublicAdaptivePhysicalFullState P L) ×
        List Unit)
      In (inputEncoding
        (cappedThreadStateEncoding H)
        unitBitEncoding) :=
    (cap.fanout initial).fanout markers
  exact (publicAdaptivePhysicalCappedFoldProgram
    P L default operation scalar reset).comp prepared

/-- The prepared machine's semantic input is the literal source
root and the polynomial action list. Its exact fold behavior is
proved separately under an explicit payload-size bound. -/
@[simp] theorem publicAdaptivePhysicalPreparedFoldProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalFold d)) P.bitEncoding)
    (reset : PublicAdaptivePhysicalFullState P L)
    (cap : ℕ)
    (source : (CheckedRawCSP L × ℕ) ×
      (List Unit × List (List (Fin d)))) :
    (publicAdaptivePhysicalPreparedFoldProgram
      P L default operation scalar reset).run
        (cap, source) =
      (publicAdaptivePhysicalCappedFoldProgram
        P L default operation scalar reset).run
          ((cap,
            (publicAdaptivePhysicalInitialStateProgram
              P L).run source),
            (adaptivePhysicalSearchMarkersProgram
              (Base_caiChenAdaptivePhysicalFold P L) d).run source) := by
  rfl

/-- A source-specific unary cap that contains every ordinary prefix
state makes the capped machine execute the concrete controller fold
exactly. The cap is the only numeric bit-size hypothesis; the machine
itself is costed for every cap and malformed source. -/
theorem publicAdaptivePhysicalPreparedFoldProgram_exact_of_prefixBound
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalFold d)) P.bitEncoding)
    (reset : PublicAdaptivePhysicalFullState P L)
    (cap : ℕ)
    (source : (CheckedRawCSP L × ℕ) ×
      (List Unit × List (List (Fin d))))
    (hprefix : ∀ consumed remaining,
      (adaptivePhysicalSearchMarkersProgram
        (Base_caiChenAdaptivePhysicalFold P L) d).run source =
          consumed ++ remaining →
      (Full P L).size
        (stateAfter
          (publicAdaptivePhysicalStepClientProgram
            P L default operation scalar).run
          ((publicAdaptivePhysicalInitialStateProgram
            P L).run source) consumed) ≤ cap) :
    (publicAdaptivePhysicalPreparedFoldProgram
      P L default operation scalar reset).run
        (cap, source) =
      (cap,
        foldWords
          (publicAdaptivePhysicalStepClientProgram
            P L default operation scalar).run
          ((publicAdaptivePhysicalInitialStateProgram
            P L).run source,
            (adaptivePhysicalSearchMarkersProgram
              (Base_caiChenAdaptivePhysicalFold P L) d).run source)) := by
  rw [publicAdaptivePhysicalPreparedFoldProgram_run]
  exact cappedThreadFold_run_of_prefixBound
    (Full P L) unitBitEncoding
      (publicAdaptivePhysicalStepClientProgram
        P L default operation scalar)
      reset _ cap _ hprefix

end SymPlGH.Problem.CaiChen
