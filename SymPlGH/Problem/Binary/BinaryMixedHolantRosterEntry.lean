module

public import SymPlGH.Problem.Binary.BinaryMixedHolantHardTransport

/-!
# One fixed signature inside a mixed Boolean Holant roster

A fixed roster index is printed once for every vertex of a regular
source graph. The graph word and ordered edge incidences are unchanged.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact PlanarHom.Complexity

/-- A regular source using a selected roster signature, with the selected
numeric label printed at every vertex, including isolates. -/
def binaryMixedHolantRosterEntry
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (j : Fin roster.length)
    (input : RegularPlaneGraphInput (roster.get j).arity) :
    BinaryMixedHolantInput E roster := by
  let raw : BinaryMixedHolantRaw :=
    (input.val, List.replicate input.val.val.vertices j.val)
  refine ⟨raw, ?_⟩
  constructor
  · simp [raw]
  · intro vertex
    refine ⟨j, ?_, ?_⟩
    · simp [binaryMixedHolantLabel, raw, vertex.isLt]
    · simpa [raw] using input.property vertex

/-- The roster entry instance labels every vertex with the fixed roster index. -/
@[simp] theorem binaryMixedHolantRosterEntry_raw
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (j : Fin roster.length)
    (input : RegularPlaneGraphInput (roster.get j).arity) :
    (binaryMixedHolantRosterEntry E roster j input).val =
      (input.val, List.replicate input.val.val.vertices j.val) :=
  rfl

/-- The chosen witness for a vertex is forced by the literal numeric
label, even if several roster signatures have equal tables. -/
theorem binaryMixedHolantRosterEntry_signatureAt
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (j : Fin roster.length)
    (input : RegularPlaneGraphInput (roster.get j).arity)
    (vertex : Fin input.val.val.vertices) :
    binaryMixedHolantSignatureAt E roster
      (binaryMixedHolantRosterEntry E roster j input) vertex =
        roster.get j := by
  unfold binaryMixedHolantSignatureAt
  have hchosen := (Classical.choose_spec
    ((binaryMixedHolantRosterEntry E roster j input).property.2 vertex)).1
  have hj : Classical.choose
      ((binaryMixedHolantRosterEntry E roster j input).property.2 vertex) = j := by
    apply Fin.ext
    simpa [binaryMixedHolantLabel] using hchosen.symm
  rw [hj]

private theorem rosterSignatureTable_cast_congr
    {K : Type} [Field K] (s f : Statement.Signature K 2)
    (hs : s = f) {degree : ℕ}
    (sdegree : degree = s.arity) (fdegree : degree = f.arity)
    (bits : Fin degree → Fin 2) :
    s.table (fun port => bits (Fin.cast sdegree.symm port)) =
      f.table (fun port => bits (Fin.cast fdegree.symm port)) := by
  subst s
  rfl

/-- The selected roster entry has precisely the old regular Holant
value, with its complete ordered incidence ports. -/
theorem binaryMixedHolantRosterEntry_value
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (j : Fin roster.length)
    (input : RegularPlaneGraphInput (roster.get j).arity) :
    binaryMixedHolantValue E roster
      (binaryMixedHolantRosterEntry E roster j input) =
        regularBinarySignatureValue E (roster.get j) input := by
  classical
  unfold binaryMixedHolantValue regularBinarySignatureValue
    graphRegularBinarySignatureValue
  simp only [binaryMixedHolantRosterEntry_raw]
  congr 1
  · ext assignment
    simp only [Finset.mem_univ]
    exact ⟨fun _ => True.intro, fun _ =>
      @Finset.mem_univ
        (Fin input.val.val.edges.length → Fin 2)
        (@Pi.instFintype
          (Fin (binaryMixedHolantRosterEntry E roster j input).val.1.val.edges.length)
          (fun _ => Fin 2)
          (instDecidableEqFin _)
          (Fin.fintype _) (fun _ => Fin.fintype 2)) assignment⟩
  · funext assignment
    congr 1
    funext vertex
    exact rosterSignatureTable_cast_congr
      (binaryMixedHolantSignatureAt E roster
        (binaryMixedHolantRosterEntry E roster j input) vertex)
      (roster.get j)
      (binaryMixedHolantRosterEntry_signatureAt E roster j input vertex)
      (binaryMixedHolantSignatureAt_arity E roster
        (binaryMixedHolantRosterEntry E roster j input) vertex)
      (input.property vertex)
      (fun port => assignment (graphFactorEdgeAt
        (input.val.val.toGraph (Classical.choose input.val.property)) vertex port))

abbrev N_binaryMixedHolantRosterEntry := SymPlGH.natBitEncoding
abbrev BinaryMixedHolantRosterEntry.Labels := SymPlGH.listBitEncoding N_binaryMixedHolantRosterEntry
open BinaryMixedHolantRosterEntry

/-- Paid unary-header scan printing the selected fixed label once per
vertex. -/
noncomputable def binaryMixedHolantRosterLabelsProgram
    (rosterLength : ℕ) (j : Fin rosterLength) :
    Program PlaneGraphInput (List ℕ) ghBits Labels :=
  (mapFramedList (constant N_binaryMixedHolantRosterEntry N_binaryMixedHolantRosterEntry j.val)).comp
    binaryMixedHolantZeroLabelsProgram

/-- Running `binaryMixedHolantRosterLabelsProgram` on `input` returns `List.replicate
    input.val.vertices j.val`. -/
@[simp] theorem binaryMixedHolantRosterLabelsProgram_run
    (rosterLength : ℕ) (j : Fin rosterLength)
    (input : PlaneGraphInput) :
    (binaryMixedHolantRosterLabelsProgram rosterLength j).run input =
      List.replicate input.val.vertices j.val := by
  simp [binaryMixedHolantRosterLabelsProgram,
    binaryMixedHolantZeroLabelsProgram_run]

/-- Complete graph and fixed-label raw word printer. -/
noncomputable def binaryMixedHolantRosterRawProgram
    (rosterLength : ℕ) (j : Fin rosterLength) :
    Program PlaneGraphInput BinaryMixedHolantRaw
      ghBits binaryMixedHolantRawBits :=
  (Program.identity ghBits).fanout
    (binaryMixedHolantRosterLabelsProgram rosterLength j)

/-- Running `binaryMixedHolantRosterRawProgram` on `input` returns `(input, List.replicate
    input.val.vertices j.val)`. -/
@[simp] theorem binaryMixedHolantRosterRawProgram_run
    (rosterLength : ℕ) (j : Fin rosterLength)
    (input : PlaneGraphInput) :
    (binaryMixedHolantRosterRawProgram rosterLength j).run input =
      (input, List.replicate input.val.vertices j.val) := by
  simp [binaryMixedHolantRosterRawProgram]

/-- Certified paid embedding for a selected roster entry. -/
noncomputable def binaryMixedHolantRosterEntryProgram
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (j : Fin roster.length) :
    Program (RegularPlaneGraphInput (roster.get j).arity)
      (BinaryMixedHolantInput E roster)
      (regularPublicBits (roster.get j).arity)
      (binaryMixedHolantBits E roster) := by
  let raw := (binaryMixedHolantRosterRawProgram roster.length j).restrictInput
    (predicate := PublicRegular (roster.get j).arity)
  apply raw.certifyOutput
  intro input
  change BinaryMixedHolantValid E roster
    ((binaryMixedHolantRosterRawProgram roster.length j).run input.val)
  simpa only [binaryMixedHolantRosterRawProgram_run,
    binaryMixedHolantRosterEntry_raw] using
    (binaryMixedHolantRosterEntry E roster j input).property

/-- Running `binaryMixedHolantRosterEntryProgram` on `input` returns `binaryMixedHolantRosterEntry
    E roster j input`. -/
@[simp] theorem binaryMixedHolantRosterEntryProgram_run
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (j : Fin roster.length)
    (input : RegularPlaneGraphInput (roster.get j).arity) :
    (binaryMixedHolantRosterEntryProgram E roster j).run input =
      binaryMixedHolantRosterEntry E roster j input := by
  apply Subtype.ext
  change (binaryMixedHolantRosterRawProgram roster.length j).run input.val =
    (binaryMixedHolantRosterEntry E roster j input).val
  simp

/-- The paid selected-label word has the exact old regular contraction
value; the recovery algorithm is identity on the field answer. -/
theorem binaryMixedHolantRosterEntryProgram_value
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (j : Fin roster.length)
    (input : RegularPlaneGraphInput (roster.get j).arity) :
    binaryMixedHolantValue E roster
      ((binaryMixedHolantRosterEntryProgram E roster j).run input) =
        regularBinarySignatureValue E (roster.get j) input := by
  rw [binaryMixedHolantRosterEntryProgram_run,
    binaryMixedHolantRosterEntry_value]

/-- A regular hard signature at any fixed roster position gives one
literal mixed-roster query. -/
noncomputable def binaryMixedHolantRosterEntryFiniteQuery
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (j : Fin roster.length) :
    StructuredFiniteQuery
      (regularPublicBits (roster.get j).arity)
      (binaryMixedHolantBits E roster)
      (numberFieldEncoding E.planarHomBasis).toFinEncoding
      (numberFieldEncoding E.planarHomBasis).toFinEncoding
      (regularBinarySignatureValue E (roster.get j))
      (binaryMixedHolantValue E roster) := by
  let F := (numberFieldEncoding E.planarHomBasis).toFinEncoding
  let reduction : ProgramRecovery
      (regularPublicBits (roster.get j).arity)
      (binaryMixedHolantBits E roster) F F
      (regularBinarySignatureValue E (roster.get j))
      (binaryMixedHolantValue E roster) := {
    transformProgram := binaryMixedHolantRosterEntryProgram E roster j
    recoverProgram := projectSecond
      (regularPublicBits (roster.get j).arity) F
    correct := by
      intro input
      exact binaryMixedHolantRosterEntryProgram_value E roster j input
  }
  exact reduction.toStructuredFiniteQuery 0

/-- The roster entry finite query asks the single roster entry instance built from the input. -/
@[simp] theorem binaryMixedHolantRosterEntryFiniteQuery_queries
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (j : Fin roster.length)
    (input : RegularPlaneGraphInput (roster.get j).arity) :
    (binaryMixedHolantRosterEntryFiniteQuery E roster j).queries input =
      [binaryMixedHolantRosterEntry E roster j input] := by
  simp only [binaryMixedHolantRosterEntryFiniteQuery,
    ProgramRecovery.toStructuredFiniteQuery_queries, List.singleton_inj]
  exact binaryMixedHolantRosterEntryProgram_run E roster j input

end SymPlGH.GHStatement
