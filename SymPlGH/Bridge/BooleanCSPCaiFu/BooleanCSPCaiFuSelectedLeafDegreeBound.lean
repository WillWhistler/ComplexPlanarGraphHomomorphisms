module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryLeafPaidSource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFixedDegreeDirectCopy

/-!
# Fixed degree growth under selected unary leaves

The paid selected-leaf surgery schedules each old incidence edge at
most once. Hence one pass at most doubles the degree of every left
variable row. This bound is independent of the number of constraints
and applies even when a binary constraint repeats a variable.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

/-- The forward source changes only right labels; it preserves every
left variable row and its ordered ports. -/
@[simp] theorem caiFuForwardIncidenceSource_left
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    (caiFuForwardIncidenceSource P input).val.left =
      input.val.2.left := rfl

/-- The number of leaves placed after one old edge is its multiplicity
in the selected-site list. -/
theorem caiFuCor76PowerLeavesAt_length_eq_count
    (base : RawCode)
    (sites : List (Fin base.edgeCount))
    (edge : Fin base.edgeCount) :
    (caiFuCor76PowerLeavesAt base sites edge).length =
      sites.count edge := by
  have hsites : (List.finRange sites.length).map
      (fun i => sites[i.val]) = sites := by
    simp [List.finRange, List.map_ofFn, Function.comp_def]
  simp only [caiFuCor76PowerLeavesAt, List.length_map]
  rw [← List.countP_eq_length_filter]
  rw [List.countP_reverse]
  calc
    _ = List.countP (fun x => x == edge)
          ((List.finRange sites.length).map
            (fun i => sites[i.val])) := by
          rw [List.countP_map]
          rfl
    _ = sites.count edge := by
          rw [hsites]
          rfl

private theorem selectedLeafRow_length_le_double_aux
    (base : RawCode)
    (sites : List (Fin base.edgeCount))
    (hnodup : sites.Nodup)
    (ports : List (Fin base.edgeCount)) :
    (ports.flatMap fun edge =>
      caiFuCor76PowerOldEdge base sites.length edge ::
        caiFuCor76PowerLeavesAt base sites edge).length ≤
      2 * ports.length := by
  induction ports with
  | nil => simp
  | cons edge rest ih =>
      have hone :
          (caiFuCor76PowerLeavesAt base sites edge).length ≤ 1 := by
        rw [caiFuCor76PowerLeavesAt_length_eq_count]
        exact List.nodup_iff_count_le_one.mp hnodup edge
      simp only [List.flatMap_cons, List.length_append,
        List.length_cons, List.length_cons]
      omega

/-- Uniform left-degree bounds survive one selected-leaf pass after
doubling the fixed bound. -/
theorem caiFuMixedSelectedLeafCode_leftDegree_le
    (code : RawInstance) (base : RawCode)
    (selectedLabel bound : ℕ)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hbase : ∀ row ∈ base.left, row.ports.length ≤ bound) :
    ∀ row ∈ (caiFuMixedSelectedLeafCode code base
      selectedLabel).left,
      row.ports.length ≤ 2 * bound := by
  let sites := caiFuMixedSelectedLeafSites code base selectedLabel
  have hnodup := caiFuMixedSelectedLeafSites_nodup
    code base selectedLabel hright
  intro row hrow
  change row ∈ base.left.map
    (caiFuCor76PowerLeafLeftRow base sites) at hrow
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
  have hlength := selectedLeafRow_length_le_double_aux
    base sites hnodup old.ports
  have hbound := hbase old hold
  dsimp [caiFuCor76PowerLeafLeftRow] at hlength ⊢
  omega

/-- A complete planar incidence source with a fixed upper bound on
each literal left variable-row degree. -/
abbrev CaiFuLeftDegreeSource
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (bound : ℕ) :=
  { input : FixedLanguageRawPlanarIncidenceSource P language //
    ∀ row ∈ input.val.2.left, row.ports.length ≤ bound }

/-- The bit encoding of `CaiFuLeftDegreeSource P language bound`. -/
noncomputable def caiFuLeftDegreeSourceBitEncoding
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (bound : ℕ) :
    SymPlGH.BitEncoding
      (CaiFuLeftDegreeSource P language bound) :=
  SymPlGH.BitEncoding.restrict
    (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
    (fun input => ∀ row ∈ input.val.2.left,
      row.ports.length ≤ bound)

/-- The paid selected-leaf source printer preserves a
uniform degree bound with at most a factor of two. This is an
identity-byte input restriction and a certified output restriction,
so its standard TM2 cost is inherited from the source printer. -/
noncomputable def caiFuBinarySelectedLeafDegreeProgram
    (P : Presentation 2)
    (sourceLanguage targetLanguage : WeightedLanguage P.K 2)
    (selectedLabel newLabel bound : ℕ)
    (hwell : ∀ input : FixedLanguageRawPlanarIncidenceSource
      P sourceLanguage,
      (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
        input.val.1).WellFormed targetLanguage.toIndexedArityFamily) :
    Program
      (CaiFuLeftDegreeSource P sourceLanguage bound)
      (CaiFuLeftDegreeSource P targetLanguage (2 * bound))
      (caiFuLeftDegreeSourceBitEncoding
        P sourceLanguage bound)
      (caiFuLeftDegreeSourceBitEncoding
        P targetLanguage (2 * bound)) := by
  let erase := Program.eraseSubtype
    (fixedLanguageRawPlanarIncidenceSourceBitEncoding
      P sourceLanguage)
    (fun input => ∀ row ∈ input.val.2.left,
      row.ports.length ≤ bound)
  let printed := (caiFuBinarySelectedLeafPlanarSourceProgram
    P sourceLanguage targetLanguage selectedLabel newLabel hwell).comp erase
  exact printed.certifyOutput (by
    intro input
    have hright := (input.val.incidence_counts
      P sourceLanguage).2
    have hdegree := caiFuMixedSelectedLeafCode_leftDegree_le
      input.val.val.1 input.val.val.2 selectedLabel bound
      hright input.property
    have hprinted : (printed.run input).val =
        (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
            input.val.val.1,
          caiFuMixedSelectedLeafCode input.val.val.1
            input.val.val.2 selectedLabel) := by
      simp [printed, erase]
    change ∀ row ∈ (printed.run input).val.2.left,
      row.ports.length ≤ 2 * bound
    rw [hprinted]
    exact hdegree)

/-- The selected leaf degree program computes the selected leaf source. -/
@[simp] theorem caiFuBinarySelectedLeafDegreeProgram_run_val
    (P : Presentation 2)
    (sourceLanguage targetLanguage : WeightedLanguage P.K 2)
    (selectedLabel newLabel bound : ℕ)
    (hwell : ∀ input : FixedLanguageRawPlanarIncidenceSource
      P sourceLanguage,
      (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
        input.val.1).WellFormed targetLanguage.toIndexedArityFamily)
    (input : CaiFuLeftDegreeSource P sourceLanguage bound) :
    ((caiFuBinarySelectedLeafDegreeProgram P
      sourceLanguage targetLanguage selectedLabel newLabel bound
      hwell).run input).val =
        (caiFuBinarySelectedLeafPlanarSourceProgram P
          sourceLanguage targetLanguage selectedLabel newLabel
          hwell).run input.val := rfl

/-- Raising a fixed degree bound is an identity-byte standard-TM2
cast on the same complete planar incidence source. -/
noncomputable def caiFuLeftDegreeWidenProgram
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {small large : ℕ} (hle : small ≤ large) :
    Program
      (CaiFuLeftDegreeSource P language small)
      (CaiFuLeftDegreeSource P language large)
      (caiFuLeftDegreeSourceBitEncoding P language small)
      (caiFuLeftDegreeSourceBitEncoding P language large) := by
  let erase := Program.eraseSubtype
    (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
    (fun input => ∀ row ∈ input.val.2.left,
      row.ports.length ≤ small)
  exact erase.certifyOutput (by
    intro input row hrow
    exact (input.property row hrow).trans hle)

/-- Widening the left-degree bound keeps the underlying instance. -/
@[simp] theorem caiFuLeftDegreeWidenProgram_run_val
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {small large : ℕ} (hle : small ≤ large)
    (input : CaiFuLeftDegreeSource P language small) :
    ((caiFuLeftDegreeWidenProgram P language hle).run input).val =
      input.val := rfl

/-- A uniform bound on literal variable rows supplies the exact
fixed-degree condition consumed by the direct-copy query. -/
def CaiFuLeftDegreeSource.toFixedDegree
    (P : Presentation 2) (bound : ℕ)
    (input : CaiFuLeftDegreeSource P
      (languageOfList P.palette.right) bound) :
    CaiFuFixedDegreeIncidenceSource P bound := by
  refine ⟨input.val, ?_⟩
  intro row hrow
  rw [caiFuForwardIncidenceSource_left] at hrow
  have h := input.property row hrow
  exact lt_of_le_of_lt h (by omega)

/-- The passage from the degree-bound printer output to the
fixed-copy compiler's source type changes no encoded bytes and has
a standard TM2 implementation. -/
noncomputable def caiFuLeftDegreeToFixedDegreeProgram
    (P : Presentation 2) (bound : ℕ) :
    Program
      (CaiFuLeftDegreeSource P
        (languageOfList P.palette.right) bound)
      (CaiFuFixedDegreeIncidenceSource P bound)
      (caiFuLeftDegreeSourceBitEncoding P
        (languageOfList P.palette.right) bound)
      (caiFuFixedDegreeIncidenceSourceBitEncoding P bound) := by
  let erase := Program.eraseSubtype
    (fixedLanguageRawPlanarIncidenceSourceBitEncoding
      P (languageOfList P.palette.right))
    (fun input => ∀ row ∈ input.val.2.left,
      row.ports.length ≤ bound)
  exact erase.certifyOutput (by
    intro input
    exact (CaiFuLeftDegreeSource.toFixedDegree
      P bound input).property)

end SymPlGH.Bridge
