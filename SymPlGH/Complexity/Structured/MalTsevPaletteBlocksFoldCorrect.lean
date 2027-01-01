module

public import SymPlGH.Complexity.Structured.MalTsevPaletteBlocksFoldProgram

/-!
# Correctness of fixed-palette grouped constraint insertion

Each palette position has a fixed arity and one physically framed
block of constraints. Within a block, every support table is
certified preserved by the supplied Mal'tsev operation. The
compile-time finite sequence of source-paid folds then constructs a
frame for their full conjunction. Grouping the raw instance into
palette blocks is a separate input-encoding adapter.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

/-- Relation defined by all physically listed palette blocks. -/
def MalTsevPaletteConjunction
    {d n : ℕ} (default : Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (blocks : List
      (List (List ℕ × List (List (Fin d)))))
    (tuple : Fin n → Fin d) : Prop :=
  relation tuple ∧
    ∀ block ∈ blocks,
      ∀ entry ∈ block,
        MalTsevConstraintSatisfied default entry tuple

/-- The palette conjunction with `block :: rest` is the conjunction with `rest` of the relation
    restricted by `block`. -/
theorem malTsevPaletteConjunction_cons
    {d n : ℕ} (default : Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (block : List (List ℕ × List (List (Fin d))))
    (rest : List
      (List (List ℕ × List (List (Fin d))))) :
    MalTsevPaletteConjunction default relation
      (block :: rest) =
    MalTsevPaletteConjunction default
      (MalTsevConstraintConjunction default
        relation block) rest := by
  funext tuple
  simp [MalTsevPaletteConjunction,
    MalTsevConstraintConjunction, and_assoc]

/-- Every table in the block at a fixed palette position has that
position's arity, valid variable indices, and a preserved support. -/
def MalTsevPaletteBlocksSpec
    {d : ℕ} (n : ℕ) (_default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arities : List ℕ)
    (blocks : List
      (List (List ℕ × List (List (Fin d))))) : Prop :=
  blocks.length = arities.length ∧
    ∀ pair ∈ arities.zip blocks,
      ∀ entry ∈ pair.2,
        entry.1.length = pair.1 ∧
        (∀ index ∈ entry.1, index < n) ∧
        SymPlGH.PreservesRelation operation
          (fun key : Fin pair.1 → Fin d =>
            List.ofFn key ∈ entry.2)

/-- Under the palette specification, the operation preserves the support relation of every
    constraint. -/
theorem MalTsevPaletteBlocksSpec.support_preserves
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arities : List ℕ)
    (blocks : List
      (List (List ℕ × List (List (Fin d)))))
    (hspec : MalTsevPaletteBlocksSpec n default
      operation arities blocks) :
    ∀ block ∈ blocks, ∀ entry ∈ block,
      SymPlGH.PreservesRelation operation
        (MalTsevConstraintSatisfied (n := n)
          default entry) := by
  induction arities generalizing blocks with
  | nil =>
      have hblocks : blocks = [] :=
        List.length_eq_zero_iff.mp
          (by simpa using hspec.1)
      subst blocks
      simp
  | cons arity rest ih =>
      cases blocks with
      | nil => simp
      | cons block tail =>
          intro selected hselected entry hentry
          rcases List.mem_cons.mp hselected with
            hfirst | htail
          · subst selected
            obtain ⟨hlen, hvalid, hallowed⟩ :=
              hspec.2 (arity, block)
                (by simp) entry hentry
            exact
              malTsevConstraintSatisfied_preserves
                default operation entry.1 hlen
                  hvalid entry.2 hallowed
          · have htailSpec : MalTsevPaletteBlocksSpec
                n default operation rest tail := by
              refine ⟨?_, ?_⟩
              · simpa [MalTsevPaletteBlocksSpec]
                  using hspec.1
              · intro pair hpair candidate hcand
                exact hspec.2 pair
                  (by simp [hpair]) candidate hcand
            exact ih tail htailSpec selected htail
              entry hentry

/-- If the relation is preserved and the blocks meet their specification, the conjunction of the
    relation with all palette constraints is preserved. -/
theorem malTsevPaletteConjunction_preserves
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (arities : List ℕ)
    (blocks : List
      (List (List ℕ × List (List (Fin d)))))
    (hspec : MalTsevPaletteBlocksSpec n default
      operation arities blocks) :
    SymPlGH.PreservesRelation operation
      (MalTsevPaletteConjunction default relation
        blocks) := by
  have hsupport :=
    MalTsevPaletteBlocksSpec.support_preserves
      default operation arities blocks hspec
  intro first second third hfirst hsecond hthird
  refine ⟨hpreserves first second third
    hfirst.1 hsecond.1 hthird.1, ?_⟩
  intro block hblock entry hentry
  exact (hsupport block hblock entry hentry)
    first second third
    (hfirst.2 block hblock entry hentry)
    (hsecond.2 block hblock entry hentry)
    (hthird.2 block hblock entry hentry)

/-- A compile-time finite palette sequence preserves the frame
invariant over all physically grouped constraints. -/
theorem malTsevPaletteBlocksFoldProgram_isFrame
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (hn : 0 < n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (arities : List ℕ)
    (blocks : List
      (List (List ℕ × List (List (Fin d)))))
    (hspec : MalTsevPaletteBlocksSpec n default
      operation arities blocks) :
    MalTsevFrame
      (MalTsevPaletteConjunction default relation
        blocks)
      (fun tuple => List.ofFn tuple ∈
        ((malTsevPaletteBlocksFoldProgram d
          default operation arities).run
            ((markers, rows), blocks)).2) := by
  induction arities generalizing relation rows blocks with
  | nil =>
      have hblocks : blocks = [] :=
        List.length_eq_zero_iff.mp
          (by simpa using hspec.1)
      subst blocks
      have hrelation :
          MalTsevPaletteConjunction default relation
            [] = relation := by
        funext tuple
        simp [MalTsevPaletteConjunction]
      rw [hrelation]
      simpa [malTsevPaletteBlocksFoldProgram]
        using hframe
  | cons arity rest ih =>
      cases blocks with
      | nil => simp [MalTsevPaletteBlocksSpec]
          at hspec
      | cons block tail =>
          have hlength : tail.length = rest.length := by
            simpa [MalTsevPaletteBlocksSpec]
              using hspec.1
          have hhead : ∀ entry ∈ block,
              entry.1.length = arity ∧
              (∀ index ∈ entry.1,
                index < n) ∧
              SymPlGH.PreservesRelation operation
                (fun key : Fin arity → Fin d =>
                  List.ofFn key ∈ entry.2) := by
            intro entry hentry
            exact hspec.2 (arity, block)
              (by simp) entry hentry
          have htailSpec : MalTsevPaletteBlocksSpec
              n default operation rest tail := by
            refine ⟨hlength, ?_⟩
            intro pair hpair entry hentry
            exact hspec.2 pair
              (by simp [hpair]) entry hentry
          let updated : (Fin n → Fin d) → Prop :=
            MalTsevConstraintConjunction default
              relation block
          have hupdatedPreserves :
              SymPlGH.PreservesRelation
                operation updated :=
            malTsevConstraintConjunction_preserves
              default operation relation hpreserves
              block (by
                intro entry hentry
                obtain ⟨hentryArity, hvalid,
                  hsupport⟩ := hhead entry hentry
                exact
                  malTsevConstraintSatisfied_preserves
                    default operation entry.1
                      hentryArity hvalid entry.2
                        hsupport)
          let next :=
            (malTsevConstraintFoldProgram d arity
              default operation).run
                ((markers, rows), block)
          have hnextMarkers : next.1 = markers :=
            malTsevConstraintFoldProgram_markers
              arity default operation markers rows
                block
          have hnextRows : ∀ row ∈ next.2,
              row.length = n := by
            intro row hrow
            exact malTsevConstraintFoldProgram_row_length
              default operation arity markers hlen
                rows hrows block row hrow
          have hnextFrame : MalTsevFrame updated
              (fun tuple => List.ofFn tuple ∈
                next.2) :=
            malTsevConstraintFoldProgram_isFrame_of_support
              default operation hmalTsev relation
                hpreserves markers hlen hn rows hrows
                hframe block hhead
          have hresult :=
            ih updated hupdatedPreserves
              next.2 hnextRows hnextFrame
              tail htailSpec
          rw [malTsevPaletteConjunction_cons
            default relation block tail]
          change MalTsevFrame
            (MalTsevPaletteConjunction default
              updated tail)
            (fun tuple => List.ofFn tuple ∈
              ((malTsevPaletteBlocksFoldProgram d
                default operation rest).run
                  (next, tail)).2)
          have hnextEq : next = (markers, next.2) := by
            apply Prod.ext
            · exact hnextMarkers
            · rfl
          rw [malTsevPaletteBlocksFoldProgram_run]
          rw [hnextEq]
          rw [malTsevPaletteBlocksFoldProgram_run]
            at hresult
          exact hresult

/-- The fixed-palette sequencer keeps full assignment rows even on
malformed block lists; only the marker length and initial row arity
are needed for this raw representation invariant. -/
theorem malTsevPaletteBlocksFoldProgram_row_length
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (arities : List ℕ)
    (blocks : List
      (List (List ℕ × List (List (Fin d)))))
    (row : List (Fin d))
    (hrow : row ∈
      ((malTsevPaletteBlocksFoldProgram d default
        operation arities).run
          ((markers, rows), blocks)).2) :
    row.length = n := by
  induction arities generalizing rows blocks with
  | nil => exact hrows row hrow
  | cons arity rest ih =>
      let first := blocks[0]?.getD []
      let next :=
        (malTsevConstraintFoldProgram d arity
          default operation).run
            ((markers, rows), first)
      have hnextRows : ∀ source ∈ next.2,
          source.length = n := by
        intro source hsource
        exact malTsevConstraintFoldProgram_row_length
          default operation arity markers hlen
            rows hrows first source hsource
      have hnextMarkers : next.1 = markers :=
        malTsevConstraintFoldProgram_markers
          arity default operation markers rows
            first
      have hnextEq : next = (markers, next.2) := by
        apply Prod.ext
        · exact hnextMarkers
        · rfl
      have htail : row ∈
          ((malTsevPaletteBlocksFoldProgram d
            default operation rest).run
              (next, blocks.drop 1)).2 := by
        simpa [malTsevPaletteBlocksFoldProgram,
          first, next] using hrow
      rw [hnextEq] at htail
      exact ih next.2 hnextRows
        (blocks.drop 1) htail

end SymPlGH.Complexity.Structured
