module

public import SymPlGH.Problem.Swept.SweptMeasuredBodyIncidenceRows
public import SymPlGH.Problem.Qrim.QrimPlacedVisits
public import PlanarHom.ListContextFilterMachines
public import PlanarHom.PlanarityLREventMachines

/-!
# Number only the row components of the original paid graph

The common component scan uses the original marked return occurrences.
A component's first actual vertex supplies its root. Column components
are omitted from this scan but keep all their original graph sites.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom PlanarHom.MultiGraph
open SymPlGH.Complexity.Structured (Program)
open scoped Classical

abbrev N_qrimNumberedRows := BitEncoding.nat
abbrev B_qrimNumberedRows := BitEncoding.bool
abbrev P_qrimNumberedRows := N_qrimNumberedRows.list
abbrev qrimNumberedRowInputBits := markedBodyIncidenceCode.prod B_qrimNumberedRows.list

def numberedQrimRowParts (input : MarkedBodyIncidence × List Bool) : List (List ℕ) :=
  (GraphComponentCode.parts (numberedBodyIncidenceCode (selectMarkedBodyIncidence input.1))).filter
    (fun part => !(input.2.getD (part.headD 0) false))

/-- This reads each root's original site mark using the same
bounded component partition, including singleton row components. -/
theorem fp_numberedQrimRowParts :
    FP qrimNumberedRowInputBits P_qrimNumberedRows.list numberedQrimRowParts := by
  let marked := fp_fst markedBodyIncidenceCode B_qrimNumberedRows.list
  let parts := marked.comp
    (fp_selectMarkedBodyIncidence.comp (fp_numberedBodyIncidenceCode.comp GraphComponentMachines.fp_parts))
  let sides := fp_snd markedBodyIncidenceCode B_qrimNumberedRows.list
  let head := (fp_snd B_qrimNumberedRows.list P_qrimNumberedRows).comp (ListDecompositionMachines.fp_headD N_qrimNumberedRows 0)
  let args := (fp_fst B_qrimNumberedRows.list P_qrimNumberedRows).pair (head.pair (fp_const (B_qrimNumberedRows.list.prod P_qrimNumberedRows) B_qrimNumberedRows false))
  let side := args.comp (DynamicListIndexMachines.fp_getDWithDefault B_qrimNumberedRows false)
  let row := side.comp (ArithmeticCircuitPrimitives.fp_bool_unary B_qrimNumberedRows Bool.not)
  exact (sides.pair parts).comp (ListContextFilterMachines.fp_filterWithContext B_qrimNumberedRows.list P_qrimNumberedRows _ row)

def numberedQrimRowPartsProgram :
    Program (MarkedBodyIncidence × List Bool) (List (List ℕ))
      qrimNumberedRowInputBits.toFinEncoding P_qrimNumberedRows.list.toFinEncoding :=
  fp_numberedQrimRowParts.toLocalProgram P_qrimNumberedRows.list.toFinEncoding (fun _ => rfl)

theorem numberedQrimRowPartsProgram_run (input : MarkedBodyIncidence × List Bool) :
    numberedQrimRowPartsProgram.run input = numberedQrimRowParts input := rfl

variable {V E : Type} {G : MultiGraph V E} {n : ℕ}

def numberedQrimReturnMarks (site : V ≃ Fin n) (edges : List E) (returns : Finset E) :
    MarkedBodyIncidence :=
  (n,edges.map (fun e => (decide (e ∈ returns),(site (G.src e)).val,(site (G.dst e)).val)))

theorem numberedQrimReturnMarks_selected (site : V ≃ Fin n) (edges : List E) (returns : Finset E) :
    selectMarkedBodyIncidence (numberedQrimReturnMarks (G := G) site edges returns) =
      G.selectedBodyIncidence site (edges.filter fun e => decide (e ∈ returns)) := by
  unfold selectMarkedBodyIncidence numberedQrimReturnMarks MultiGraph.selectedBodyIncidence
  congr 1
  induction edges with
  | nil => rfl
  | cons e es ih =>
    by_cases used : e ∈ returns <;> simp [used,ih]

private theorem qrimPart_head_mem (part : List ℕ) (nonempty : part ≠ []) : part.headD 0 ∈ part := by
  cases part with
  | nil => exact (nonempty rfl).elim
  | cons first rest => exact List.mem_cons_self ..

theorem numberedQrimReturnMarks_reach (site : V ≃ Fin n) (edges : List E) (returns : Finset E)
    (complete : ∀ e ∈ returns, e ∈ edges) (u v : V) :
    let raw := numberedBodyIncidenceCode (selectMarkedBodyIncidence (numberedQrimReturnMarks (G := G) site edges returns))
    GraphComponentCode.Reach raw.edges (site u).val (site v).val ↔ G.componentSetoid returns u v := by
  intro raw
  dsimp only [raw]
  rw [numberedQrimReturnMarks_selected]
  refine (G.selectedBodyIncidence_reach_iff site _ u v).trans ?_
  have exactly : {e | e ∈ edges.filter (fun e => decide (e ∈ returns))} = (returns : Set E) := by
    ext e
    exact ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2,
      fun h => List.mem_filter.mpr ⟨complete e h,decide_eq_true h⟩⟩
  rw [exactly]
  rfl

/-- Read the emitted part at its actual original root. It contains
exactly that root's original return component and is on the row shore. -/
theorem numberedQrimRowParts_at (site : V ≃ Fin n) (edges : List E) (returns : Finset E)
    (complete : ∀ e ∈ returns, e ∈ edges) (sides : List Bool) (column : V → Bool)
    (labels : ∀ v, sides.getD (site v).val false = column v)
    (part : List ℕ)
    (printed : part ∈ numberedQrimRowPartsProgram.run (numberedQrimReturnMarks (G := G) site edges returns,sides)) :
    ∃ root : V, (site root).val = part.headD 0 ∧ column root = false ∧
      ∀ v, (site v).val ∈ part ↔ G.componentSetoid returns root v := by
  let code := numberedBodyIncidenceCode (selectMarkedBodyIncidence (numberedQrimReturnMarks (G := G) site edges returns))
  rw [numberedQrimRowPartsProgram_run] at printed
  obtain ⟨inParts,kept⟩ := List.mem_filter.mp printed
  have atHead := qrimPart_head_mem part (GraphComponentCode.parts_nonempty code part inParts)
  have bound : part.headD 0 < n := GraphComponentCode.part_vertex_lt code part inParts _ atHead
  let root := site.symm ⟨part.headD 0,bound⟩
  have numeric : (site root).val = part.headD 0 := congrArg Fin.val (site.apply_symm_apply _)
  have on_row : column root = false := by
    rw [← labels root,numeric]
    change (!sides.getD (part.headD 0) false) = true at kept
    exact Bool.eq_false_of_not_eq_true
      (fun same => Bool.false_ne_true ((congrArg Bool.not same).symm.trans kept))
  refine ⟨root,numeric,on_row,fun v => ?_⟩
  have reaches := numberedQrimReturnMarks_reach (G := G) site edges returns complete root v
  have valid : code.Valid 1 0 := by
    dsimp only [code]
    rw [numberedQrimReturnMarks_selected]
    exact G.selectedBodyIncidence_valid site _
  constructor
  · intro here
    exact reaches.mp (GraphComponentCode.together_reach code ⟨part,inParts,numeric.symm ▸ atHead,here⟩)
  · intro there
    obtain ⟨same,present,seesRoot,seesV⟩ :=
      GraphComponentCode.reach_together code valid (site root).isLt (reaches.mpr there)
    have agrees := GraphComponentCode.part_eq_of_common code same part present inParts
      (site root).val seesRoot (numeric.symm ▸ atHead)
    rwa [agrees] at seesV

/-- No row component, including one with no return edge, is
missed by the counted initial partition. -/
theorem numberedQrimRowParts_covers (site : V ≃ Fin n) (edges : List E) (returns : Finset E)
    (complete : ∀ e ∈ returns, e ∈ edges) (sides : List Bool) (column : V → Bool)
    (labels : ∀ v, sides.getD (site v).val false = column v)
    (sameShore : ∀ e ∈ returns, column (G.src e) = false ∧ column (G.dst e) = false)
    (v : V) (row : column v = false) :
    ∃ part ∈ numberedQrimRowPartsProgram.run (numberedQrimReturnMarks (G := G) site edges returns,sides),
      (site v).val ∈ part := by
  let code := numberedBodyIncidenceCode (selectMarkedBodyIncidence (numberedQrimReturnMarks (G := G) site edges returns))
  obtain ⟨part,found,here⟩ := GraphComponentCode.vertex_mem_part code (site v).val (site v).isLt
  have atHead := qrimPart_head_mem part (GraphComponentCode.parts_nonempty code part found)
  have bound : part.headD 0 < n := GraphComponentCode.part_vertex_lt code part found _ atHead
  let root := site.symm ⟨part.headD 0,bound⟩
  have numeric : (site root).val = part.headD 0 := congrArg Fin.val (site.apply_symm_apply _)
  have old := (numberedQrimReturnMarks_reach site edges returns complete root v).mp
    (GraphComponentCode.together_reach code ⟨part,found,numeric.symm ▸ atHead,here⟩)
  have const : G.EdgeConstant returns column := fun e used => (sameShore e used).1.trans (sameShore e used).2.symm
  have on_row : sides.getD (part.headD 0) false = false := by
    rw [← numeric,labels root,G.edgeConstant_respects returns column const old,row]
  refine ⟨part,?_,here⟩
  rw [numberedQrimRowPartsProgram_run]
  refine List.mem_filter.mpr ⟨found,?_⟩
  change !sides.getD (part.headD 0) false = true
  exact congrArg Bool.not on_row

end SymPlGH.TwoSorted
