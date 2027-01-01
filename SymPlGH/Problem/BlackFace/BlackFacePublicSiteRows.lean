module

public import SymPlGH.Problem.Public.PublicComputedRowsProgram
public import SymPlGH.Problem.BlackFace.BlackFacePublicOccurrences
public import PlanarHom.LocalProductRecode
public import PlanarHom.LocalListRecode
public import SymPlGH.Complexity.Structured.FramedList

/-!
# Original public inverse rotation rows

Write one row for each original public vertex, including empty
rows for isolated vertices. The computed source reverses the
physical dart tag by convention. The writer restores that tag,
uses its old numeric address, and reverses each whole row to
follow inverse rotation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured
open PlanarCounting.Statement
open SymPlGH.Medial PlanarHom.PlanarityLRRealization PlanarHom.PlanarityLRConstraints
open PlanarHom.RadialPotts.Assembly

abbrev N_blackFacePublicSiteRows := natBitEncoding
abbrev B_blackFacePublicSiteRows := boolBitEncoding
abbrev Row_blackFacePublicSiteRows := listBitEncoding N_blackFacePublicSiteRows
abbrev Rows_blackFacePublicSiteRows := listBitEncoding Row_blackFacePublicSiteRows

def restoreDartNumber : Program (ℕ × Bool) ℕ (prodBitEncoding N_blackFacePublicSiteRows B_blackFacePublicSiteRows) N_blackFacePublicSiteRows := by
  let edge := projectFirst N_blackFacePublicSiteRows B_blackFacePublicSiteRows
  let reverseDirection := projectSecond N_blackFacePublicSiteRows B_blackFacePublicSiteRows
  let even := add.comp (edge.fanout edge)
  exact (selectByBool N_blackFacePublicSiteRows).comp (reverseDirection.fanout (even.fanout (twoMulAddOne.comp edge)))

@[simp] theorem restoreDartNumber_run (d : ℕ × Bool) :
    restoreDartNumber.run d = 2*d.1 + (!d.2).toNat := by
  rcases d with ⟨edge,b⟩
  cases b <;> simp [restoreDartNumber,Nat.two_mul, Nat.add_assoc]

open PlanarHom.Complexity in
theorem source_dart_number : FP PlanarHom.FisherCodeMachines.dartCode (BitEncoding.ofLocal N_blackFacePublicSiteRows)
    restoreDartNumber.run :=
  (PlanarHom.LocalProductRecode.fp_recode BitEncoding.nat BitEncoding.bool).comp
    (FP.ofLocalProgram restoreDartNumber)

open PlanarHom.Complexity PlanarHom.FisherCodeMachines in
def BlackFacePublicSiteRows.sourceRowsToLocal : Program PlanarHom.FisherContourOrder.Rows (List (List ℕ))
    rowsCode.toFinEncoding Rows_blackFacePublicSiteRows := by
  let localDart := BitEncoding.ofLocal N_blackFacePublicSiteRows
  have row := (PlanarHom.ListMapMachines.fp_map dartCode localDart _ source_dart_number).comp
    (PlanarHom.LocalListRecode.fp_recode localDart)
  let localRow := BitEncoding.ofLocal Row_blackFacePublicSiteRows
  have rows := (PlanarHom.ListMapMachines.fp_map dartCode.list localRow _ row).comp
    (PlanarHom.LocalListRecode.fp_recode localRow)
  exact rows.toLocalProgram Rows_blackFacePublicSiteRows (fun _ => rfl)
open BlackFacePublicSiteRows

/-- Write the original vertex order and the inverse cyclic orders
using only the public plane multigraph. -/
def publicSiteDartRowsProgram : Program PlaneGraphInput (List (List ℕ))
    SymPlGH.GHStatement.publicInputBits.toFinEncoding Rows_blackFacePublicSiteRows :=
  (mapFramedList (reverseFramedList N_blackFacePublicSiteRows)).comp
    (sourceRowsToLocal.comp SymPlGH.GHStatement.publicComputedRowsProgram)

abbrev BlackFacePublicSiteRows.mixed (input : PlaneGraphInput) := input.val.toPlanarHomMixedCode
abbrev BlackFacePublicSiteRows.valid (input : PlaneGraphInput) :=
  input.val.toPlanarHomMixedCode_valid (Classical.choose input.property)

/-- Typed darts of the original public site in inverse cyclic order. -/
def publicSiteDartRow (input : PlaneGraphInput) (v : Fin input.val.vertices) :
    List (Fin (publicBoundaryDiscMap input).dartCount) :=
  ((typedDirectRow (mixed input) (valid input) (decideAligned (mixed input)).2 v).reverse).map
    (dartIndexEquiv (mixed input).edges.length)

/-- The computed row is precisely the inverse order of the
original LR rotation's typed vertex row. -/
theorem publicSiteDartRowsProgram_exact (input : PlaneGraphInput) :
    publicSiteDartRowsProgram.run input =
      List.ofFn (fun v : Fin input.val.vertices => (publicSiteDartRow input v).map Fin.val) := by
  let g := mixed input
  let bits := (decideAligned g).2
  change ((PlanarHom.FisherContourOrder.computedRows g).map
    (List.map restoreDartNumber.run)).map List.reverse = _
  unfold PlanarHom.FisherContourOrder.computedRows
  simp only [List.map_map,Function.comp_def]
  rw [List.ofFn_eq_map,← List.map_coe_finRange_eq_range]
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro v _
  dsimp only [publicSiteDartRow]
  rw [← erase_typedDirectRow g (valid input) bits v,← List.map_reverse]
  rw [← List.map_reverse]
  simp only [List.map_map,Function.comp_def]
  let row := (typedDirectRow g (valid input) bits v).reverse
  let name : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length) →
      Fin (publicBoundaryDiscMap input).dartCount := dartIndexEquiv g.edges.length
  change List.map _ row = (row.map name).map Fin.val
  rw [List.map_map]
  apply List.map_congr_left
  intro dart _
  rcases dart with ⟨edge,direction⟩
  change restoreDartNumber.run (PlanarHom.PlanarityRotationCode.reverse (eraseDart (edge,direction))) =
    (dartIndexEquiv g.edges.length (edge,direction)).val
  rw [restoreDartNumber_run,dartIndexEquiv_val]
  cases direction <;> rfl

/-- Membership returns the literal original vertex of the dart. -/
theorem mem_publicSiteDartRow (input : PlaneGraphInput) (v : Fin input.val.vertices)
    (dart : Fin (publicBoundaryDiscMap input).dartCount) :
    dart ∈ publicSiteDartRow input v ↔ publicBoundaryDiscHost input dart = v := by
  let index := dartIndexEquiv (mixed input).edges.length
  rw [← index.apply_symm_apply dart]
  change index (index.symm dart) ∈
      ((typedDirectRow (mixed input) (valid input) (decideAligned (mixed input)).2 v).reverse).map index ↔
    publicBoundaryDiscHost input (index (index.symm dart)) = v
  rw [List.mem_map_of_injective index.injective,List.mem_reverse]
  refine (mem_typedDirectRow (mixed input) (valid input) (decideAligned (mixed input)).2 v (index.symm dart)).trans ?_
  change _ ↔ (((mixed input).toMultiGraph (valid input)).dartPair
    (index.symm (index (index.symm dart)))).1 = v
  rw [index.symm_apply_apply]

/-- A site dart row has no repetitions. -/
theorem publicSiteDartRow_nodup (input : PlaneGraphInput) (v : Fin input.val.vertices) :
    (publicSiteDartRow input v).Nodup := by
  unfold publicSiteDartRow
  apply List.Nodup.map (dartIndexEquiv (mixed input).edges.length).injective
  rw [List.nodup_reverse]
  exact typedDirectRow_nodup _ _ _ _

end SymPlGH.Record
