module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeExchangedSiteSerialization
public import SymPlGH.Complexity.Structured.FramedListProofErasedForall

/-!
# The two native site bands from the public seeded graph

Original vertex order and the complete finite-palette mark words
are retained on each shore. The same program prints the local
circuit at arbitrary even degree and the isolated marked point.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeOrderedRailPiece SymPlGH.TwoSorted.NativeRailPiece SymPlGH.Record.CheckerboardSiteCoupon
open scoped Classical

variable {l r : ℕ} (P : Presentation l r)

abbrev BlackFaceSeededNativeSiteBands.Sites := listBitEncoding checkerboardSiteSocketControlBits
open BlackFaceSeededNativeSiteBands
abbrev BlackFaceSeededNativeSiteBands.Pairs := listBitEncoding checkerboardSocketPairBits
abbrev BlackFaceSeededNativeSiteBands.Suffix := prodBitEncoding Pairs (prodBitEncoding Pairs (listBitEncoding Pairs))
abbrev BlackFaceSeededNativeSiteBands.Native := listBitEncoding (templateOccurrenceBits P)

def BlackFaceSeededNativeSiteBands.rawRows (side : Bool) : Program (SeededCheckerboardInput P)
    (List CheckerboardSiteSocketControl) (seededCheckerboardInputBits P) Sites :=
  let sites := (projectFirst (prodBitEncoding Sites Sites) Suffix).comp (seededCheckerboardSocketRosterProgram P)
  if side then (projectSecond Sites Sites).comp sites else (projectFirst Sites Sites).comp sites

def printedRows (source : SeededCheckerboardInput P) :
    (side : Bool) → List (CheckerboardShoreSiteControl P side)
  | false => List.ofFn fun i : Fin source.source.graph.val.leftVertices =>
      ⟨(checkerboardShoreSiteSource source (.inl i)).val,(checkerboardShoreSiteSource source (.inl i)).property⟩
  | true => List.ofFn fun i : Fin source.source.graph.val.rightVertices =>
      ⟨(checkerboardShoreSiteSource source (.inr i)).val,(checkerboardShoreSiteSource source (.inr i)).property⟩

private theorem sourceWell (source : SeededCheckerboardInput P) :
    (publicBlockFaceMap source.source.graph).WellFormed := by
  let original := source.source.graph.toOrdinaryInput
  exact (original.val.computedMap_isPlanar (Classical.choose original.property)
    (Classical.choose_spec original.property)).1

theorem rawRows_exact (side : Bool) (source : SeededCheckerboardInput P) :
    (rawRows P side).run source = (printedRows P source side).map Subtype.val := by
  cases side <;>
    simp only [rawRows,Bool.false_eq_true,ite_false,ite_true,Program.comp_run,projectFirst_run,projectSecond_run] <;>
    rw [seededCheckerboardSocketRosterProgram_exact P source (sourceWell P source),printedRows,List.map_ofFn] <;>
    rfl

abbrev RowWell (side : Bool) (row : CheckerboardSiteSocketControl) : Prop :=
  ∀ i ∈ row.2, i < shoreMarkCount P side

def certifiedRows (side : Bool) : Program (SeededCheckerboardInput P)
    (List (CheckerboardShoreSiteControl P side)) (seededCheckerboardInputBits P)
    (listBitEncoding (checkerboardShoreSiteControlBits P side)) :=
  (proofErasedForallListProgram (RowWell P side) checkerboardSiteSocketControlBits).comp
    ((rawRows P side).certifyOutput (fun source row member => by
      rw [rawRows_exact] at member
      obtain ⟨row,_,rfl⟩ := List.mem_map.mp member
      exact row.property))

private theorem certifiedRows_exact (side : Bool) (source : SeededCheckerboardInput P) :
    (certifiedRows P side).run source = printedRows P source side := by
  apply (List.map_injective_iff.mpr Subtype.val_injective)
  simp only [certifiedRows,Program.comp_run,proofErasedForallListProgram_run,
    Program.certifyOutput_run_val,rawRows_exact]
  exact listSubtypeOfForall_map_val (RowWell P side) _ _

variable {P} {R : ResiduePalette P} {left_grade right_grade leftLeaf rightLeaf : R.PortCurrent}
    (left : CheckerboardSiteCouponMenu R false false left_grade leftLeaf)
    (right : CheckerboardSiteCouponMenu R true false right_grade rightLeaf)

/-- Compute both complete original site bands in polynomial time
from the public marked graph and its seeded checkerboard. -/
def seededCheckerboardNativeSiteBandsProgram :
    Program (SeededCheckerboardInput P) (List (TemplateOccurrence P) × List (TemplateOccurrence P))
      (seededCheckerboardInputBits P) (prodBitEncoding (Native P) (Native P)) :=
  ((mapFramedList (checkerboardShoreSiteTemplateProgram left)).comp (certifiedRows P false)).fanout
    ((mapFramedList (checkerboardShoreSiteTemplateProgram right)).comp (certifiedRows P true))

variable (source : SeededCheckerboardInput P)
    (well : (publicBlockFaceMap source.source.graph).WellFormed)
    (legal : R.Law source.source)
    (even : ∀ v : PublicExteriorSite source.source.graph,
      Even (v.elim source.source.graph.val.leftDegree source.source.graph.val.rightDegree))
    (perLeft : shoreComponent R false left_grade = -2)
    (perRight : shoreComponent R true right_grade = -2)

abbrev BlackFaceSeededNativeSiteBands.graph := source.source.graph
abbrev BlackFaceSeededNativeSiteBands.wire (v : PublicExteriorSite (graph source)) :=
  checkerboardNativeSocketWire (graph source) source.success source.seed (.inl v)
abbrev BlackFaceSeededNativeSiteBands.shared (v : PublicExteriorSite (graph source)) :=
  checkerboardNativeSharedAddress (graph source) source.success ∘ wire source v

/-- The same ordered pieces that the two executable bands
serialize at the original site names. -/
def checkerboardNumberedExchangedSiteFamily (v : PublicExteriorSite (graph source)) :
    NativeOrderedRailPiece R (CheckerboardSiteRailSlot (graph source) v)
      (checkerboardNativeWireShore (graph source) source.success ∘ wire source v) :=
  match v with
  | .inl i => checkerboardNumberedExchangedSite source well (.inl i) left perLeft legal (even (.inl i))
  | .inr i => checkerboardNumberedExchangedSite source well (.inr i) right perRight legal (even (.inr i))

abbrev BlackFaceSeededNativeSiteBands.family (v : PublicExteriorSite (graph source)) :=
  checkerboardNumberedExchangedSiteFamily left right source well legal even perLeft perRight v

/-- The emitted bands preserve every original marked coupon
and each of its literal checked socket addresses. -/
theorem seededCheckerboardNativeSiteBandsProgram_exact :
    (seededCheckerboardNativeSiteBandsProgram left right).run source =
      (List.ofFn fun i : Fin (graph source).val.leftVertices =>
        let G := family left right source well legal even perLeft perRight (.inl i)
        G.templateOccurrence G.order (shared source (.inl i)),
      List.ofFn fun i : Fin (graph source).val.rightVertices =>
        let G := family left right source well legal even perLeft perRight (.inr i)
        G.templateOccurrence G.order (shared source (.inr i))) := by
  simp only [seededCheckerboardNativeSiteBandsProgram,Program.fanout_run,Program.comp_run,mapFramedList_run,
    certifiedRows_exact,printedRows,List.map_ofFn,Function.comp_def]
  exact Prod.ext
    (congrArg List.ofFn (funext fun i => checkerboardShoreSiteTemplateProgram_exact
      source well (.inl i) left perLeft legal (even (.inl i))))
    (congrArg List.ofFn (funext fun i => checkerboardShoreSiteTemplateProgram_exact
      source well (.inr i) right perRight legal (even (.inr i))))

/-- Each program-produced site fits the native exchanged rotation,
including the vacuous contour of every isolated marked vertex. -/
theorem checkerboardNumberedExchangedSiteFamily_order_next (v : PublicExteriorSite (graph source)) :
    let G := family left right source well legal even perLeft perRight v
    ∀ i : Fin G.width,
      checkerboardNativeSocketDart (graph source) source.success source.seed (.inl v) (G.order (finRotate G.width i)) =
        checkerboardNativeExchangedRotation (graph source) source.success source.seed
          (checkerboardNativeSocketDart (graph source) source.success source.seed (.inl v) (G.order i)) := by
  rcases v with i | i
  · exact checkerboardNumberedExchangedSite_order_next source well (.inl i) left perLeft legal (even (.inl i))
  · exact checkerboardNumberedExchangedSite_order_next source well (.inr i) right perRight legal (even (.inr i))

end SymPlGH.Record
