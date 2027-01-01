module

public import SymPlGH.Problem.Qrim.QrimWireTape
public import SymPlGH.Problem.Qrim.QrimPlacedRimGraph

/-!
# The numbered edges of the actual measured Q rim

A gap joins the original two signed cap tips. Each visit prints
its two outward flanks, with a shared original column endpoint or
the two exact paid return ports. Crossing interiors stay in their
own paid templates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing Kasteleyn
open scoped Classical

abbrev QrimLaneEdge := QrimWireSite × QrimWireSite

abbrev qrimLaneEdgeBits : BitEncoding QrimLaneEdge :=
  prodBitEncoding qrimWireSiteBits qrimWireSiteBits

abbrev N_qrimNumberedLaneEdges := natBitEncoding
abbrev B_qrimNumberedLaneEdges := boolBitEncoding
abbrev TipBits := prodBitEncoding N_qrimNumberedLaneEdges B_qrimNumberedLaneEdges
abbrev QrimNumberedLaneEdges.Private := prodBitEncoding B_qrimNumberedLaneEdges TipBits
open QrimNumberedLaneEdges
abbrev Row_qrimNumberedLaneEdges := listBitEncoding qrimContactBits
abbrev QrimNumberedLaneEdges.Flanks := prodBitEncoding qrimLaneEdgeBits qrimLaneEdgeBits

def printTip (coupon : Bool) :
    Program QrimTip QrimWireSite TipBits qrimWireSiteBits :=
  (sumInr N_qrimNumberedLaneEdges Private).comp ((constant TipBits B_qrimNumberedLaneEdges coupon).fanout (Program.identity TipBits))

def printGap : Program QrimGap QrimLaneEdge qrimGapBits qrimLaneEdgeBits :=
  ((printTip false).comp (projectFirst TipBits TipBits)).fanout
    ((printTip false).comp (projectSecond TipBits TipBits))

def printFlank (b : Bool) :
    Program QrimContact QrimLaneEdge qrimContactBits qrimLaneEdgeBits := by
  let num := projectFirst N_qrimNumberedLaneEdges (prodBitEncoding B_qrimNumberedLaneEdges N_qrimNumberedLaneEdges)
  let data := projectSecond N_qrimNumberedLaneEdges (prodBitEncoding B_qrimNumberedLaneEdges N_qrimNumberedLaneEdges)
  let tip := num.fanout (constant qrimContactBits B_qrimNumberedLaneEdges b)
  let column := (projectFirst B_qrimNumberedLaneEdges N_qrimNumberedLaneEdges).comp data
  let next := (sumInl N_qrimNumberedLaneEdges Private).comp ((projectSecond B_qrimNumberedLaneEdges N_qrimNumberedLaneEdges).comp data)
  let other := (selectByBool qrimWireSiteBits).comp
    (column.fanout (next.fanout ((printTip true).comp tip)))
  exact ((printTip false).comp tip).fanout other

private theorem printFlank_run (b : Bool) (p : QrimContact) :
    (printFlank b).run p =
      (.inr (false,p.1,b),if p.2.1 then .inl p.2.2 else .inr (true,p.1,b)) := rfl

/-- The first row prints the measured gaps. The second prints both
flanks at every original visit, lower then upper. -/
def numberedQrimLaneEdgesProgram :
    Program (List QrimContact) (List QrimLaneEdge × List (QrimLaneEdge × QrimLaneEdge)) Row_qrimNumberedLaneEdges
      (prodBitEncoding (listBitEncoding qrimLaneEdgeBits) (listBitEncoding Flanks)) :=
  ((mapFramedList printGap).comp numberedQrimGapsProgram).fanout
    (mapFramedList ((printFlank false).fanout (printFlank true)))

theorem numberedQrimLaneEdgesProgram_run (row : List QrimContact) :
    numberedQrimLaneEdgesProgram.run row =
      ((numberedQrimGapsProgram.run row).map (fun p => (.inr (false,p.1),.inr (false,p.2))),
        row.map (fun p =>
          ((.inr (false,p.1,false),if p.2.1 then .inl p.2.2 else .inr (true,p.1,false)),
           .inr (false,p.1,true),if p.2.1 then .inl p.2.2 else .inr (true,p.1,true)))) := by
  rfl

theorem numberedQrimLaneEdgesProgram_count (row : List QrimContact) :
    (numberedQrimLaneEdgesProgram.run row).1.length +
      2 * (numberedQrimLaneEdgesProgram.run row).2.length = 3 * row.length := by
  rw [numberedQrimLaneEdgesProgram_run]
  simp only [List.length_map,numberedQrimGapsProgram_length]
  omega

namespace QrimPlacedRows

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {A : ExactRibbonAtlas D}
  {returns : Finset E} {column : V → Bool} (C : QrimPlacedRows A returns column)

/-- Read only the real old columns, the two original cap tips and
the two paid Q pins. Row cuts and internal square sites are handled
by their own actual paid templates. -/
def laneSiteName (site : V ↪ ℕ) (number : E ↪ ℕ) :
    C.BodySite ⊕ C.Tip → Option QrimWireSite
  | .inl (.inl (.inl v)) => some (.inl (site v))
  | .inl (.inl (.inr _)) => none
  | .inl (.inr (d,.inl pin)) => some (.inr (true,bodyPortNumber number d.val,decide (pin.val = 1)))
  | .inl (.inr (_,.inr _)) => none
  | .inr (u,b) => some (.inr (false,bodyPortNumber number (C.dart u),b))

theorem numberedQrimLaneEdges_atGap (site : V ↪ ℕ) (number : E ↪ ℕ) (u : C.Visit) :
    let row := (C.row u.1).contour.word.map (realQrimContact (G := G) site number column)
    ((numberedQrimLaneEdgesProgram.run row).1[u.2.val]?).map (fun e => (some e.1,some e.2)) =
      some (C.laneSiteName site number (C.rimLaneGraph.src (.inl u)),
        C.laneSiteName site number (C.rimLaneGraph.dst (.inl u))) := by
  dsimp only
  rw [numberedQrimLaneEdgesProgram_run,List.getElem?_map,numberedQrimGapsProgram_at]
  rfl

theorem numberedQrimLaneEdges_atFlank (site : V ↪ ℕ) (number : E ↪ ℕ) (u : C.Visit) (b : Bool) :
    let row := (C.row u.1).contour.word.map (realQrimContact (G := G) site number column)
    (((numberedQrimLaneEdgesProgram.run row).2[u.2.val]?).map
        (fun e => if b then (some e.2.1,some e.2.2) else (some e.1.1,some e.1.2))) =
      some (C.laneSiteName site number (C.rimLaneGraph.src (.inr (u,b))),
        C.laneSiteName site number (C.rimLaneGraph.dst (.inr (u,b)))) := by
  dsimp only
  rw [numberedQrimLaneEdgesProgram_run,List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem u.2.isLt]
  have read : (C.row u.1).contour.word[u.2.val] = C.dart u := rfl
  rw [read]
  by_cases side : column (G.dartPair (C.dart u)).2 = true
  · cases b <;> simp [realQrimContact,rimLaneGraph,laneDestination,laneSiteName,side]
  · have row : column (G.dartPair (C.dart u)).2 = false := Bool.eq_false_of_not_eq_true side
    cases b <;> simp [realQrimContact,rimLaneGraph,laneDestination,laneSiteName,row]

end QrimPlacedRows

end SymPlGH.TwoSorted
