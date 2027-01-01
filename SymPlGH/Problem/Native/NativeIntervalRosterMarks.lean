module

public import SymPlGH.Problem.Native.NativeRailSeamOrigins
public import SymPlGH.Problem.NativeSeam.NativeSeamRosterSelectedMarks
public import SymPlGH.Problem.Fielded.FieldedIncidenceEquiv

/-!
# Compare the literal mark order of a numbered two-piece join

The roster writes the left coupon before the right. At every
address their selected old vertex words therefore give exactly
the mark list of the placed interval join.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamRosterNames

open PlanarHom.MultiGraph SymPlGH.TwoSorted.NativeSeamGraph
open scoped Classical

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
    (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))
    {Wire : Type} {Port : Bool → Type}
    {seam : ∀ k, Port k → Wire} {side : Wire → Bool}
    {pieces : ∀ k, NativeOrderedRailPiece R (Port k) (side ∘ seam k)}
    (D : NativeSeamRosterNames seam side pieces)

abbrev A_nativeIntervalRosterMarks := directRailSeam G H matched
abbrev E_nativeIntervalRosterMarks := directRailSeamIncidence G H matched

variable (chart : IncidenceEquiv (A_nativeIntervalRosterMarks G H matched).graph (NativeSeamGraph.ofOrderedPieces seam side pieces).graph)
    (piece : ∀ k, FieldedIncidenceEquiv ((A_nativeIntervalRosterMarks G H matched).input k) ((NativeSeamGraph.ofOrderedPieces seam side pieces).input k))
    (atVertex : ∀ k p, chart.vertex ((A_nativeIntervalRosterMarks G H matched).vertex k p) = (NativeSeamGraph.ofOrderedPieces seam side pieces).vertex k ((piece k).incidence.vertex p))
    (x : (A_nativeIntervalRosterMarks G H matched).Vertex) (k : Bool)
    (origin : Option ((A_nativeIntervalRosterMarks G H matched).Local k))

include atVertex

private theorem selected_origin (spec : ∀ p, (A_nativeIntervalRosterMarks G H matched).vertex k p = x ↔ some p = origin)
    (z : (NativeSeamGraph.ofOrderedPieces seam side pieces).Local k) :
    (NativeSeamGraph.ofOrderedPieces seam side pieces).vertex k z = chart.vertex x ↔ some z = origin.map (piece k).incidence.vertex := by
  obtain ⟨p,rfl⟩ := (piece k).incidence.vertex.surjective z
  rw [← atVertex,chart.vertex.injective.eq_iff,spec]
  cases origin <;> simp

private theorem translated_left_word (spec : ∀ p, (A_nativeIntervalRosterMarks G H matched).vertex k p = x ↔ some p = origin) :
    leftPieceWord (pieces := pieces) (chart.vertex x) k =
      origin.elim [] (Sum.elim ((A_nativeIntervalRosterMarks G H matched).input k).leftMarks (fun _ => [])) := by
  rw [leftPieceWord_selected _ _ _ (selected_origin G H matched chart piece atVertex x k origin spec)]
  cases origin with
  | none => rfl
  | some p =>
    exact ((piece k).leftWord p).symm

private theorem translated_right_word (spec : ∀ p, (A_nativeIntervalRosterMarks G H matched).vertex k p = x ↔ some p = origin) :
    rightPieceWord (pieces := pieces) (chart.vertex x) k =
      origin.elim [] (Sum.elim (fun _ => []) ((A_nativeIntervalRosterMarks G H matched).input k).rightMarks) := by
  rw [rightPieceWord_selected _ _ _ (selected_origin G H matched chart piece atVertex x k origin spec)]
  cases origin with
  | none => rfl
  | some p =>
    exact ((piece k).rightWord p).symm

private abbrev firstOrigin := directRailSeamLeftOrigin G H matched x
private abbrev secondOrigin := directRailSeamRightOrigin G H matched x

omit atVertex in
private theorem first_source (p : (A_nativeIntervalRosterMarks G H matched).Local false) :
    (A_nativeIntervalRosterMarks G H matched).vertex false p = x ↔ some p = firstOrigin G H matched x :=
  (directRailSeam_leftOrigin_eq_some G H matched x p).symm.trans eq_comm

omit atVertex in
private theorem second_source (p : (A_nativeIntervalRosterMarks G H matched).Local true) :
    (A_nativeIntervalRosterMarks G H matched).vertex true p = x ↔ some p = secondOrigin G H matched x :=
  (directRailSeam_rightOrigin_eq_some G H matched x p).symm.trans eq_comm

/-- With roster order false then true, the left mark word at a charted seam vertex is the marked
    seam left rows at that vertex. -/
theorem interval_left_mark_word
    (roster_order : List.ofFn D.rowCoupon = [false,true]) :
    D.leftMarkWord (chart.vertex x) = G.markedSeamLeftRows H ((E_nativeIntervalRosterMarks G H matched).vertex x) := by
  unfold leftMarkWord
  rw [← List.map_ofFn,roster_order]
  simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
  rw [translated_left_word G H matched chart piece atVertex x false _ (first_source G H matched x),
    translated_left_word G H matched chart piece atVertex x true _ (second_source G H matched x),
    G.markedSeamLeftRows_origins]
  simp only [firstOrigin,secondOrigin,directRailSeamLeftOrigin,directRailSeamRightOrigin]
  cases seamLeftOrigin ((E_nativeIntervalRosterMarks G H matched).vertex x) <;>
    cases seamRightOrigin ((E_nativeIntervalRosterMarks G H matched).vertex x) <;> rfl

/-- With roster order false then true, the right mark word at a charted seam vertex is the marked
    seam right rows at that vertex. -/
theorem interval_right_mark_word
    (roster_order : List.ofFn D.rowCoupon = [false,true]) :
    D.rightMarkWord (chart.vertex x) = G.markedSeamRightRows H ((E_nativeIntervalRosterMarks G H matched).vertex x) := by
  unfold rightMarkWord
  rw [← List.map_ofFn,roster_order]
  simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
  rw [translated_right_word G H matched chart piece atVertex x false _ (first_source G H matched x),
    translated_right_word G H matched chart piece atVertex x true _ (second_source G H matched x),
    G.markedSeamRightRows_origins]
  simp only [firstOrigin,secondOrigin,directRailSeamLeftOrigin,directRailSeamRightOrigin]
  cases seamLeftOrigin ((E_nativeIntervalRosterMarks G H matched).vertex x) <;>
    cases seamRightOrigin ((E_nativeIntervalRosterMarks G H matched).vertex x) <;> rfl

end SymPlGH.TwoSorted.NativeSeamRosterNames
