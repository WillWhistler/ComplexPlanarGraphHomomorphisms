module

public import SymPlGH.Even.Direct.StemLabels
public import SymPlGH.Even.Direct.CyclicRows

/-!
# Replacing a region by a plane filling of the same boundary keeps a drawing plane

Lemmas 14.8 and 14.23 and Theorem 14.10 (every writer replaces a region of the drawing
by a plane gadget with the same boundary). Label rows reducing by label steps to plane rows are plane, when they are
the rows of a drawing (`rowsPlanar_of_labelSteps`): the drawing whose ports are the labels reduces to a map read by
the plane rows. Hence two drawings whose port label rows agree outside a region, and whose regions both reduce by
label steps to one boundary row, are plane together (`Macro.isPlanar_iff_of_regions`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode

/-- **Label rows reducing to plane rows are plane** (the converse of `RowsPlanar.steps`): rows of distinct labels
closed under the pairing of the two ends of a ribbon, reducing by label steps to plane rows. -/
theorem rowsPlanar_of_labelSteps {rows rows' : List (List (ℕ × Bool))} (steps : LabelSteps flipEnd' rows rows')
    (nd : rows.flatten.Nodup) (mate : ∀ r b, (r, b) ∈ rows.flatten → (r, !b) ∈ rows.flatten)
    (h : RowsPlanar flipEnd' rows') : RowsPlanar flipEnd' rows := by
  let m : Macro := ([], ([], rows.map fun r => ((.inl 0 : ℕ ⊕ Expr), r)))
  have pl : m.PortLabels rows := ⟨by simp [m, List.map_map, Function.comp_def], nd, mate⟩
  obtain ⟨ℓ, inj, pair, hrows⟩ := m.portLabels_read pl
  have wf := m.toMap_wellFormed pl
  obtain ⟨M, e, cr, red, -, ie, pe, hr, hc⟩ := exists_end_of_labelSteps flipEnd' steps m.toMap wf ℓ inj
    (fun d => by rw [pair]; rfl) m.toMapRows (Macro.toMap_vertexRows m) hrows
  have planarM : M.IsPlanar := h.isPlanar M e ie pe hr hc
  exact (m.isPlanar_iff_rowsPlanar pl).mp (red.isPlanar_iff.mpr planarM)

/-- **Two drawings differing by a region with the same boundary are plane together** (Section 14). The
port label rows of `m` are those of a region `labR` followed by those of the rest `labX`; the port label rows of `m'`
are those of a region `labR'` followed by the same `labX`; both regions reduce by label steps to the one boundary row
`B` (`LabelSteps flipEnd' labR [B]` and `LabelSteps flipEnd' labR' [B]`: contractions of edges between two rows of the
region, deletions of adjacent loops and of one edge of an empty digon, reorderings of the rows and rotations of a
row). The writer steps of the replay (the corner pass, the bundling and clearing of a stem, the fusion of two COPY
nodes and corners, the insertion and contraction of a host COPY node, the contraction of a stem) each replace such a
region. -/
theorem Macro.isPlanar_iff_of_regions (m m' : Macro) (labR labR' labX : List (List (ℕ × Bool)))
    (B : List (ℕ × Bool)) (pl : m.PortLabels (labR ++ labX)) (pl' : m'.PortLabels (labR' ++ labX))
    (hR : LabelSteps flipEnd' labR [B]) (hR' : LabelSteps flipEnd' labR' [B]) :
    m.toMap.IsPlanar ↔ m'.toMap.IsPlanar := by
  rw [m.isPlanar_iff_rowsPlanar pl, m'.isPlanar_iff_rowsPlanar pl']
  constructor
  · intro h
    have hB : RowsPlanar flipEnd' ([B] ++ labX) := h.steps (hR.append_rows labX)
    exact rowsPlanar_of_labelSteps (hR'.append_rows labX) pl'.nodup pl'.mate hB
  · intro h
    have hB : RowsPlanar flipEnd' ([B] ++ labX) := h.steps (hR'.append_rows labX)
    exact rowsPlanar_of_labelSteps (hR.append_rows labX) pl.nodup pl.mate hB

end SymPlGH.Record.Direct
