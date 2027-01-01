module

public import SymPlGH.Problem.CableCode
public import SymPlGH.Problem.HolantDrawnValue

/-!
# Drawn signatures of width `w`

A signature whose every argument is a `w`-tuple of colours is drawn with `w`
boundary ports per argument (`CableDrawing`). Read on the colours themselves,
it is a signature of arity `arity * w` (`cableSig`), drawn as an ordinary
binary drawing (`CableDrawing.toBinary`), and the Holant value of the cable of a
code under these signatures is the Holant value of the code
(`holant_cable`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Cable

open PlanarHom PlanarHom.MultiGraph SymPlGH.Statement SymPlGH.HolantNetwork
open scoped BigOperators

/-- **A drawn signature of width `w`**: argument `p` is the boundary block
`p * w, …, p * w + w - 1`; a left signature reads strand `s` at position `s`,
a right signature at position `w - 1 - s`. -/
structure CableDrawing {A K C : Type} [CommSemiring A] [CommSemiring K] [Fintype C] {d b : ℕ}
    (w : ℕ) (ι : A →+* K) (M : Fin b → Matrix C C K) (colour : Fin d ≃ (Fin w → C))
    (side : Bool) (σ : Statement.Signature A d) where
  V : Type
  E : Type
  [fintypeV : Fintype V]
  [fintypeE : Fintype E]
  graph : MultiGraph (Fin (σ.arity * w) ⊕ V) E
  drawing : OrderedBoundaryDrawing graph
  kind : E → Fin b
  value : ∀ x : Fin σ.arity → Fin d,
    ι (σ.table x) = SymPlGH.boundaryGraphValue graph (fun ε => M (kind ε)) (fun _ => 1)
      (fun q => colour (x (strandEdge q)) (strand side (strandIndex q)))

attribute [instance] CableDrawing.fintypeV CableDrawing.fintypeE

variable {A K C : Type} [CommSemiring A] [CommSemiring K] [Fintype C] {d b w : ℕ}

/-- The colours numbered. -/
abbrev colourIndex (C : Type) [Fintype C] : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm

/-- The signature of a width-`w` signature on the colours of its strands. -/
def cableSig (w : ℕ) (colour : Fin d ≃ (Fin w → C)) (side : Bool) (σ : Statement.Signature A d) :
    Statement.Signature A (Fintype.card C) :=
  ⟨σ.arity * w, fun y => σ.table fun p => colour.symm fun s => colourIndex C (y (cableEdge p (strand side s)))⟩

/-- The palette on the colours of the strands. -/
def cablePalette (w : ℕ) (colour : Fin d ≃ (Fin w → C)) (pal : Palette A d) : Palette A (Fintype.card C) :=
  ⟨pal.left.map (cableSig w colour false), pal.right.map (cableSig w colour true)⟩

/-- **A width-`w` drawing is a binary drawing of its signature on the strands.** -/
def CableDrawing.toBinary {ι : A →+* K} {M : Fin b → Matrix C C K} {colour : Fin d ≃ (Fin w → C)}
    {side : Bool} {σ : Statement.Signature A d} (D : CableDrawing w ι M colour side σ) :
    BinaryDrawing ι M (colourIndex C) (cableSig w colour side σ) where
  V := D.V
  E := D.E
  graph := D.graph
  drawing := D.drawing
  kind := D.kind
  value y := by
    rw [show (cableSig w colour side σ).table y = σ.table _ from rfl, D.value]
    congr 1
    funext q
    simp [strand_strand, cableEdge_strand]
    rfl

/-- A binary drawing transported along an equality of signatures. -/
def castDrawing {d' : ℕ} {ι : A →+* K} {M : Fin b → Matrix C C K} {colour : Fin d' ≃ C}
    {σ τ : Statement.Signature A d'} (h : σ = τ) (D : BinaryDrawing ι M colour σ) : BinaryDrawing ι M colour τ :=
  h ▸ D

/-- The assignments of the strands and of the edges. -/
def strandAssignmentEquiv (w e : ℕ) (colour : Fin d ≃ (Fin w → C)) :
    (Fin (e * w) → Fin (Fintype.card C)) ≃ (Fin e → Fin d) where
  toFun a x := colour.symm fun t => colourIndex C (a (cableEdge x t))
  invFun a q := (colourIndex C).symm (colour (a (strandEdge q)) (strandIndex q))
  left_inv a := by
    funext q
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, cableEdge_strand]
  right_inv a := by
    funext x
    simp only [Equiv.apply_symm_apply, strandEdge_cableEdge, strandIndex_cableEdge]
    exact colour.symm_apply_apply _

/-- The value of a row whose label names `σ` is the table of `σ` at the ports' colours when the
    port count equals the arity of `σ`, and `0` otherwise. -/
theorem rowValue_of_get {d' e : ℕ} (sigs : List (Statement.Signature A d')) (a : Fin e → Fin d') (row : Row e)
    (hl : row.label < sigs.length) (σ : Statement.Signature A d') (hσ : sigs.get ⟨row.label, hl⟩ = σ) :
    rowValue sigs a row =
      if h : row.ports.length = σ.arity then σ.table (fun i => a (row.ports.get ⟨i.val, by omega⟩)) else 0 := by
  subst hσ
  unfold rowValue
  rw [dite_eq_left_of_eq_true (eq_true hl)]

/-- For positive width, the value of a cable row under the cable signatures equals the value of the
    original row under the strand assignment. -/
theorem rowValue_cable (hw : 0 < w) (colour : Fin d ≃ (Fin w → C)) (side : Bool) (sigs : List (Statement.Signature A d))
    {e : ℕ} (a : Fin (e * w) → Fin (Fintype.card C)) (row : Row e) :
    rowValue (sigs.map (cableSig w colour side)) a (cableRow w side row) =
      rowValue sigs (strandAssignmentEquiv w e colour a) row := by
  by_cases hl : row.label < sigs.length
  · have hl' : (cableRow w side row).label < (sigs.map (cableSig w colour side)).length := by
      simpa [cableRow] using hl
    rw [rowValue_of_get _ _ _ hl' (cableSig w colour side (sigs.get ⟨row.label, hl⟩)) (by simp [cableRow]),
      rowValue_of_get _ _ _ hl _ rfl]
    have hlen : (cableRow w side row).ports.length = row.ports.length * w := length_cablePorts _ _
    by_cases ha : row.ports.length = (sigs.get ⟨row.label, hl⟩).arity
    · have ha' : (cableRow w side row).ports.length = (cableSig w colour side (sigs.get ⟨row.label, hl⟩)).arity := by
        rw [hlen, ha]; rfl
      rw [dite_eq_left_of_eq_true (eq_true ha'), dite_eq_left_of_eq_true (eq_true ha)]
      show (sigs.get ⟨row.label, hl⟩).table _ = (sigs.get ⟨row.label, hl⟩).table _
      congr 1
      funext p
      simp only [strandAssignmentEquiv, Equiv.coe_fn_mk]
      congr 1
      funext s
      congr 2
      have := get_cableRow side row ⟨p.val, by rw [ha]; exact p.isLt⟩ (strand side s)
      rw [strand_strand] at this
      rw [← this]
      rfl
    · have ha' : ¬ (cableRow w side row).ports.length =
          (cableSig w colour side (sigs.get ⟨row.label, hl⟩)).arity := by
        rw [hlen]
        intro h
        exact ha (Nat.eq_of_mul_eq_mul_right hw h)
      rw [dite_eq_right_of_eq_false (eq_false ha'), dite_eq_right_of_eq_false (eq_false ha)]
  · have hl' : ¬ (cableRow w side row).label < (sigs.map (cableSig w colour side)).length := by
      simpa [cableRow] using hl
    unfold rowValue
    rw [dite_eq_right_of_eq_false (eq_false hl'), dite_eq_right_of_eq_false (eq_false hl)]

omit [CommSemiring A] in
/-- The cable of a well-formed code is well formed for the palette on the strands. -/
theorem cable_wellFormed (colour : Fin d ≃ (Fin w → C)) (pal : Palette A d) (code : RawCode)
    (well : code.WellFormed pal) : (cableCode w code).WellFormed (cablePalette w colour pal) := by
  refine ⟨fun row h => ?_, fun row h => ?_, cable_leftCount code well.2.2.1, cable_rightCount code well.2.2.2⟩
  · obtain ⟨row0, h0, rfl⟩ := List.mem_map.mp h
    obtain ⟨hl, ha⟩ := well.1 row0 h0
    refine ⟨by simpa [cablePalette, cableRow] using hl, ?_⟩
    simp only [cableRow, cablePalette, cableSig, List.get_eq_getElem, List.getElem_map]
    exact (length_cablePorts _ _).trans (by rw [ha]; rfl)
  · obtain ⟨row0, h0, rfl⟩ := List.mem_map.mp h
    obtain ⟨hl, ha⟩ := well.2.1 row0 h0
    refine ⟨by simpa [cablePalette, cableRow] using hl, ?_⟩
    simp only [cableRow, cablePalette, cableSig, List.get_eq_getElem, List.getElem_map]
    exact (length_cablePorts _ _).trans (by rw [ha]; rfl)

end SymPlGH.Cable
