module

public import SymPlGH.Problem.Qrim.QrimPlacedCoverage
public import SymPlGH.Problem.Qrim.QrimExactWidthCounts

/-!
# Contract the shared private column block across all actual rims

The private variables are exactly the dense new column addresses.
Grouping them by original contour allows one use of the paid cyclic
sum per row and recovers the one counted column-width correction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing Kasteleyn
open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

variable {V E Y Q K : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {A : ExactRibbonAtlas D}
  {returns : Finset E} {column : V → Bool} (C : QrimPlacedRows A returns column)
  [Fintype V] [Fintype E] [Fintype Y] [CommSemiring K]

local instance privateColumnSiteDecidableEq : DecidableEq C.PrivateColumnSite := Classical.decEq _

omit [Fintype E] in
private theorem placedCoverage_value_rows (tag : V → Q) :
    (C.placedCoverage).value (K := K) tag =
      ∏ c : QrimRowComponent G returns column,
        ((qRimEdges (qrimColumnContacts G column (C.row c).contour.word)).map
          (fun e => if tag e.1.val = tag e.2.val then (1 : K) else 0)).prod := by
  let hasRow (c : G.Components returns) := ∃ r : V, column r = false ∧
    Quotient.mk (G.componentSetoid returns) r = c
  let term (c : G.Components returns) :=
    ((qRimEdges (C.placedCoverage.contacts c)).map
      (fun e => if tag e.1.val = tag e.2.val then (1 : K) else 0)).prod
  change (∏ c, term c) = _
  rw [← Finset.prod_subset (s₁ := Finset.univ.filter hasRow) (s₂ := Finset.univ)
    (Finset.filter_subset _ _) (f := term)]
  · rw [Finset.prod_subtype _ (p := hasRow) (fun c => by simp) term]
    exact Finset.prod_congr rfl fun c _ => by
      dsimp only [term]
      rw [C.placedCoverage_atRow c]
  · intro c _ off
    have absent : ¬ hasRow c := by simpa using off
    dsimp only [term]
    rw [C.placedCoverage_atOther c absent]
    rfl

/-- Each actual old column keeps its own colour, and each printed
new column site is summed once even when its two incident factors
are supplied by different parts of the physical diagram. -/
theorem numberedQrimColumnBlock_sum
    (input : QrimRowsInput) (site : V ↪ ℕ) (number : E ↪ ℕ)
    (component : {part // part ∈ numberedQrimRowPartsProgram.run input.1} ≃ QrimRowComponent G returns column)
    (read : ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
      (p.val.headD 0,(C.row (component p)).contour.word.map (realQrimContact (G := G) site number column)))
    (connected : ∀ u v, G.componentSetoid Finset.univ u v) (root : V) (atColumn : column root = true)
    (tag : Y → Q) (width : ℕ) (uniform : ∀ i : Y, Nat.card {j : Y // tag j = tag i} = width)
    (mask : Y → Y → K) (entry : ∀ i j, mask i j = if tag i = tag j then 1 else 0)
    (a : C.Column → Y) (oldTag : V → Q) (old : ∀ v : C.Column, oldTag v.val = tag (a v)) :
    let columns := (numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)).2
    (∑ fresh : C.PrivateColumnSite → Y, ∏ c : QrimRowComponent G returns column,
      let assign := Sum.elim a (fun p : C.WirePrivate c => fresh (C.wirePrivateEquiv ⟨c,p⟩))
      ((qRimEdges (C.wireSites c)).map (fun e => mask (assign e.1) (assign e.2))).prod) =
      (width : K)^columns.length * C.placedCoverage.value oldTag := by
  intro columns
  let term (c : QrimRowComponent G returns column) (fresh : C.WirePrivate c → Y) :=
    ((qRimEdges (C.wireSites c)).map (fun e => mask ((Sum.elim a fresh) e.1) ((Sum.elim a fresh) e.2))).prod
  let select := (C.wirePrivateEquiv.symm.arrowCongr (Equiv.refl Y)).trans (Equiv.piCurry (fun _ _ => Y))
  have reorganize :
      (∑ fresh : C.PrivateColumnSite → Y, ∏ c : QrimRowComponent G returns column,
        term c (fun p => fresh (C.wirePrivateEquiv ⟨c,p⟩))) =
      ∑ fresh : (c : QrimRowComponent G returns column) → C.WirePrivate c → Y, ∏ c, term c (fresh c) :=
    Fintype.sum_equiv select _ _ (fun _ => rfl)
  have localSum (c : QrimRowComponent G returns column) :
      (∑ fresh : C.WirePrivate c → Y, term c fresh) =
        (width : K)^(Fintype.card (C.WirePrivate c)) *
        ((qRimEdges (qrimColumnContacts G column (C.row c).contour.word)).map
          (fun e => if oldTag e.1.val = oldTag e.2.val then (1 : K) else 0)).prod := by
    obtain ⟨pivot,kept⟩ := C.exists_originalColumnContact connected root atColumn c
    have contracted := C.wireCycle_value_atNumberedRow c site number tag width uniform mask entry a pivot kept
    dsimp only at contracted
    rw [← C.wirePrivate_card_atNumberedRow c site number] at contracted
    simpa only [term,entry,old] using contracted
  change (∑ fresh : C.PrivateColumnSite → Y, ∏ c,
    term c (fun p => fresh (C.wirePrivateEquiv ⟨c,p⟩))) = _
  rw [reorganize,← Fintype.prod_sum]
  simp_rw [localSum]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,C.numberedQrim_private_count input site number component read,
    C.placedCoverage_value_rows]

end SymPlGH.TwoSorted.QrimPlacedRows
