module

public import SymPlGH.Problem.Qrim.QrimPhysicalSiteRanks
public import SymPlGH.Problem.Qrim.QrimSkeletonEdges

/-!
# The physical vertices have the addresses printed by the writer

Original vertices retain their labels. Cap tips and transverse
pins occupy the Q block, all measured row cut slots occupy the
next block, and the private crossing interiors occupy the last.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open SymPlGH.Complexity.Structured Kasteleyn
open scoped Classical


attribute [local irreducible] numberedQrimVerticesProgram numberedQrimContactRowsProgram

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {A : ExactRibbonAtlas D}
  {returns : Finset E} {column : V → Bool} (C : QrimPlacedRows A returns column)

theorem cut_active (c : (qrimReturnCuts A C.activeReturns).Cut) :
    c.1 ∈ C.activeReturns := by
  by_contra missing
  have within := c.2.isLt
  simp only [qrimReturnCuts_count,ite_eq_right missing,Nat.not_lt_zero] at within

def placedCutSlots :
    (qrimReturnCuts A C.activeReturns).Cut ≃ {e // e ∈ C.activeReturns} × Fin 4 where
  toFun c := (⟨c.1,C.cut_active c⟩,⟨c.2.val,by
    have fits := c.2.isLt
    simpa only [qrimReturnCuts_count,ite_eq_left (C.cut_active c)] using fits⟩)
  invFun q := qrimReturnCutAddress A C.activeReturns q.1.property q.2
  left_inv c := Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
  right_inv q := Prod.ext rfl (Fin.ext rfl)

abbrev PhysicalVertex :=
  ((V ⊕ C.PrivateColumnSite) ⊕ ({e // e ∈ C.activeReturns} × Fin 4)) ⊕
    (QrimReturnDart C.activeReturns × Fin 4)

def groupPhysicalVertices : (C.BodySite ⊕ C.Tip) ≃ C.PhysicalVertex where
  toFun
    | .inl (.inl (.inl v)) => .inl (.inl (.inl v))
    | .inr tip => .inl (.inl (.inr (.inl tip)))
    | .inl (.inr (d,.inl pin)) => .inl (.inl (.inr (.inr (d,decide (pin.val = 1)))))
    | .inl (.inl (.inr cut)) => .inl (.inr (C.placedCutSlots cut))
    | .inl (.inr (d,.inr (.inl interior))) => .inr (d,interior)
    | .inl (.inr (_,.inr (.inr noSite))) => noSite.elim
  invFun
    | .inl (.inl (.inl v)) => .inl (.inl (.inl v))
    | .inl (.inl (.inr (.inl tip))) => .inr tip
    | .inl (.inl (.inr (.inr (d,upper)))) => .inl (.inr (d,.inl (if upper then 1 else 0)))
    | .inl (.inr cut) => .inl (.inl (.inr (C.placedCutSlots.symm cut)))
    | .inr (d,interior) => .inl (.inr (d,.inr (.inl interior)))
  left_inv := by
    rintro (((v | cut) | ⟨d,(pin | (interior | noSite))⟩) | tip)
    · rfl
    · change Sum.inl (Sum.inl (Sum.inr (C.placedCutSlots.symm (C.placedCutSlots cut)))) = _
      rw [Equiv.symm_apply_apply]
    · fin_cases pin <;> rfl
    · rfl
    · exact noSite.elim
    · rfl
  right_inv := by
    rintro (((v | (tip | ⟨d,upper⟩)) | cut) | ⟨d,interior⟩)
    · rfl
    · rfl
    · cases upper <;> rfl
    · change Sum.inl (Sum.inr (C.placedCutSlots (C.placedCutSlots.symm cut))) = _
      rw [Equiv.apply_symm_apply]
    · rfl

variable {n : ℕ} (site : V ≃ Fin n) (number : E ↪ ℕ) (input : QrimRowsInput)
  (component : {part // part ∈ numberedQrimRowPartsProgram.run input.1} ≃ QrimRowComponent G returns column)
  (read : ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
    (p.val.headD 0,(C.row (component p)).contour.word.map
      (realQrimContact (G := G) (site.toEmbedding.trans Fin.valEmbedding) number column)))

abbrev QrimPhysicalVertexChart.issued := numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)
open QrimPhysicalVertexChart

/-- This bijection is on every vertex of the same printed query,
including the unchanged original vertices and private template sites. -/
def numberedQrimVertexEquiv : (C.BodySite ⊕ C.Tip) ≃
    Fin (n + (issued input).2.length + 4 * (issued input).1.2.length + (issued input).1.1.length * 4) := by
  let names := site.toEmbedding.trans Fin.valEmbedding
  let columns := C.numberedQrimColumnRank input names number component read
  let returns := C.numberedQrimReturnRank input names number component read
  let darts := C.numberedQrimDartRank input names number component read
  let col := (site.sumCongr columns).trans finSumFinEquiv
  let cuts := ((returns.prodCongr (Equiv.refl (Fin 4))).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_comm (issued input).1.2.length 4))
  let base := (col.sumCongr cuts).trans finSumFinEquiv
  let inside := (darts.prodCongr (Equiv.refl (Fin 4))).trans finProdFinEquiv
  exact (C.groupPhysicalVertices.trans (base.sumCongr inside)).trans finSumFinEquiv

theorem numberedQrimVertexEquiv_old (v : V) :
    (C.numberedQrimVertexEquiv site number input component read (.inl (.inl (.inl v)))).val =
      (site v).val :=
  rfl

theorem numberedQrimVertexEquiv_cut (e : {e // e ∈ C.activeReturns}) (j : Fin 4) :
    (C.numberedQrimVertexEquiv site number input component read
      (.inl (.inl (.inr (qrimReturnCutAddress A C.activeReturns e.property j))))).val =
      qrimNumberedRowCut (qrimCouponLayout n (issued input)).2 (number e.val) j.val := by
  change n + (issued input).2.length + (j.val + 4 * (issued input).1.2.idxOf (number e.val)) = _
  simp only [qrimNumberedRowCut,qrimCouponLayout]
  omega

theorem numberedQrimVertexEquiv_interior (d : QrimReturnDart C.activeReturns) (j : Fin 4) :
    (C.numberedQrimVertexEquiv site number input component read (.inl (.inr (d,.inr (.inl j))))).val =
      n + (issued input).2.length + 4 * (issued input).1.2.length +
        4 * (issued input).1.1.idxOf (bodyPortNumber number d.val) + j.val := by
  change n + (issued input).2.length + 4 * (issued input).1.2.length +
      (j.val + 4 * (issued input).1.1.idxOf (bodyPortNumber number d.val)) = _
  omega

/-- Gap and flank endpoint discovery uses the very same printed
names as the complete physical vertex chart. -/
theorem numberedQrimVertexEquiv_atLaneSite (v : C.BodySite ⊕ C.Tip)
    (named : QrimWireSite)
    (same : C.laneSiteName (site.toEmbedding.trans Fin.valEmbedding) number v = some named) :
    (C.numberedQrimVertexEquiv site number input component read v).val =
      qrimColumnAddress (qrimCouponLayout n (issued input)).1 named := by
  rcases v with ((v | cut) | ⟨d,(pin | (interior | noSite))⟩) | tip
  · cases same
    rfl
  · cases same
  · cases same
    rfl
  · cases same
  · exact noSite.elim
  · cases same
    rfl

end SymPlGH.TwoSorted.QrimPlacedRows
