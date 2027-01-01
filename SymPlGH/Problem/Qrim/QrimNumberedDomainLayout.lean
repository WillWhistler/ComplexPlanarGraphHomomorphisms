module

public import SymPlGH.Problem.Qrim.QrimTypedAssignments
public import PlanarHom.TypedGadgetAppendTyping

/-!
# The actual reserved domain layout of a Q-rim query

The printed old, private Q and private P blocks carry their literal
domain tags. The checked physical chart reads those same tags on
the two Q pins and two P pins of every template attachment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity
open PlanarHom.FixedGadgetNetwork PlanarHom.TypedGadgetAppend
open SymPlGH.Complexity.Structured
open scoped Classical


attribute [local irreducible] numberedQrimNetworkProgram numberedQrimContactRowsProgram numberedQrimVerticesProgram

/-- Keep the original domain, then read the private Q and P blocks. -/
def qrimBaseTag (old : ℕ → Fin 2) (n k : ℕ) (tag : Fin 2) (v : ℕ) : Fin 2 :=
  if v < n then old v else if v < n+k then 1-tag else tag

theorem qrimBaseTag_old (old : ℕ → Fin 2) (n k : ℕ) (tag : Fin 2) (v : ℕ) (h : v < n) :
    qrimBaseTag old n k tag v = old v := ite_eq_left h

theorem qrimBaseTag_column (old : ℕ → Fin 2) (n k : ℕ) (tag : Fin 2) (v : ℕ)
    (lower : n ≤ v) (upper : v < n+k) :
    qrimBaseTag old n k tag v = 1-tag := by
  simp only [qrimBaseTag,ite_eq_right (Nat.not_lt.mpr lower),ite_eq_left upper]

theorem qrimBaseTag_cut (old : ℕ → Fin 2) (n k : ℕ) (tag : Fin 2) (v : ℕ)
    (lower : n+k ≤ v) :
    qrimBaseTag old n k tag v = tag := by
  simp only [qrimBaseTag,ite_eq_right (Nat.not_lt.mpr lower),
    ite_eq_right (Nat.not_lt.mpr ((Nat.le_add_right n k).trans lower))]

private theorem qrimBaseTag_domains (old : ℕ → Fin 2) (n k m u : ℕ) (tag : Fin 2) :
    PlanarHom.TypedGadgetAppend.domains u (n+k+m) (qrimBaseTag old n k tag) =
      PlanarHom.TypedGadgetAppend.domains u n old ++
        (((List.range k).map (fun i => (n+i,u+(1-tag).val))) ++
          (List.range m).map (fun i => (n+k+i,u+tag.val))) := by
  unfold PlanarHom.TypedGadgetAppend.domains
  rw [List.range_add,List.range_add,List.map_append,List.map_append,List.map_map,List.map_map,List.append_assoc]
  congr 1
  · apply List.map_congr_left
    intro v hv
    rw [qrimBaseTag_old _ _ _ _ _ (List.mem_range.mp hv)]
  · congr 1
    · apply List.map_congr_left
      intro i hi
      simp only [Function.comp_apply]
      rw [qrimBaseTag_column _ _ _ _ _ (Nat.le_add_right _ _)
        (Nat.add_lt_add_left (List.mem_range.mp hi) n)]
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      rw [qrimBaseTag_cut _ _ _ _ _ (Nat.le_add_right _ _)]

/-- The numeric writer appends exactly one reserved mark per new
address, in the same order as the new vertex blocks. -/
theorem numberedQrimNetwork_domains {g : MixedCode} (ordinary : List (ℕ × ℕ))
    (rows : List (ℕ × List QrimContact)) (old : ℕ → Fin 2)
    (paidP paidQ u : ℕ) (tag : Fin 2)
    (marks : g.unaries = ordinary ++ PlanarHom.TypedGadgetAppend.domains u g.vertices old) :
    let issued := numberedQrimVerticesProgram.run rows
    let w := (numberedQrimNetworkProgram paidP paidQ tag u).run (g,rows)
    w.base.unaries = ordinary ++ PlanarHom.TypedGadgetAppend.domains u w.base.vertices
      (qrimBaseTag old g.vertices issued.2.length tag) := by
  intro issued w
  change ((numberedQrimNetworkProgram paidP paidQ tag u).run (g,rows)).base.unaries =
    ordinary ++ PlanarHom.TypedGadgetAppend.domains u ((numberedQrimNetworkProgram paidP paidQ tag u).run
        (g, rows)).base.vertices
      (qrimBaseTag old g.vertices issued.2.length tag)
  rw [numberedQrimNetworkProgram_run]
  dsimp only
  rw [marks,qrimBaseTag_domains,List.append_assoc]

namespace QrimPlacedRows

open PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing

variable {g : MixedCode} {b u : ℕ} {valid : g.Valid b (u+2)}
  {D : PlaneDrawing (g.toMultiGraph valid)} {A : ExactRibbonAtlas D}
  {returns : Finset (Fin g.edges.length)} {column : Fin g.vertices → Bool}
  (C : QrimPlacedRows A returns column) (input : QrimRowsInput)
  (component : {part // part ∈ numberedQrimRowPartsProgram.run input.1} ≃
    QrimRowComponent (g.toMultiGraph valid) returns column)
  (read : ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
    (p.val.headD 0,(C.row (component p)).contour.word.map
      (realQrimContact (G := g.toMultiGraph valid) Fin.valEmbedding Fin.valEmbedding column)))

abbrev QrimNumberedDomainLayout.issued := numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)
open QrimNumberedDomainLayout

theorem qrimBaseTag_atSharedSite (old : ℕ → Fin 2) (tag : Fin 2)
    (old_read : ∀ v : Fin g.vertices, old v.val = qrimOldTag column tag v) (s : C.SharedSite) :
    let address := C.numberedQrimSharedSiteEquiv (Equiv.refl _) Fin.valEmbedding input component read s
    qrimBaseTag old g.vertices (issued input).2.length tag address.val = C.sharedQrimTag tag s := by
  intro address
  rcases s with (v | p) | ⟨e,j⟩
  · change qrimBaseTag old g.vertices (issued input).2.length tag v.val = qrimOldTag column tag v
    exact (qrimBaseTag_old old _ _ tag v.val v.isLt).trans (old_read v)
  · let rank := C.numberedQrimColumnRank input Fin.valEmbedding Fin.valEmbedding component read p
    change qrimBaseTag old g.vertices (issued input).2.length tag (g.vertices+rank.val) = 1-tag
    exact qrimBaseTag_column old _ _ tag _ (Nat.le_add_right _ _) (Nat.add_lt_add_left rank.isLt _)
  · let rank := C.numberedQrimReturnRank input Fin.valEmbedding Fin.valEmbedding component read e
    change qrimBaseTag old g.vertices (issued input).2.length tag
      (g.vertices+(issued input).2.length+(j.val+4*rank.val)) = tag
    exact qrimBaseTag_cut old _ _ tag _ (Nat.le_add_right _ _)

include read in
/-- Both ends of the actual typed crossing use the existing private
or clipped addresses on the original numbered columns. -/
theorem actualQrimGate_tags (old : ℕ → Fin 2) (tag : Fin 2)
    (old_read : ∀ v : Fin g.vertices, old v.val = qrimOldTag column tag v)
    (d : QrimReturnDart C.activeReturns) (i : Fin 4) :
    qrimBaseTag old g.vertices (issued input).2.length tag
      ((qrimNumberedCrossingPortsProgram.run
        (qrimCouponLayout g.vertices (issued input),bodyPortNumber Fin.valEmbedding d.val)).getD i.val 0) =
      qrimTemplateSort tag i.val := by
  let chart := C.numberedQrimSharedSiteEquiv (Equiv.refl _) Fin.valEmbedding input component read
  let readTag := qrimBaseTag old g.vertices (issued input).2.length tag
  have key : (chart (C.numberedQrimSharedCoupon d i)).val =
      ((qrimNumberedCrossingPortsProgram.run
        (qrimCouponLayout g.vertices (issued input),bodyPortNumber Fin.valEmbedding d.val)).getD i.val 0) :=
    C.numberedQrimSharedSiteEquiv_coupon_at (Equiv.refl _) Fin.valEmbedding input component read d i
  calc
    _ = readTag ((chart (C.numberedQrimSharedCoupon d i)).val) := congrArg readTag key.symm
    _ = C.sharedQrimTag tag (C.numberedQrimSharedCoupon d i) :=
      C.qrimBaseTag_atSharedSite input component read old tag old_read _
    _ = _ := by
      rw [qrimTemplateSort_atPort]
      rcases d with ⟨⟨e,side⟩,live⟩
      cases side <;> fin_cases i <;> rfl

end QrimPlacedRows

end SymPlGH.TwoSorted
