module

public import SymPlGH.Problem.CopyVertexGraph
public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceNumbering
public import SymPlGH.Problem.Marked.MarkedBoundaryCurrent
public import SymPlGH.Problem.TwoSorted.TwoSortedPeriodicBundle
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge

/-!
# A bundled star with one marked centre

The ordered star uses the COPY drawing. Each spoke may
have its own bundle width, and the centre may carry any legal
field word. The same graph serves both an unmarked four-leg star
and a masked two-leg radial path.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MarkedBundledStar

open SymPlGH PlanarHom.MultiGraph
open PlanarCounting.Statement (toPlanarHomGraph fromPlanarHomGraph_isPlane)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

abbrev MarkedMarkedBundledStar.code (n : ℕ) : GraphCode := ⟨n,1,List.ofFn fun i : Fin n => (i.val,0)⟩
open MarkedMarkedBundledStar

def MarkedMarkedBundledStar.edgeIndex (n : ℕ) : Fin (code n).edges.length ≃ Fin n := finCongr List.length_ofFn

theorem MarkedMarkedBundledStar.ends (n : ℕ) (e : Fin (code n).edges.length) :
    (code n).edges.get e = ((edgeIndex n e).val,0) := by
  simp [code,edgeIndex]

theorem MarkedMarkedBundledStar.valid (n : ℕ) : (code n).Valid := by
  intro e
  rw [ends]
  exact ⟨(edgeIndex n e).isLt,Nat.zero_lt_one⟩

def MarkedMarkedBundledStar.number (n : ℕ) : IncidenceEquiv (copyVertexGraph n) (toPlanarHomGraph ((code n).toGraph (valid n))) where
  vertex := (Equiv.refl (Fin n)).sumCongr ⟨fun _ => 0,fun _ => (),fun _ => Subsingleton.elim _ _,fun _ => Subsingleton.elim _ _⟩
  edge := (edgeIndex n).symm
  src_eq i := by
    apply congrArg Sum.inl
    apply Fin.ext
    change ((code n).edges.get ((edgeIndex n).symm i)).1 = i.val
    rw [ends,Equiv.apply_symm_apply]
  dst_eq i := by
    change Sum.inr _ = Sum.inr _
    exact congrArg Sum.inr (Subsingleton.elim _ _)

abbrev MarkedMarkedBundledStar.ports (n : ℕ) : Fin n ↪ ShoreVertices (code n) := ⟨Sum.inl,Sum.inl_injective⟩

def MarkedMarkedBundledStar.frameDrawing (n : ℕ) := ((copyVertexOrderedDrawing n).drawing).transport (number n)

abbrev MarkedMarkedBundledStar.frame (n : ℕ) : PlaneInput :=
  ⟨code n,valid n,fromPlanarHomGraph_isPlane ⟨frameDrawing n⟩⟩

theorem MarkedMarkedBundledStar.frame_ordered (n : ℕ) : (frame n).HasOrderedBoundary (ports n) := by
  let D := copyVertexOrderedDrawing n
  refine ⟨frameDrawing n,?_,?_,?_,?_⟩
  · intro v
    change 0 ≤ (D.drawing.point ((number n).vertex.symm v)).2
    cases (number n).vertex.symm v with
    | inl i => exact (D.boundaryAxis i).ge
    | inr i => exact (D.privateVertices i).le
  · intro e t ht
    exact D.privateCurves ((number n).edge.symm e) t ht
  · exact D.boundaryAxis
  · exact D.boundaryOrder

def numberedCount {n : ℕ} (width : Fin n → ℕ) : Fin (code n).edges.length → ℕ :=
  width ∘ edgeIndex n

abbrev MarkedMarkedBundledStar.plane {n : ℕ} (width : Fin n → ℕ) : PlaneInput :=
  (frame n).replicateEdgeOccurrences (numberedCount width)

private theorem leftDegree {n : ℕ} (width : Fin n → ℕ) (i : Fin n) :
    (plane width).val.leftDegree i = width i := by
  change ((code n).replicateEdgeOccurrences (numberedCount width)).leftDegree i = _
  rw [GraphCode.leftDegree_replicateEdgeOccurrences,Finset.sum_filter,
    ← (edgeIndex n).symm.sum_comp]
  calc
    _ = ∑ e : Fin n, if e = i then width e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      have atEdge := congrArg Prod.fst (ends n ((edgeIndex n).symm e))
      rw [Equiv.apply_symm_apply] at atEdge
      change (if ((code n).edges.get ((edgeIndex n).symm e)).1 = i.val then
        numberedCount width ((edgeIndex n).symm e) else 0) = _
      simp only [atEdge,numberedCount,Function.comp_apply,Equiv.apply_symm_apply,Fin.val_inj]
    _ = _ := by simp

theorem MarkedMarkedBundledStar.rightDegree {n : ℕ} (width : Fin n → ℕ) (j : Fin 1) :
    (plane width).val.rightDegree j = ∑ i, width i := by
  have zero : j.val = 0 := by omega
  change ((code n).replicateEdgeOccurrences (numberedCount width)).rightDegree j = _
  rw [GraphCode.rightDegree_replicateEdgeOccurrences,Finset.sum_filter,← (edgeIndex n).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  have atEdge := congrArg Prod.snd (ends n ((edgeIndex n).symm e))
  change (if ((code n).edges.get ((edgeIndex n).symm e)).2 = j.val then
    numberedCount width ((edgeIndex n).symm e) else 0) = _
  simp only [atEdge,zero,ite_true,numberedCount,Function.comp_apply,Equiv.apply_symm_apply]

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

/-- The sole private vertex has exactly the sum of the spoke
widths as its degree. -/
def gadget {n : ℕ} (width : Fin n → ℕ) (marks : List (Fin P.rightFields.length))
    (neutral : (marks.map R.right_grade).sum ≡ ∑ i, width i [MOD R.rightOrder]) :
    ResidueBoundaryGadget R (fun _ : Fin n => false) where
  input := ⟨plane width,fun _ => [],fun _ => marks⟩
  ports := ports n
  typed := fun _ => rfl
  ordered := (frame_ordered n).replicateEdgeOccurrences _ (numberedCount width)
  legal := by
    constructor
    · intro i privateSite
      exact (privateSite ⟨i,rfl⟩).elim
    · intro j _
      change Fin 1 at j
      change (marks.map R.right_grade).sum ≡ (plane width).val.rightDegree j [MOD R.rightOrder]
      rwa [rightDegree]

/-- If the marks are neutral, the left component of the port current of the bundled star at port
    `i` is `width i`. -/
theorem portDegree {n : ℕ} (width : Fin n → ℕ) (marks : List (Fin P.rightFields.length))
    (neutral : (marks.map R.right_grade).sum ≡ ∑ i, width i [MOD R.rightOrder]) (i : Fin n) :
    ((gadget R width marks neutral).portCurrent i).1 = (width i : ZMod R.leftOrder) := by
  change ((plane width).val.leftDegree i : ZMod R.leftOrder) -
    (([] : List (Fin P.leftFields.length)).map R.left_grade).sum = _
  rw [List.map_nil,List.sum_nil,Nat.cast_zero,sub_zero,leftDegree]

/-- At an ordered row assignment, the only free colour is that
of the marked centre. The copy count appears as the literal
exponent on each entry of the physical interaction. -/
theorem tensor_eq_sum {n : ℕ} (width : Fin n → ℕ) (marks : List (Fin P.rightFields.length))
    (neutral : (marks.map R.right_grade).sum ≡ ∑ i, width i [MOD R.rightOrder]) (pins : Fin n → Fin l) :
    (gadget R width marks neutral).tensor (fun i => Sum.inl (pins i)) =
      ∑ b : Fin r, gradedProductTable P.rightFields marks b * ∏ i, P.block (pins i) b ^ width i := by
  let G := gadget R width marks neutral
  let g : PlaneInput := plane width
  let f : PlaneInput := frame n
  let pin (i : Fin n) (x : Fin l) : P.field.K := if x = pins i then 1 else 0
  let field (_ : Fin 1) := gradedProductTable P.rightFields marks
  rw [G.tensor_inl_eq_of_ports (Equiv.refl (Fin n)) (fun _ => rfl) pins]
  unfold FieldedInput.pinnedValue
  have leftPin (i : Fin n) (x : Fin l) :
      pinnedMarkWeight P.leftFields.get ([] : List (Fin P.leftFields.length)) (some (pins i)) x = pin i x := by
    simp [pinnedMarkWeight,pin]
  have rightPin (j : Fin 1) (y : Fin r) :
      pinnedMarkWeight P.rightFields.get marks none y = field j y := by
    simp [pinnedMarkWeight,field,gradedProductTable_apply]
  change weightedEdgeTableValue g.val (Classical.choose g.property) (fun _ => P.block)
    (fun i x => pinnedMarkWeight P.leftFields.get [] (some (pins i)) x)
    (fun j y => pinnedMarkWeight P.rightFields.get marks none y) = _
  have weights : weightedEdgeTableValue g.val (Classical.choose g.property) (fun _ => P.block)
      (fun i x => pinnedMarkWeight P.leftFields.get [] (some (pins i)) x)
      (fun j y => pinnedMarkWeight P.rightFields.get marks none y) =
      weightedEdgeTableValue g.val (Classical.choose g.property) (fun _ => P.block) pin field := by
    congr 1
    · funext i x
      exact leftPin i x
    · funext j y
      exact rightPin j y
  first | rw [weights,weightedEdgeTableValue_replicateEdgeOccurrences f (numberedCount width)] | (rw [weights]; dsimp only; rw [weightedEdgeTableValue_replicateEdgeOccurrences f (numberedCount width)])
  have edgeProd (a : Fin n → Fin l) (b : Fin 1 → Fin r) :
      (∏ e : Fin f.val.edges.length, P.block
        (a ⟨(f.val.edges.get e).1, ((Classical.choose f.property) e).1⟩)
        (b ⟨(f.val.edges.get e).2, ((Classical.choose f.property) e).2⟩) ^ numberedCount width e) =
        ∏ i, P.block (a i) (b 0) ^ width i := by
    apply Fintype.prod_equiv (edgeIndex n)
    intro e
    have atLeft : (⟨(f.val.edges.get e).1, ((Classical.choose f.property) e).1⟩ : Fin n) =
        edgeIndex n e := Fin.ext (congrArg Prod.fst (ends n e))
    have atRight : (⟨(f.val.edges.get e).2, ((Classical.choose f.property) e).2⟩ : Fin 1) = 0 :=
      Subsingleton.elim _ _
    rw [atLeft,atRight]
    rfl
  unfold weightedEdgeTableValue
  simp only [edgeProd,pin,Fintype.prod_ite_zero,Finset.prod_const_one,← funext_iff]
  rw [Finset.sum_eq_single pins]
  · apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin r))
    intro y
    simp [field,Equiv.funUnique_apply]
    ac_rfl
  · intro a _ ne
    simp [ne]
  · simp

end SymPlGH.TwoSorted.MarkedBundledStar
