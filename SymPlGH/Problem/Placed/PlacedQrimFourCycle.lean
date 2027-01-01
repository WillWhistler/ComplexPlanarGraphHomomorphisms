module

public import SymPlGH.Problem.PhysicalQrimFourCycle
public import SymPlGH.Problem.Ordinary.OrdinaryFourCycleGraph
public import SymPlGH.Problem.Ordered.OrderedPortStemDrawing
public import SymPlGH.Problem.TypedBoundaryPadding

/-!
# The placed typed P–Q crossing

Place the original alternating square in its common ordered drawing.
At each old exposed pin put the literal paid mask on a new stem.
The new exposed cyclic order is column, row, column, row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph unitInterval
open PlanarCounting.Statement (ExactFieldPresentation toPlanarHomGraph)
open SymPlGH.TwoSorted.AllBoundaryFourCycle (plane ports plane_ordered)
open scoped Classical BigOperators Matrix

def qrimSquareSource : Fin 4 → Fin 4 := ![1,3,3,1]
def qrimSquareTarget : Fin 4 → Fin 4 := ![0,0,2,2]

def qrimSquare : PlanarHom.MultiGraph (Fin 4 ⊕ Empty) (Fin 4) where
  src e := .inl (qrimSquareSource e)
  dst e := .inl (qrimSquareTarget e)

def qrimSquareCopies (h : ℕ) (e : Fin 4) : ℕ := ![1,h-1,1,h-1] e

/-- The same fixed four-cycle, with literal parallel occurrences on each
conjugate side and the four new pins on the original ordered stems. -/
def qrimCrossingGraph (h : ℕ) :
    PlanarHom.MultiGraph (Fin 4 ⊕ (Fin 4 ⊕ Empty)) ((Σ e, Fin (qrimSquareCopies h e)) ⊕ Fin 4) :=
  portStemGraph (qrimSquare.replicateOccurrences (qrimSquareCopies h))

private abbrev oldSquare := toPlanarHomGraph (plane.val.toGraph (Classical.choose plane.property))

private def squareSites : (Fin 2 ⊕ Fin 2) ≃ (Fin 4 ⊕ Empty) := by
  let e := Equiv.ofBijective ports ⟨ports.injective, by
    rintro (i | i) <;> fin_cases i
    · exact ⟨1,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩⟩
  exact e.symm.trans (Equiv.sumEmpty (Fin 4) Empty).symm

private theorem squareSites_symm (i : Fin 4) : squareSites.symm (.inl i) = ports i := rfl

private theorem squareSites_at (i : Fin 4) : squareSites (ports i) = .inl i := by
  rw [← squareSites_symm i, Equiv.apply_symm_apply]

private def squareIncidence : IncidenceEquiv oldSquare qrimSquare where
  vertex := squareSites
  edge := Equiv.refl _
  src_eq e := by
    have old : oldSquare.src e = ports (qrimSquareSource e) := by fin_cases e <;> rfl
    exact (squareSites_at (qrimSquareSource e)).symm.trans (congrArg squareSites old.symm)
  dst_eq e := by
    have old : oldSquare.dst e = ports (qrimSquareTarget e) := by fin_cases e <;> rfl
    exact (squareSites_at (qrimSquareTarget e)).symm.trans (congrArg squareSites old.symm)

private theorem exists_qrimSquareReplicatedDrawing (h : ℕ) :
    Nonempty (OrderedBoundaryDrawing (qrimSquare.replicateOccurrences (qrimSquareCopies h))) := by
  obtain ⟨D, points, inside, axis, order⟩ := plane_ordered
  let G := D.transport squareIncidence
  have pin (i : Fin 4) : G.point (.inl i) = D.point (ports i) := by
    exact congrArg D.point (squareSites_symm i)
  have nonnegative : ∀ v, 0 ≤ (G.point v).2 := fun v => points (squareSites.symm v)
  have curves : ∀ e t, Inside t → 0 < (G.curve e t).2 := fun e => inside e
  obtain ⟨replicated,keep,interior⟩ := G.exists_replicateDrawing_upperHalfPlane nonnegative curves (qrimSquareCopies h)
  refine ⟨⟨replicated, fun i => ?_, ?_, fun v => v.elim, interior⟩⟩
  · rw [keep, pin]
    exact axis i
  · intro i j before
    change (replicated.point (.inl i)).1 < (replicated.point (.inl j)).1
    rw [keep, pin, pin]
    exact order before

/-- A genuine ordered drawing of the placed crossing, with the four
replicated sides and all four mask stems in their literal order. -/
theorem exists_qrimCrossingDrawing (h : ℕ) : Nonempty (OrderedBoundaryDrawing (qrimCrossingGraph h)) := by
  obtain ⟨D⟩ := exists_qrimSquareReplicatedDrawing h
  exact ⟨D.portStems⟩

/-- All edge labels are indices of one existing paid palette. -/
def qrimCrossingLabels {count : ℕ} (cross p q : Fin count) (h : ℕ) :
    ((Σ e, Fin (qrimSquareCopies h e)) ⊕ Fin 4) → Fin count :=
  Sum.elim (fun _ => cross) (fun k => ![q,p,q,p] k)

def qrimCrossingShore (tag : Fin 2) : Fin 4 → Fin 2 := ![1-tag,tag,1-tag,tag]

/-- The declared shore of every physical exterior pin and every saved
square vertex is its original ordered shore. -/
def qrimCrossingSort (tag : Fin 2) : Fin 4 ⊕ (Fin 4 ⊕ Empty) → Fin 2 :=
  Sum.elim (qrimCrossingShore tag) (Sum.elim (qrimCrossingShore tag) Empty.elim)

/-- Every crossing edge label is allowed by the policy at its endpoint sorts. -/
theorem qrimCrossingLabels_placed {count : ℕ} (policy : Fin count → Fin 2 → Fin 2 → Prop)
    (cross p q : Fin count) (tag : Fin 2) (h : ℕ) (crossAt : policy cross tag (1-tag))
    (pAt : policy p tag tag) (qAt : policy q (1-tag) (1-tag))
    (e : (Σ k, Fin (qrimSquareCopies h k)) ⊕ Fin 4) :
    policy (qrimCrossingLabels cross p q h e) (qrimCrossingSort tag ((qrimCrossingGraph h).src e))
      (qrimCrossingSort tag ((qrimCrossingGraph h).dst e)) := by
  rcases e with ⟨e,k⟩ | k
  · fin_cases e <;> exact crossAt
  · fin_cases k
    · exact qAt
    · exact pAt
    · exact qAt
    · exact pAt

namespace TwinPhaseCompletionData

open SymPlGH.TypedPendant PlanarHom.HomogeneousSourceOrientation SymPlGH.Core

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

local notation "Dom" => crossDomains l r
local notation "Colour" => Fin (l+r)

private abbrev CycleAssignment (tag : Fin 2) := Dom (1-tag) × Dom (1-tag) × Dom tag × Dom tag

private def squarePrivateColours {tag : Fin 2} (x : CycleAssignment (l:=l) (r:=r) tag) :
    Fin 4 ⊕ Empty → Colour :=
  Sum.elim ![x.1.val,x.2.2.1.val,x.2.1.val,x.2.2.2.val] Empty.elim

private def squarePrivateEquiv (tag : Fin 2) :
    CycleAssignment (l:=l) (r:=r) tag ≃
      {a : Fin 4 ⊕ Empty → Colour // ∀ v, nativeColourTag (a v) = qrimCrossingSort tag (.inr v)} where
  toFun x := ⟨squarePrivateColours x, by
    rintro (k | empty)
    · fin_cases k
      · exact (nativeColourTag_eq_iff _ _).mpr x.1.property
      · exact (nativeColourTag_eq_iff _ _).mpr x.2.2.1.property
      · exact (nativeColourTag_eq_iff _ _).mpr x.2.1.property
      · exact (nativeColourTag_eq_iff _ _).mpr x.2.2.2.property
    · exact empty.elim⟩
  invFun a := ⟨⟨a.val (.inl 0),(nativeColourTag_eq_iff _ _).mp (a.property (.inl 0))⟩,
    ⟨a.val (.inl 2),(nativeColourTag_eq_iff _ _).mp (a.property (.inl 2))⟩,
    ⟨a.val (.inl 1),(nativeColourTag_eq_iff _ _).mp (a.property (.inl 1))⟩,
    ⟨a.val (.inl 3),(nativeColourTag_eq_iff _ _).mp (a.property (.inl 3))⟩⟩
  left_inv _ := rfl
  right_inv a := by
    apply Subtype.ext
    funext v
    rcases v with k | empty
    · fin_cases k <;> rfl
    · exact empty.elim

set_option backward.isDefEq.respectTransparency false in
/-- Read the actual placed graph on the original ordered domains and the
same paid table labels. The four fresh private pins have their exact
original shore types. The fixed graph evaluates to the previously calibrated
physical four-cycle without an additional normalization. -/
theorem physicalQrimFourCycle_readPlaced {count : ℕ} (M : Fin count → Matrix Colour Colour F.K)
    (cross p s : Fin count) (native : ∀ x y, M cross x y = D.nativeTable x y)
    (tag : Fin 2) (h : ℕ) (a : Dom tag) (i : Dom (1-tag)) (b : Dom tag) (j : Dom (1-tag)) :
    typedBoundaryGraphValue (qrimCrossingGraph h) (M ∘ qrimCrossingLabels cross p s h)
        nativeColourTag (qrimCrossingSort tag) ![i.val,a.val,j.val,b.val] =
      D.physicalQrimFourCycle tag (M p) (M s) h a i b j := by
  let pins : Fin 4 → Colour := ![i.val,a.val,j.val,b.val]
  let G := qrimCrossingGraph h
  let W := M ∘ qrimCrossingLabels cross p s h
  let allowed (f : Fin 4 ⊕ Empty → Colour) := ∀ v, nativeColourTag (f v) = qrimCrossingSort tag (.inr v)
  let _ : DecidablePred allowed := fun _ => Classical.propDecidable _
  let entry (f : Fin 4 ⊕ Empty → Colour) :=
    ∏ e, W e (Sum.elim pins f (G.src e)) (Sum.elim pins f (G.dst e))
  have fits (k : Fin 4) : nativeColourTag (pins k) = qrimCrossingSort tag (.inl k) := by
    fin_cases k
    · exact (nativeColourTag_eq_iff _ _).mpr i.property
    · exact (nativeColourTag_eq_iff _ _).mpr a.property
    · exact (nativeColourTag_eq_iff _ _).mpr j.property
    · exact (nativeColourTag_eq_iff _ _).mpr b.property
  change typedBoundaryGraphValue G W nativeColourTag (qrimCrossingSort tag) pins = _
  rw [typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits]
  calc
    _ = ∑ f : {f // allowed f}, entry f.val := by
      refine (?_ : _ = ∑ f, @ite F.K (allowed f) (Classical.propDecidable _) (entry f) 0).trans
        (finite_predicate_sum allowed entry)
      refine Finset.sum_congr (Finset.ext fun f => by simp only [Finset.mem_univ]) fun f _ => ?_
      by_cases good : allowed f
      · simp only [ite_eq_left good]
        have indicators : (∏ v : Fin 4 ⊕ Empty,
            @ite F.K (nativeColourTag (f v) = qrimCrossingSort tag (.inr v)) (Classical.propDecidable _) 1 0) = 1 := by
          exact Finset.prod_eq_one (fun v _ => ite_eq_left (good v))
        exact (congrArg (· * entry f) indicators).trans (one_mul _)
      · obtain ⟨v, bad⟩ := not_forall.mp (show ¬ ∀ v, nativeColourTag (f v) = qrimCrossingSort tag (.inr v) from good)
        have zero : (∏ v : Fin 4 ⊕ Empty,
            @ite F.K (nativeColourTag (f v) = qrimCrossingSort tag (.inr v)) (Classical.propDecidable _) 1 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right bad)
        exact ((congrArg (· * entry f) zero).trans (zero_mul _)).trans (ite_eq_right good).symm
    _ = ∑ x : CycleAssignment (l:=l) (r:=r) tag, entry (squarePrivateColours x) :=
      (Fintype.sum_equiv (squarePrivateEquiv tag) _ _ (fun _ => rfl)).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, physicalQrimFourCycle]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      simp only [entry,W,G,qrimCrossingGraph,qrimCrossingLabels,portStemGraph,
        Fintype.prod_sum_type,Fintype.prod_sigma,PlanarHom.MultiGraph.replicateOccurrences,
        qrimSquare,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,native]
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fin.prod_univ_four]
      change (D.nativeTable u.val x.val ^ 1 * D.nativeTable v.val x.val ^ (h-1) *
          D.nativeTable v.val y.val ^ 1 * D.nativeTable u.val y.val ^ (h-1)) *
        (M s i.val x.val * M p a.val u.val * M s j.val y.val * M p b.val v.val) = _
      simp only [pow_one]
      ac_rfl

end TwinPhaseCompletionData

end SymPlGH.TwoSorted
