module

public import SymPlGH.Problem.Qrim.QrimReturnClipping
public import SymPlGH.Problem.Placed.PlacedBoundaryCopies

/-!
# Glue every paid crossing to the original subdivided return body

The two row ports are the existing old cut vertices. The two
column ports and the four internal vertices are new. Both
crossings of an old loop use disjoint copies and distinct cuts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open Set Kasteleyn
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}

def splitPins : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun := ![.inr 0,.inl 1,.inr 1,.inl 0]
  invFun := Sum.elim ![3,1] ![0,2]
  left_inv d := by fin_cases d <;> rfl
  right_inv d := by rcases d with i | i <;> fin_cases i <;> rfl

/-- Rows become the shared boundary, while the exact two
column pins stay first within the new part of the copy. -/
def qrimReturnSites :
    (Fin 4 ⊕ (Fin 4 ⊕ Empty)) ≃ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 4 ⊕ Empty))) :=
  (splitPins.sumCongr (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)

/-- The crossing coupon of height `h` with its sites renamed as return sites. -/
def qrimReturnCoupon (h : ℕ) :=
  (qrimCrossingGraph h).reindex qrimReturnSites (Equiv.refl _)

/-- The darts of the active return edges. -/
abbrev QrimReturnDart (active : Finset E) := {d : Dart E // d.1 ∈ active}

def qrimReturnCouponCut (side : Bool) : Fin 2 ↪ Fin 4 :=
  if side then ⟨![0,1],by intro i j same; fin_cases i <;> fin_cases j <;> trivial⟩
  else ⟨![2,3],by intro i j same; fin_cases i <;> fin_cases j <;> trivial⟩

/-- Read the two row pins as the old left and right cut on
their original bearing edge. -/
def qrimReturnCouponPins (A : ExactRibbonAtlas D) (active : Finset E) (d : QrimReturnDart active) :
    Fin 2 ↪ (V ⊕ (qrimReturnCuts A active).Cut) where
  toFun i := .inr (qrimReturnCutAddress A active d.property (qrimReturnCouponCut d.val.2 i))
  inj' := by
    intro i j same
    apply (qrimReturnCouponCut d.val.2).injective
    apply Fin.ext
    exact congrArg (fun key : (qrimReturnCuts A active).Cut => key.2.val) (Sum.inr.inj same)

private theorem array_ports (A : ExactRibbonAtlas D) (active : Finset E)
    (d : QrimReturnDart active) (i : Fin 2) :
    (qrimClippedReturnDrawing A active).point (qrimReturnCouponPins A active d i) =
      qrimReturnPort A d.val (splitPins.symm (.inl i)) := by
  change ((qrimReturnCuts A active).drawing D).point
    (.inr (qrimReturnCutAddress A active d.property (qrimReturnCouponCut d.val.2 i))) = _
  rw [qrimReturnCuts_point]
  rcases d with ⟨⟨e,b⟩,live⟩
  fin_cases i <;> cases b <;> rfl

/-- The actual old body with all return crossing cells glued at
their literal original row sites. The remaining Q connections
are outside this graph. -/
def qrimPaidReturnBody (A : ExactRibbonAtlas D) (active : Finset E) (h : ℕ) :=
  (qrimClippedReturnGraph A active).attachBoundaryCopies (qrimReturnCoupon h)
    (qrimReturnCouponPins A active)

/-- All crossed returns in the same old drawing have their actual
paid cells at the same time. The two original column-port names
are available for attaching the measured rim flanks. -/
theorem exists_qrimPaidReturnBodyDrawing (A : ExactRibbonAtlas D) (active : Finset E) (h : ℕ) :
    ∃ D' : PlaneDrawing (qrimPaidReturnBody A active h),
      (∀ v, D'.point (.inl v) = (qrimClippedReturnDrawing A active).point v) ∧
      (∀ (d : QrimReturnDart active) (upper : Bool),
        D'.point (.inr (d,.inl (if upper then 1 else 0))) =
          qrimReturnPort A d.val (qrimReturnColumnPort upper)) ∧
      D'.support ⊆ (qrimClippedReturnDrawing A active).support ∪ ⋃ d : QrimReturnDart active,
        qrimReturnWindow A d.val := by
  let old := qrimClippedReturnDrawing A active
  let pins := qrimReturnCouponPins A active
  choose raw inWindow onPin _ using fun d : QrimReturnDart active => exists_qrimReturnCrossingPlacement A d.val h
  let ren := (qrimCrossingGraph h).reindexEquiv qrimReturnSites (Equiv.refl _)
  let placed (d : QrimReturnDart active) : PlaneDrawing (qrimReturnCoupon h) := (raw d).transport ren
  have window (d : QrimReturnDart active) : (placed d).support ⊆ qrimReturnWindow A d.val := by
    change ((raw d).transport ren).support ⊆ _
    exact (PlaneDrawing.support_transport (raw d) ren).symm ▸ inWindow d
  have read (i : QrimReturnDart active) (b : Fin 2) : (placed i).point (.inl b) = old.point (pins i b) := by
    change (raw i).point (qrimReturnSites.symm (.inl b)) = _
    exact (onPin i (splitPins.symm (.inl b))).trans (array_ports A active i b).symm
  have overlap (i : QrimReturnDart active) : old.support ∩ (placed i).support ⊆ range (old.point ∘ pins i) := by
    intro p onBoth
    have actual : p ∈ {qrimReturnPort A i.val 3,qrimReturnPort A i.val 1} :=
      (qrimClippedReturnDrawing_window A active i.val i.property).subset ⟨onBoth.1,window i onBoth.2⟩
    rcases mem_insert_iff.mp actual with rfl | last
    · exact ⟨0,array_ports A active i 0⟩
    · exact ⟨1,(array_ports A active i 1).trans (mem_singleton_iff.mp last).symm⟩
  have separate : Pairwise (fun i j : QrimReturnDart active => Disjoint (placed i).support (placed j).support) :=
    fun i j distinct => (qrimReturnWindows_disjoint A (Subtype.val_injective.ne distinct)).mono
      (window i) (window j)
  let joined := old.attachBoundaryCopies placed pins read overlap separate
  refine ⟨joined,fun _ => rfl,?_,?_⟩
  · intro d b
    change (raw d).point (qrimReturnSites.symm (.inr (.inl (if b then 1 else 0)))) = _
    cases b
    · exact onPin d 0
    · exact onPin d 2
  · change joined.support ⊆ _
    rw [old.attachBoundaryCopies_support placed pins read overlap separate]
    intro p hit
    rcases hit with onOld | onCopy
    · exact Or.inl onOld
    · obtain ⟨i,onOwn⟩ := mem_iUnion.mp onCopy
      exact Or.inr (mem_iUnion_of_mem i (window i onOwn))

end SymPlGH.TwoSorted
