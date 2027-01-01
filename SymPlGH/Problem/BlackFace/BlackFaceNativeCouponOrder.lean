module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeMeasuredSocket
public import SymPlGH.Problem.NativeSeam.NativeSeamPieceReindex
public import SymPlGH.Problem.Marked.MarkedDihedralBoundary

/-!
# Put each original checkerboard coupon at its measured cut

A witnessed coupon whose exterior word reads the compiled
successor can follow the measured circle order at that row.
The reindexing preserves every original named port and mark.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open PlanarHom.CirclePoleChart PlanarHom.RadialPottsAssemblyGeometry
open SymPlGH.TwoSorted SymPlGH.Source SymPlGH.Bridge.RotationWheel
open scoped Classical

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)

local notation "Coupon" => CheckerboardNativeCoupon input success seed
local notation "Socket" => CheckerboardNativeSocket input success seed
local notation "Rows" => checkerboardNativeRotationRows input success seed

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (c : CheckerboardNativeCoupon input success seed)
    (G : NativeOrderedRailPiece R (CheckerboardNativeSocket input success seed c)
      (checkerboardNativeWireShore input success ∘ checkerboardNativeSocketWire input success seed c))

/-- One traversal of the literal physical port word reads the
native ribbon successor on the original directed socket numbers. -/
def CheckerboardNativePieceReadsRotation : Prop :=
  let address := checkerboardNativeSocketDart input success seed c ∘ G.order
  Function.Semiconj address (finRotate G.width) (Rows).rotation ∨
    Function.Semiconj address (finRotate G.width).symm (Rows).rotation

private theorem inverse_semiconj {A B : Type} {f : A → B}
    {p : Equiv.Perm A} {q : Equiv.Perm B} (links : Function.Semiconj f p q) :
    Function.Semiconj f p.symm q.symm := by
  intro i
  apply q.injective
  rw [Equiv.apply_symm_apply]
  have read := links (p.symm i)
  rw [Equiv.apply_symm_apply] at read
  exact read.symm

private theorem cast_step {m n : ℕ} (same : m = n) (i : Fin m) :
    finCongr same (finRotate m i) = finRotate n (finCongr same i) := by
  subst n
  rfl

private theorem cast_previous {m n : ℕ} (same : m = n) (i : Fin m) :
    finCongr same ((finRotate m).symm i) = (finRotate n).symm (finCongr same i) := by
  subst n
  rfl

variable {d : PolygonalDrawing (graph (checkerboardNativeRotationRows input success seed))}
    {D : d.TwoSidedStripData} {positive : Bool}
    {rays : Dart (Edge (CheckerboardNativeWire input success)) → Plane}
    {F : ∀ a, D.EndpointFan positive a (rays a)}
    (clip : CircleClipping F (ContinuousMap.id unitInterval))
    (H : HostFanChart F (.inr c))

include clip in
/-- At any measured cut the original coupon can be reindexed to
match the exact metric socket order. The local graph stays fixed. -/
theorem checkerboardNativePiece_exists_cut_order
    (reads : CheckerboardNativePieceReadsRotation input success seed c G) :
    ∃ e : Equiv.Perm (Fin G.width), ∃ ordered :
        G.gadget.input.graph.HasOrderedBoundary (e.toEmbedding.trans G.gadget.ports),
      StrictMono (fun i => height H.pole
        (checkerboardNativeWheelSocketDirection input success seed F c ((G.reindex e ordered).order i))) := by
  obtain ⟨rank,sorted,increasing,fit,orient⟩ := measured_original_row Rows clip H
  let originalRow := rowPort Rows c
  let socket := checkerboardNativeHostSocket input success seed c
  let read := (G.order.trans socket).trans originalRow.symm
  have size : G.width = ((Rows).row c).length := by
    simpa only [Fintype.card_fin] using Fintype.card_congr read
  let cast := finCongr size
  let measured := (read.trans rank).trans cast.symm
  have read_row {step : Equiv.Perm (Fin G.width)}
      (reads : Function.Semiconj (checkerboardNativeSocketDart input success seed c ∘ G.order)
        step (Rows).rotation) : Function.Semiconj read step (finRotate ((Rows).row c).length) := by
    intro i
    apply originalRow.injective
    change originalRow (originalRow.symm (socket (G.order (step i)))) =
      originalRow (finRotate ((Rows).row c).length (originalRow.symm (socket (G.order i))))
    rw [Equiv.apply_symm_apply,rowPort_succ,Equiv.apply_symm_apply]
    exact Subtype.ext (reads i)
  have readsRow : Function.Semiconj read (finRotate G.width) (finRotate ((Rows).row c).length) ∨
      Function.Semiconj read (finRotate G.width) (finRotate ((Rows).row c).length).symm :=
    reads.elim (fun forward => Or.inl (read_row forward))
      (fun backward => Or.inr (inverse_semiconj (read_row backward)))
  have step : Function.Semiconj measured (finRotate G.width) (finRotate G.width) ∨
      Function.Semiconj measured (finRotate G.width) (finRotate G.width).symm := by
    rcases readsRow with forward | backward <;> rcases orient with same | reflected
    · left
      intro i
      change finCongr size.symm (rank (read (finRotate G.width i))) =
        finRotate G.width (finCongr size.symm (rank (read i)))
      rw [forward i,same (read i),cast_step]
    · right
      intro i
      change finCongr size.symm (rank (read (finRotate G.width i))) =
        (finRotate G.width).symm (finCongr size.symm (rank (read i)))
      rw [forward i,reflected (read i),cast_previous]
    · right
      intro i
      change finCongr size.symm (rank (read (finRotate G.width i))) =
        (finRotate G.width).symm (finCongr size.symm (rank (read i)))
      rw [backward i,inverse_semiconj same (read i),cast_previous]
    · left
      intro i
      change finCongr size.symm (rank (read (finRotate G.width i))) =
        finRotate G.width (finCongr size.symm (rank (read i)))
      rw [backward i,inverse_semiconj reflected (read i),Equiv.symm_symm,cast_step]
  let e := measured.symm
  let ordered := G.gadget.ordered.reindex_dihedral e (semiconj_finRotate_symm measured step)
  refine ⟨e,ordered,?_⟩
  have atCut (i : Fin G.width) :
      height H.pole (checkerboardNativeWheelSocketDirection input success seed F c ((G.reindex e ordered).order i)) =
        sorted (cast i) := by
    let old := e i
    change height H.pole (checkerboardNativeWheelSocketDirection input success seed F c (G.order old)) = _
    have number : cast.symm (rank (read old)) = i := measured.apply_symm_apply i
    have matchRank : rank (read old) = cast i := (cast.symm.eq_symm_apply).mpr number
    have oldPort : originalRow (read old) = socket (G.order old) := originalRow.apply_symm_apply _
    rw [← checkerboardNativeMeasuredSocket_height input success seed c H,← oldPort]
    exact (fit (read old)).symm.trans (congrArg sorted matchRank)
  intro i j before
  change height H.pole (checkerboardNativeWheelSocketDirection input success seed F c ((G.reindex e ordered).order i)) <
    height H.pole (checkerboardNativeWheelSocketDirection input success seed F c ((G.reindex e ordered).order j))
  rw [atCut i,atCut j]
  exact increasing before

end SymPlGH.Record
