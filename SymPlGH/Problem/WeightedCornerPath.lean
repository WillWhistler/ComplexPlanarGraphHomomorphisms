module

public import SymPlGH.Problem.Marked.MarkedBoundaryReadout
public import SymPlGH.Problem.Source.SourceSchurCapGramWitness
public import PlanarHom.FisherLeafAttachments
public import PlanarHom.TypedMixedPhysicalAvailabilityGram

/-!
# A two-leg corner with one private loop

The loop has its own typed label at the middle vertex. The two terminals
remain cofacial, so the path can replace a single query edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.PrescribedDomains PlanarHom.TypedBipartiteContext
open PlanarHom.MultiGraph PlanarHom.TypedGadgetAppend
open scoped BigOperators Classical Matrix

def weightedCornerLoops : Fin 1 → Bool ⊕ Fin 1 :=
  Sum.inr

/-- The two path edges and the private loop, in that order. -/
def weightedCornerPath : TwoTerminal (Fin 1) (Fin 3) :=
  (addIndexedLoops crossGramPath weightedCornerLoops).reindex (Equiv.refl _) finSumFinEquiv

@[simp] theorem weightedCornerPath_src (e : Fin 3) :
    weightedCornerPath.src e = (![.inl false, .inr 0, .inr 0] : Fin 3 → Bool ⊕ Fin 1) e := by
  fin_cases e <;> rfl

@[simp] theorem weightedCornerPath_dst (e : Fin 3) :
    weightedCornerPath.dst e = (![.inr 0, .inl true, .inr 0] : Fin 3 → Bool ⊕ Fin 1) e := by
  fin_cases e <;> rfl

private def weightedCornerMarkedEdges : ((Fin 2 ⊕ Unit) ⊕ Fin 1) ≃ Fin 3 ⊕ Unit :=
  (Equiv.sumAssoc (Fin 2) Unit (Fin 1)).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      ((Equiv.sumAssoc (Fin 2) (Fin 1) Unit).symm.trans
        (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))))

theorem weightedCornerPath_planar : TwoTerminal.PlanarEdgeGadget weightedCornerPath := by
  obtain ⟨_, face⟩ := crossGramPath_planar
  have plane : (crossGramPath.withEdge (.inl false) (.inl true)).Planar :=
    face.withEdge_planar (by simp)
  let i : IncidenceEquiv
      ((crossGramPath.withEdge (.inl false) (.inl true)).addIndexedLoops weightedCornerLoops)
      (weightedCornerPath.withEdge (.inl false) (.inl true)) := {
    vertex := Equiv.refl _
    edge := weightedCornerMarkedEdges
    src_eq := by
      rintro ((e | ⟨⟩) | k)
      · fin_cases e <;> rfl
      · rfl
      · fin_cases k
        rfl
    dst_eq := by
      rintro ((e | ⟨⟩) | k)
      · fin_cases e <;> rfl
      · rfl
      · fin_cases k
        rfl
  }
  exact SymPlGH.planarEdgeGadget_of_withEdge_planar _ (i.planar_iff.mp (plane.addIndexedLoops _))

theorem weightedCornerPath_placements {bt dt : ℕ} (B : Fin bt → Fin dt → Fin dt → Prop)
    (forward backward loop : Fin bt) (tag centre : Fin dt)
    (left : B forward tag centre) (right : B backward centre tag) (atCentre : B loop centre centre) :
    ∀ e : Fin 3, B (![forward, backward, loop] e)
      (TwoTerminal.extend tag tag (fun _ => centre) (weightedCornerPath.src e))
      (TwoTerminal.extend tag tag (fun _ => centre) (weightedCornerPath.dst e)) := by
  intro e
  fin_cases e
  · simpa [TwoTerminal.extend] using left
  · simpa [TwoTerminal.extend] using right
  · simpa [TwoTerminal.extend] using atCentre

/-- One incidence loop contributes one diagonal table factor at the
hidden colour. -/
theorem coloredDomainInteraction_weightedCornerPath {K : Type} [Field K] {q bt dt : ℕ}
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (D : Fin dt → Set (Fin q))
    (forward backward loop : Fin bt) (centre : Fin dt) (i j : Fin q) :
    coloredDomainInteraction weightedCornerPath ![forward, backward, loop] (fun _ => centre) M D i j =
      ∑ x : D centre, M forward i x.val * M loop x.val x.val * M backward x.val j := by
  unfold coloredDomainInteraction
  refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin q)) _
    (fun x => indicator (D centre) x * (M forward i x * M loop x x * M backward x j))
    (fun η => ?_)).trans (sum_indicator_domain _ _)
  simp only [Fin.prod_univ_one, Fin.prod_univ_three, weightedCornerPath_src, weightedCornerPath_dst,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  change indicator (D centre) (η 0) *
      (M forward i (η 0) * M backward (η 0) j * M loop (η 0) (η 0)) =
    indicator (D centre) (η 0) *
      (M forward i (η 0) * M loop (η 0) (η 0) * M backward (η 0) j)
  ac_rfl

end SymPlGH.TwoSorted
