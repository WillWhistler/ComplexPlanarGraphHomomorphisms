module

public import SymPlGH.Problem.Marked.MarkedBoundaryCurrent
public import SymPlGH.Problem.Marked.MarkedReflectionDrawing

/-!
# A marked mirror in the original residue palette

Reflect the ordered plane drawing and replace each original edge
by a fixed bundle. Actual negative-grade labels carry the reversed
mark words at each site. Compensated currents are negated.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r}

/-- Physical data for a mirror at one common period of both local
residue moduli. Each replacement uses a label of the original shore. -/
structure MarkedMirrorPlacement (R : ResiduePalette P) where
  period : ℕ
  positive : 0 < period
  leftDivides : R.leftOrder ∣ period
  rightDivides : R.rightOrder ∣ period
  leftLabel : Fin P.leftFields.length → Fin P.leftFields.length
  rightLabel : Fin P.rightFields.length → Fin P.rightFields.length
  left_grade : ∀ m, (R.left_grade (leftLabel m) : ZMod R.leftOrder) = -(R.left_grade m : ZMod R.leftOrder)
  right_grade : ∀ m, (R.right_grade (rightLabel m) : ZMod R.rightOrder) = -(R.right_grade m : ZMod R.rightOrder)

namespace MarkedMirrorPlacement

variable {R : ResiduePalette P} (M : MarkedMirrorPlacement R)

/-- The graph with all edge powers and translated literal marks. -/
def input (G : FieldedInput P) : FieldedInput P where
  graph := G.graph.replicateEdgeOccurrences (fun _ => M.period-1)
  leftMarks := fun i => (G.leftMarks i).map M.leftLabel
  rightMarks := fun i => (G.rightMarks i).map M.rightLabel

private theorem leftDegree (G : FieldedInput P) (i : Fin G.graph.val.leftVertices) :
    (M.input G).graph.val.leftDegree i = G.graph.val.leftDegree i * (M.period-1) := by
  change (G.graph.val.replicateEdgeOccurrences (fun _ => M.period-1)).leftDegree i = _
  rw [GraphCode.leftDegree_replicateEdgeOccurrences, Finset.sum_const,nsmul_eq_mul,GraphCode.leftDegree]
  rfl

private theorem rightDegree (G : FieldedInput P) (i : Fin G.graph.val.rightVertices) :
    (M.input G).graph.val.rightDegree i = G.graph.val.rightDegree i * (M.period-1) := by
  change (G.graph.val.replicateEdgeOccurrences (fun _ => M.period-1)).rightDegree i = _
  rw [GraphCode.rightDegree_replicateEdgeOccurrences,Finset.sum_const,nsmul_eq_mul,GraphCode.rightDegree]
  rfl

include M in
private theorem cast_degree {order : ℕ} (divides : order ∣ M.period) (d : ℕ) :
    ((d * (M.period-1) : ℕ) : ZMod order) = -(d : ZMod order) := by
  have zero := (ZMod.natCast_eq_zero_iff M.period order).mpr divides
  rw [Nat.cast_mul,Nat.cast_sub (Nat.one_le_of_lt M.positive),zero,Nat.cast_one,zero_sub,mul_neg,mul_one]

private theorem cast_wordGrade {A : Type} {n : ℕ} (tag : A → ℕ) (flip : A → A)
    (grade : ∀ m, (tag (flip m) : ZMod n) = -(tag m : ZMod n)) (marks : List A) :
    (((marks.map flip).map tag).sum : ZMod n) = -((marks.map tag).sum : ZMod n) := by
  induction marks with
  | nil => simp
  | cons a tail ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,grade,ih,neg_add]

open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)

/-- The mirror negates vertex currents. -/
theorem vertexCurrent (G : FieldedInput P) (v : ShoreVertices G.graph.val) :
    R.vertexCurrent (M.input G) v = -R.vertexCurrent G v := by
  rcases v with i | j
  · have degree := M.leftDegree G i
    apply Prod.ext
    · change ((M.input G).graph.val.leftDegree i : ZMod R.leftOrder) -
          (((G.leftMarks i).map M.leftLabel).map R.left_grade).sum =
        -((G.graph.val.leftDegree i : ZMod R.leftOrder) - ((G.leftMarks i).map R.left_grade).sum)
      rw [degree,M.cast_degree M.leftDivides,cast_wordGrade R.left_grade M.leftLabel M.left_grade,neg_sub,sub_neg_eq_add]
      ring
    · change ((M.input G).graph.val.leftDegree i : ZMod R.rightOrder) - (0 : ℕ) =
        -((G.graph.val.leftDegree i : ZMod R.rightOrder) - (0 : ℕ))
      rw [degree,M.cast_degree M.rightDivides,Nat.cast_zero,sub_zero,sub_zero]
  · have degree := M.rightDegree G j
    apply Prod.ext
    · change ((M.input G).graph.val.rightDegree j : ZMod R.leftOrder) - (0 : ℕ) =
        -((G.graph.val.rightDegree j : ZMod R.leftOrder) - (0 : ℕ))
      rw [degree,M.cast_degree M.leftDivides,Nat.cast_zero,sub_zero,sub_zero]
    · change ((M.input G).graph.val.rightDegree j : ZMod R.rightOrder) -
          (((G.rightMarks j).map M.rightLabel).map R.right_grade).sum =
        -((G.graph.val.rightDegree j : ZMod R.rightOrder) - ((G.rightMarks j).map R.right_grade).sum)
      rw [degree,M.cast_degree M.rightDivides,cast_wordGrade R.right_grade M.rightLabel M.right_grade,neg_sub,
        sub_neg_eq_add]
      ring

/-- The mirror of an input that satisfies the residue law off a port set satisfies it off the same
    set. -/
theorem law_off_boundary (G : FieldedInput P) (ports : Set (ShoreVertices G.graph.val))
    (legal : R.LawOffBoundary G ports) : R.LawOffBoundary (M.input G) ports := by
  constructor
  · intro i off
    have before : (R.vertexCurrent G (.inl i)).1 = 0 :=
      sub_eq_zero.mpr (((ZMod.natCast_eq_natCast_iff _ _ _).mpr (legal.1 i off)).symm)
    have after := congrArg Prod.fst (M.vertexCurrent G (.inl i))
    rw [Prod.fst_neg,before,neg_zero] at after
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp after).symm
  · intro i off
    have before : (R.vertexCurrent G (.inr i)).2 = 0 :=
      sub_eq_zero.mpr (((ZMod.natCast_eq_natCast_iff _ _ _).mpr (legal.2 i off)).symm)
    have after := congrArg Prod.snd (M.vertexCurrent G (.inr i))
    rw [Prod.snd_neg,before,neg_zero] at after
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp after).symm

end MarkedMirrorPlacement

namespace ResidueBoundaryGadget

variable {R : ResiduePalette P} {n : ℕ} {word : Fin n → Bool}
  (G : ResidueBoundaryGadget R word) (M : MarkedMirrorPlacement R)

/-- The marked reflection uses the same palette and exposes the
old ordered positions in reverse. -/
def mirrorMarked : ResidueBoundaryGadget R (word ∘ Fin.rev) where
  input := M.input G.input
  ports := reversePorts G.ports
  typed := fun i => G.typed i.rev
  ordered := (G.ordered.replicateEdgeOccurrences G.input.graph (fun _ => M.period-1)).reverse_order
  legal := (reversePorts_range G.ports).symm ▸ M.law_off_boundary G.input _ G.legal

/-- Every reflected exposed site has the opposite compensated
current of its corresponding original site. -/
theorem mirrorMarked_portCurrent (i : Fin n) :
    (G.mirrorMarked M).portCurrent i = -G.portCurrent i.rev :=
  M.vertexCurrent G.input (G.ports i.rev)

end ResidueBoundaryGadget
end SymPlGH.TwoSorted
