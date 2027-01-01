module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBodyWireRoles
public import SymPlGH.Problem.BoundarySeamAddressing
public import SymPlGH.Problem.BlackFace.BlackFaceSiteRailSlots

/-!
# Address one split followed by the head and tail

The right operator has the head and tail outputs in order. Its
four input wires are the feed pair and the advanced work pair.
The split and that operator meet only at these four wires.
Private vertices retain the summand of their original circuit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardBodyWire

open SymPlGH.TwoSorted MarkedRectangularOperator

abbrev NativeCheckerboardBodyStep.rightArity (n : ℕ) := 3 + checkerboardSiteArity n
open NativeCheckerboardBodyStep

private theorem outputs_pair (n : ℕ) (i : Fin (checkerboardSiteArity n)) :
    outputs n i = .inl ((checkerboardSiteTripleIndex n).symm i) := by
  obtain ⟨⟨k,j⟩,rfl⟩ := (checkerboardSiteTripleIndex n).surjective i
  rw [Equiv.symm_apply_apply]
  exact checkerboardSitePins_at_triple n output k j

/-- The head outputs precede all outputs of the smaller body. -/
def rightOutput (n : ℕ) (i : Fin (rightArity n)) : RightWire n :=
  Fin.addCases (fun j : Fin 3 => .inl (.inl j)) (fun k => .inr (outputs n k)) i

/-- The right outputs are injective. -/
theorem rightOutput_injective (n : ℕ) : Function.Injective (rightOutput n) := by
  intro i j
  refine Fin.addCases (m := 3) (n := checkerboardSiteArity n) (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (m := 3) (n := checkerboardSiteArity n) (fun b => ?_) (fun b => ?_) j <;>
    simp only [rightOutput,Fin.addCases_left,Fin.addCases_right,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl]
  · intro eq
    exact congrArg (Fin.castAdd _) eq
  · exact False.elim
  · exact False.elim
  · intro eq
    rw [outputs_pair,outputs_pair,Sum.inl.injEq] at eq
    exact congrArg (Fin.natAdd 3) ((checkerboardSiteTripleIndex n).symm.injective eq)

/-- Right outputs are not shared wires. -/
theorem rightOutput_ne_shared (n : ℕ) (i : Fin (rightArity n)) (j : Fin 4) :
    rightOutput n i ≠ shared n j := by
  refine Fin.addCases (m := 3) (n := checkerboardSiteArity n) (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (m := 2) (n := 2) (fun b => ?_) (fun b => ?_) j <;>
    simp only [rightOutput,shared,Fin.addCases_left,Fin.addCases_right,outputs_pair,work] <;> simp

/-- Right outputs become outputs of the next body. -/
theorem rightOutput_in_larger (n : ℕ) (i : Fin (rightArity n)) :
    successor n (.inr (rightOutput n i)) = outputs (n+1) i := by
  refine Fin.addCases (m := 3) (n := checkerboardSiteArity n) (fun a => ?_) (fun a => ?_) i
  · rw [outputs_currentHead,rightOutput,Fin.addCases_left]
    rfl
  · rw [outputs_advance,rightOutput,Fin.addCases_right]
    rfl

def rightPortWire (n : ℕ) : Fin (rightArity n+4) → RightWire n :=
  Fin.addCases (rightOutput n ∘ Fin.rev) (shared n)

theorem rightPortWire_injective (n : ℕ) : Function.Injective (rightPortWire n) := by
  intro i j
  refine Fin.addCases (m := rightArity n) (n := 4) (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (m := rightArity n) (n := 4) (fun b => ?_) (fun b => ?_) j <;>
    simp only [rightPortWire,Fin.addCases_left,Fin.addCases_right,Function.comp_apply]
  · intro eq
    exact congrArg (Fin.castAdd 4) (Fin.rev_injective (rightOutput_injective n eq))
  · exact fun eq => (rightOutput_ne_shared n a.rev b eq).elim
  · exact fun eq => (rightOutput_ne_shared n b.rev a eq.symm).elim
  · exact fun eq => congrArg (Fin.natAdd (rightArity n)) (shared_injective n eq)

/-- The turned right contour retains the reversed output prefix
and terminates with the four logical input wires. -/
def rightPorts (n : ℕ) (W : Type) : Fin (rightArity n+4) ↪ RightWire n ⊕ W :=
  ⟨Sum.inl ∘ rightPortWire n,Sum.inl_injective.comp (rightPortWire_injective n)⟩

abbrev NativeCheckerboardBodyStep.RightPrivate (n : ℕ) (W : Type) :=
  {v : RightWire n ⊕ W // v ∉ Set.range (rightPorts n W)}

/-- The ordered-port equivalence enumerates the rest
of the right operator without creating new vertices. -/
def rightNumber (n : ℕ) (W : Type) :
    Fin (rightArity n) ⊕ (Fin 4 ⊕ RightPrivate n W) ≃ RightWire n ⊕ W :=
  splitBoundaryVertexEquiv.trans (orderedPortVertexEquiv (rightPorts n W))

/-- The right numbering sends kept right input `i` to the reversed output `i`. -/
@[simp] theorem rightNumber_kept (n : ℕ) (W : Type) (i : Fin (rightArity n)) :
    rightNumber n W (.inl i) = .inl (rightOutput n i.rev) := by
  change orderedPortVertexEquiv (rightPorts n W) (.inl (Fin.castAdd 4 i)) = _
  rw [orderedPortVertexEquiv_port]
  change Sum.inl (rightPortWire n (Fin.castAdd 4 i)) = _
  rw [rightPortWire,Fin.addCases_left]
  rfl

/-- The right numbering sends shared input `i` to the shared wire `i`. -/
@[simp] theorem rightNumber_shared (n : ℕ) (W : Type) (i : Fin 4) :
    rightNumber n W (.inr (.inl i)) = .inl (shared n i) := by
  change orderedPortVertexEquiv (rightPorts n W) (.inl (Fin.natAdd (rightArity n) i)) = _
  rw [orderedPortVertexEquiv_port]
  change Sum.inl (rightPortWire n (Fin.natAdd (rightArity n) i)) = _
  rw [rightPortWire,Fin.addCases_right]

/-- Add the split's own private vertices to the vertices
of the larger body. -/
abbrev StepVertex (n : ℕ) (V W : Type) := CheckerboardBodyWire (n+1) ⊕ (V ⊕ W)

def leftNames (n : ℕ) (V W : Type) : Fin 2 ⊕ (Fin 4 ⊕ V) ↪ StepVertex n V W :=
  (Equiv.sumAssoc (Fin 2) (Fin 4) V).symm.toEmbedding.trans
    ((⟨firstSplit n,firstSplit_injective n⟩ : Fin 2 ⊕ Fin 4 ↪ CheckerboardBodyWire (n+1)).sumMap
      ⟨Sum.inl,Sum.inl_injective⟩)

def rightNames (n : ℕ) (V W : Type) :
    Fin (rightArity n) ⊕ (Fin 4 ⊕ RightPrivate n W) ↪ StepVertex n V W :=
  (rightNumber n W).toEmbedding.trans
    (((⟨Sum.inr,Sum.inr_injective⟩ : RightWire n ↪ Fin 2 ⊕ RightWire n).trans (successor n).toEmbedding).sumMap
      ⟨Sum.inr,Sum.inr_injective⟩)

private theorem leftNames_split (n : ℕ) (V W : Type) (i : Fin 2 ⊕ Fin 4) :
    leftNames n V W (i.elim Sum.inl (Sum.inr ∘ Sum.inl)) = .inl (firstSplit n i) := by
  cases i <;> rfl

private theorem rightNames_map (n : ℕ) (V W : Type) (i : Fin (rightArity n) ⊕ (Fin 4 ⊕ RightPrivate n W)) :
    rightNames n V W i = (rightNumber n W i).map (fun w => successor n (.inr w)) Sum.inr := rfl

theorem names_meet (n : ℕ) (V W : Type) (x : Fin 2 ⊕ (Fin 4 ⊕ V))
    (y : Fin (rightArity n) ⊕ (Fin 4 ⊕ RightPrivate n W)) :
    leftNames n V W x = rightNames n V W y ↔ ∃ i : Fin 4, x = .inr (.inl i) ∧ y = .inr (.inl i) := by
  constructor
  · intro equal
    rcases read : rightNumber n W y with w | privateSite
    · rw [rightNames_map,read] at equal
      rcases x with x | (x | x)
      · change Sum.inl (firstSplit n (.inl x)) = Sum.inl (successor n (.inr w)) at equal
        obtain ⟨j,impossible,_⟩ := (firstSplit_right_iff n (.inl x) w).mp (Sum.inl.inj equal)
        exact (Sum.inl_ne_inr impossible).elim
      · change Sum.inl (firstSplit n (.inr x)) = Sum.inl (successor n (.inr w)) at equal
        obtain ⟨j,hit,sharedEq⟩ := (firstSplit_right_iff n (.inr x) w).mp (Sum.inl.inj equal)
        have equalIndex := Sum.inr.inj hit
        subst j
        refine ⟨x,rfl,(rightNumber n W).injective ?_⟩
        rw [read,rightNumber_shared,sharedEq]
      · cases equal
    · rw [rightNames_map,read] at equal
      rcases x with x | (x | x) <;> cases equal
  · rintro ⟨i,rfl,rfl⟩
    rw [rightNames_map,rightNumber_shared]
    rfl

theorem names_cover (n : ℕ) (V W : Type) (w : StepVertex n V W) :
    (∃ x, leftNames n V W x = w) ∨ (∃ y, rightNames n V W y = w) := by
  rcases w with w | (u | v)
  · rcases firstSplit_right_cover n w with ⟨x,yes⟩ | ⟨y,yes⟩
    · exact Or.inl ⟨x.elim Sum.inl (Sum.inr ∘ Sum.inl),(leftNames_split n V W x).trans (congrArg Sum.inl yes)⟩
    · obtain ⟨z,read⟩ := (rightNumber n W).surjective (.inl y)
      refine Or.inr ⟨z,?_⟩
      rw [rightNames_map,read]
      exact congrArg Sum.inl yes
  · exact Or.inl ⟨.inr (.inr u),rfl⟩
  · obtain ⟨z,read⟩ := (rightNumber n W).surjective (.inr v)
    exact Or.inr ⟨z,by rw [rightNames_map,read]; rfl⟩

/-- The physical split and the combined right operator give the
complete addressed vertex set for the recursive site. -/
def stepPlacement (n : ℕ) (V W : Type) :
    BoundarySeamPlacement 2 4 (rightArity n) V (RightPrivate n W) (StepVertex n V W) where
  left := leftNames n V W
  right := rightNames n V W
  meets := names_meet n V W
  covers := names_cover n V W

/-- The `i`-th exterior vertex of the step placement is the `i`-th contour vertex of the next work
    operator. -/
theorem stepPlacement_exterior (n : ℕ) (V W : Type) (i : Fin (2+rightArity n)) :
    (stepPlacement n V W).vertices (.inl i) =
      .inl (operatorContour (work (n := n+1) 0) (outputs (n+1)) i) := by
  refine Fin.addCases (m := 2) (n := rightArity n) (fun j => ?_) (fun j => ?_) i
  · change (stepPlacement n V W).address (seamLeft (.inl j)) = _
    rw [BoundarySeamPlacement.address_left]
    exact congrArg Sum.inl (Eq.symm (Fin.append_left _ _ j))
  · have port : (Sum.inl (Fin.natAdd 2 j) : Fin (2+rightArity n) ⊕ (Fin 4 ⊕ (V ⊕ RightPrivate n W))) = seamRight (.inl j.rev) := by
      rw [seamRight,Fin.rev_rev]
    change (stepPlacement n V W).address (.inl (Fin.natAdd 2 j)) = _
    rw [port,BoundarySeamPlacement.address_right]
    change rightNames n V W (.inl j.rev) = _
    rw [rightNames_map,rightNumber_kept,Fin.rev_rev]
    exact congrArg Sum.inl ((rightOutput_in_larger n j).trans (Eq.symm (Fin.append_right _ _ j)))

end SymPlGH.Record.CheckerboardBodyWire
