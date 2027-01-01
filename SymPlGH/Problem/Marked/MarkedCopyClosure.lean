module

public import SymPlGH.Problem.Marked.MarkedCopyGatheringGrade

/-!
# Close the neutral controller root

When the total compensated current vanishes, the gathered root
can be made private. The remaining physical ports are the original
ordered prefix. The construction retains the graph and mark words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom.MultiGraph
open scoped Classical BigOperators

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}

section Hide

variable {word : Fin (a+1) → Bool} (H : ResidueBoundaryGadget R word)

/-- The local law required when the final exposed root is made private. -/
def LastMarkedPortBalanced : Prop :=
  (∀ i, H.ports (Fin.last a) = .inl i →
    ((H.input.leftMarks i).map R.left_grade).sum ≡ H.input.graph.val.leftDegree i [MOD R.leftOrder]) ∧
  (∀ i, H.ports (Fin.last a) = .inr i →
    ((H.input.rightMarks i).map R.right_grade).sum ≡ H.input.graph.val.rightDegree i [MOD R.rightOrder])

/-- Hide the last port with its literal mark list and the full
degree, preserving the order of the other physical ports. -/
def forgetLastMarkedPort (balanced : H.LastMarkedPortBalanced) :
    ResidueBoundaryGadget R (word ∘ Fin.castAdd 1) := by
  let keptPorts := (Fin.castAddEmb 1).trans H.ports
  have final {v : H.OldVertex} (old : v ∈ Set.range H.ports) (off : v ∉ Set.range keptPorts) :
      H.ports (Fin.last a) = v := by
    obtain ⟨i,rfl⟩ := old
    revert off
    refine Fin.lastCases (fun _ => rfl) (fun i off => ?_) i
    exact (off ⟨i,rfl⟩).elim
  refine ⟨H.input,keptPorts,fun i => H.typed (Fin.castAdd 1 i),?_,?_⟩
  · obtain ⟨d,nonnegative,inside,axis,order⟩ := H.ordered
    exact ⟨d,nonnegative,inside,fun i => axis (Fin.castAdd 1 i),fun i j lt =>
      order (show Fin.castAdd 1 i < Fin.castAdd 1 j from lt)⟩
  · constructor
    · intro i off
      by_cases old : Sum.inl i ∈ Set.range H.ports
      · exact balanced.1 i (final old off)
      · exact H.legal.1 i old
    · intro i off
      by_cases old : Sum.inr i ∈ Set.range H.ports
      · exact balanced.2 i (final old off)
      · exact H.legal.2 i old

end Hide

variable {u : Fin (a+(b+1)) → Bool} (G : ResidueBoundaryGadget R u)
  (side : Bool) (typedTail : ∀ j : Fin (b+1), u (Fin.natAdd a j) = side)

/-- The signed current condition uses the summed degrees and mark
grades of the original ports of the selected shore. -/
def CopyGatherNeutral : Prop :=
  if side then
    (∑ j : Fin (b+1), ((G.copyGatherInputGraph.degree (.inl (Fin.natAdd a j)) : ZMod R.rightOrder) -
      ((G.copyGatherInputRightRows (.inl (Fin.natAdd a j))).map R.right_grade).sum)) = 0
  else
    (∑ j : Fin (b+1), ((G.copyGatherInputGraph.degree (.inl (Fin.natAdd a j)) : ZMod R.leftOrder) -
      ((G.copyGatherInputLeftRows (.inl (Fin.natAdd a j))).map R.left_grade).sum)) = 0

/-- Gathering a marked copy keeps it balanced. -/
theorem gatherMarkedCopy_balanced (neutral : G.CopyGatherNeutral side) :
    (G.gatherMarkedCopy side typedTail).LastMarkedPortBalanced := by
  let J := G.gatherMarkedCopy side typedTail
  have last : Fin.last a = Fin.natAdd a (0 : Fin 1) := rfl
  have shore : shoreSide (J.ports (Fin.last a)) = side := by
    simpa only [copyGatherWord,last,Fin.append_right] using J.typed (Fin.last a)
  constructor
  · intro i root
    have root' : J.ports (Fin.last a) = .inl i := root
    have left : side = false := by
      rw [root',shoreSide] at shore
      exact shore.symm
    have zero := G.gatherMarkedCopy_leftCurrent side typedTail i root
    dsimp only at zero
    simp only [CopyGatherNeutral,left,Bool.false_eq_true,ite_false] at neutral
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp (zero.trans neutral)).symm
  · intro i root
    have root' : J.ports (Fin.last a) = .inr i := root
    have right : side = true := by
      rw [root',shoreSide] at shore
      exact shore.symm
    have zero := G.gatherMarkedCopy_rightCurrent side typedTail i root
    dsimp only at zero
    simp only [CopyGatherNeutral,right,ite_true] at neutral
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp (zero.trans neutral)).symm

/-- The copy gather word extends the old word. -/
theorem copyGatherWord_prefix (u : Fin (a+(b+1)) → Bool) (side : Bool) :
    copyGatherWord u side ∘ Fin.castAdd 1 = u ∘ Fin.castAdd (b+1) := by
  funext i
  simp only [Function.comp_apply,copyGatherWord,Fin.append_left]

/-- Gather and sum one neutral typed interval with the old exterior
prefix as the sole remaining ordered boundary. -/
def closeMarkedCopy (neutral : G.CopyGatherNeutral side) :
    ResidueBoundaryGadget R (u ∘ Fin.castAdd (b+1)) :=
  copyGatherWord_prefix u side ▸
    (G.gatherMarkedCopy side typedTail).forgetLastMarkedPort
      (G.gatherMarkedCopy_balanced side typedTail neutral)

end SymPlGH.TwoSorted.ResidueBoundaryGadget
