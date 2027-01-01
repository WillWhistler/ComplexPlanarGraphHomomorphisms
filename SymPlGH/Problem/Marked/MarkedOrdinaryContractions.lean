module

public import SymPlGH.Problem.Marked.MarkedDisjointUnion
public import SymPlGH.Problem.Marked.MarkedCorridorNeutralClosure
public import SymPlGH.Problem.Marked.MarkedInputCopy
public import SymPlGH.Problem.Ordinary.OrdinaryRosterAssembly
public import SymPlGH.Problem.NeutralSupportedPairBank

/-!
# Ordered neutral contractions of actual marked tensors

The interval join and adjacent COPY cap realize the ordinary
coefficient sums. Each retained port keeps its original marked
current. These are the local operations of the roster assembly.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open scoped Classical BigOperators

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- A disjoint marked join has neutral ports. -/
theorem disjointMarked_hasNeutralPorts
    {u : Fin a → Bool} {v : Fin b → Bool}
    (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)
    (first : G.HasNeutralPorts) (second : H.HasNeutralPorts) :
    (G.disjointMarked H).HasNeutralPorts := by
  intro i
  rw [G.disjointMarked_portCurrent H]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using first j
  · simpa only [Fin.append_right] using second j

/-- A join of matched neutral words is legal and keeps every other
port neutral in the inherited output order. -/
theorem exists_neutralMarkedSeam
    {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
    (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)
    (matchTags : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))
    (first : G.HasNeutralPorts) (second : H.HasNeutralPorts) :
    ∃ J : ResidueBoundaryGadget R (boundarySeamWord u v), J.HasNeutralPorts ∧
      J.tensor = boundarySeamContraction G.tensor H.tensor := by
  have law := G.markedSeamLaw_of_portCurrents H (by
    intro j
    apply R.currentNeutral_add (u (Fin.natAdd a j)) (first _)
    rw [matchTags j]
    exact second _)
  let J := G.joinMarkedSeam H matchTags law
  refine ⟨J,?_,G.joinMarkedSeam_tensor H matchTags law⟩
  intro i
  change R.CurrentNeutral (boundarySeamWord u v i) ((G.joinMarkedSeam H matchTags law).portCurrent i)
  rw [G.joinMarkedSeam_portCurrent H matchTags law]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [boundarySeamWord,Fin.append_left] using first (Fin.castAdd b j)
  · simpa only [boundarySeamWord,Fin.append_right] using second (Fin.castAdd b j.rev)

/-- The one-port native seam reads the exact one-wire join of the
arithmetic certificate, with the right residual word reversed. -/
theorem exists_neutralMarkedJoinOne
    {u : Fin (a+1) → Bool} {v : Fin (b+1) → Bool}
    (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)
    (matchTags : u (Fin.last a) = v (Fin.last b))
    (first : G.HasNeutralPorts) (second : H.HasNeutralPorts) :
    ∃ J : ResidueBoundaryGadget R (boundarySeamWord u v), J.HasNeutralPorts ∧
      J.tensor = joinFinalTensor G.tensor H.tensor := by
  obtain ⟨J,neutral,read⟩ := G.exists_neutralMarkedSeam H (fun (j : Fin 1) => by
    have eq : j = 0 := Subsingleton.elim _ _
    subst j
    exact matchTags) first second
  refine ⟨J,neutral,read.trans ?_⟩
  funext pins
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin l ⊕ Fin r)) _ _
    (fun z => congrArg₂ (· * ·)
      (congrArg (fun w => G.tensor (Fin.append (pins ∘ Fin.castAdd b) w))
        (funext fun j => congrArg z (Subsingleton.elim j 0)))
      (congrArg (fun w => H.tensor (Fin.append (fun j : Fin b => pins (Fin.natAdd a j.rev)) w))
        (funext fun j => congrArg z (Subsingleton.elim j 0))))

private theorem rotateAppend {S : Type} (first : Fin a → S) (second : Fin b → S) :
    Fin.append first second ∘ (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm =
      Fin.append second first := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have pos : (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm (Fin.castAdd a j) = Fin.natAdd a j :=
      (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd j a).symm
    simp only [Function.comp_apply,pos,Fin.append_right,Fin.append_left]
  · have pos : (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm (Fin.natAdd b j) = Fin.castAdd b j :=
      (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd j b).symm
    simp only [Function.comp_apply,pos,Fin.append_left,Fin.append_right]

/-- The marked rotation interchanges contiguous blocks, keeping
the neutral current and the tensor read at every old port. -/
theorem exists_neutralMarkedRotateBlocks {u : Fin a → Bool} {v : Fin b → Bool}
    (G : ResidueBoundaryGadget R (Fin.append u v)) (neutral : G.HasNeutralPorts) :
    ∃ H : ResidueBoundaryGadget R (Fin.append v u), H.HasNeutralPorts ∧
      ∀ x : Fin a → Fin l ⊕ Fin r, ∀ y : Fin b → Fin l ⊕ Fin r, H.tensor (Fin.append y x) = G.tensor (Fin.append x y) := by
  let H : ResidueBoundaryGadget R (Fin.append v u) := rotateAppend u v ▸ G.rotateMarkedBoundary
  refine ⟨H,?_,?_⟩
  · intro i
    change R.CurrentNeutral (Fin.append v u i) ((rotateAppend u v ▸ G.rotateMarkedBoundary :
      ResidueBoundaryGadget R (Fin.append v u)).portCurrent i)
    rw [castMarkedWord_current,G.rotateMarkedBoundary_current,← congrFun (rotateAppend u v) i]
    exact neutral _
  · intro x y
    dsimp only [H]
    rw [castMarkedWord_tensor,G.rotateMarkedBoundary_tensor]
    congr 1
    funext i
    exact (congrFun (rotateAppend x y) (finAddFlip i)).symm.trans
      (by simp only [Function.comp_apply,Equiv.symm_apply_apply])

/-- Close the adjacent initial ports of a neutral same-shore word.
The old exterior and its literal marked currents are preserved. -/
theorem exists_neutralMarkedCapInitial
    (side : Bool) {word : Fin b → Bool}
    (G : ResidueBoundaryGadget R (Fin.append (fun _ : Fin 2 => side) word))
    (neutral : G.HasNeutralPorts) :
    ∃ Q : ResidueBoundaryGadget R word, Q.HasNeutralPorts ∧
      Q.tensor = capInitialTensor G.tensor := by
  let tags := rotateAppend (fun _ : Fin 2 => side) word
  let H : ResidueBoundaryGadget R (Fin.append word (fun _ : Fin 2 => side)) := tags ▸ G.rotateMarkedBoundary
  have current (i : Fin (b+2)) :
      H.portCurrent i = G.portCurrent ((finAddFlip : Fin (2+b) ≃ Fin (b+2)).symm i) := by
    dsimp only [H]
    rw [castMarkedWord_current,G.rotateMarkedBoundary_current]
  have same (i : Fin (b+2)) : (Fin.append word (fun _ : Fin 2 => side)) i =
      (Fin.append (fun _ : Fin 2 => side) word) ((finAddFlip : Fin (2+b) ≃ Fin (b+2)).symm i) :=
    (congrFun tags i).symm
  have H_neutral : H.HasNeutralPorts := by
    intro i
    rw [current,same]
    exact neutral _
  have tail_tag (j : Fin 2) : (Fin.append word (fun _ : Fin 2 => side)) (Fin.natAdd b j) = side :=
    Fin.append_right _ _ j
  have law : H.CopyGatherNeutral side := by
    apply H.copyGatherNeutral_of_portCurrentSum side
    apply R.currentNeutral_sum side Finset.univ
    intro j _
    simpa only [Fin.append_right] using H_neutral (Fin.natAdd b j)
  let C := H.closeMarkedCopy side tail_tag law
  have prefixWord : Fin.append word (fun _ : Fin 2 => side) ∘ Fin.castAdd 2 = word :=
    funext (Fin.append_left _ _)
  refine ⟨prefixWord ▸ C,?_,?_⟩
  · intro i
    rw [castMarkedWord_current]
    change R.CurrentNeutral (word i) ((H.closeMarkedCopy side tail_tag law).portCurrent i)
    rw [H.closeMarkedCopy_keptCurrent]
    simpa only [Fin.append_left] using H_neutral (Fin.castAdd 2 i)
  · funext pins
    rw [castMarkedWord_tensor]
    change (H.closeMarkedCopy side tail_tag law).tensor pins = _
    rw [H.closeMarkedCopy_tensor]
    apply Finset.sum_congr rfl
    intro colour _
    dsimp only [H]
    rw [castMarkedWord_tensor,G.rotateMarkedBoundary_tensor]
    congr 1
    funext i
    exact congrFun (rotateAppend (fun _ : Fin 2 => colour) pins) (finAddFlip i) |>.symm.trans
      (by simp only [Function.comp_apply,Equiv.symm_apply_apply])

end SymPlGH.TwoSorted.ResidueBoundaryGadget
