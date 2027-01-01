module

public import SymPlGH.Problem.NativeRight.NativeRightTailAssembledChain
public import SymPlGH.Core.GaussianFiniteSigmaWord

/-!
# Original arm positions on the complete paid right-tail contour

Every physical exterior port is an original arm occurrence
together with one position in its encoded ribbon. The forward
contour enumerates the arm lanes in precisely that order.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.RightCarryLabel
open scoped Classical BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {N : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (last : NativeSourceUnit period phasePeriod) (m : ℕ)

local notation "enc[" a "]" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) a

/-- The terminal arm uses the original final unit carry. Earlier
arms use the first directed output of their own numbered split. -/
def rightTailArmLabel (j : Fin m) : RightCarryLabel period phasePeriod :=
  if j.val+1 < m then (tailSplitNode divides twoPower last m j.val).val.1 else endsAt divides twoPower last 1

include divides twoPower last m in
/-- The full chain labels are the arm labels of the right tail. -/
theorem rightTailChainLabels_full (enough : 2 ≤ m) :
    rightTailChainLabels divides twoPower last m (m-2) 0 =
      List.ofFn (rightTailArmLabel divides twoPower last m) := by
  apply List.ext_getElem?'
  intro j inBounds
  rw [rightTailChainLabels_length,List.length_ofFn,Nat.sub_add_cancel enough,max_self] at inBounds
  rw [List.getElem?_ofFn,dite_eq_left inBounds]
  exact rightTailChainLabels_full_at divides twoPower last m enough ⟨j,inBounds⟩

local notation "arm[" j "]" => rightTailArmLabel divides twoPower last m j
private abbrev armWidth (j : Fin m) := (enc[arm[j]]).arity
private abbrev tail (enough : 2 ≤ m) := C.assembledFullRightTail DL DR divides twoPower last m enough

private def armPort (p : Σ j : Fin m, Fin (armWidth DL DR C divides twoPower last m j)) :
    Bool × D.residuePalette.PortCurrent :=
  ((enc[arm[p.1]]).word p.2,(enc[arm[p.1]]).currents p.2)

private theorem portWord (enough : 2 ≤ m) :
    (List.ofFn fun i => ((tail DL DR C divides twoPower last m enough).word i,
      (tail DL DR C divides twoPower last m enough).currents i)) =
      List.ofFn (fun i : Fin (∑ j, armWidth DL DR C divides twoPower last m j) =>
        armPort DL DR C divides twoPower last m (finSigmaFinEquiv.symm i)) := by
  rw [C.assembledFullRightTail_portWord DL DR divides twoPower last m enough,
    rightTailChainLabels_full divides twoPower last m enough,
    SymPlGH.Core.Gaussian.ofFn_finSigmaFinEquiv_symm_eq_flatten,List.flatMap_def,List.map_ofFn]
  rfl

private theorem physical_width (enough : 2 ≤ m) :
    (∑ j, armWidth DL DR C divides twoPower last m j) = (tail DL DR C divides twoPower last m enough).arity := by
  have widths := congrArg List.length (C.portWord DL DR divides twoPower last m enough)
  rw [List.length_ofFn,List.length_ofFn] at widths
  exact widths.symm

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
