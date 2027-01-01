module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCopyPresentFix
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyMeetSorted
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The transported projection of the copy word of `Sw''` does not depend on the pairs of its wire letters
(Section 15)

See Section 15.

* `copyTransport_id_submatrix_heq`: the transport of the identity of a word read through a map of coordinates
  depends only on the word and on the map up to heterogeneous equality;
* `copyCellWord_sorted_eq_left`: **the copy word of a family whose words at the points of `P` are words of the wires
  does not depend on the pairs of the points of `P`**;
* `pinCopyJ_sorted_eq`: **`pinCopyJ` at the pairs `(cB, cD)` does not depend on `cB`** when the words of `Sw''` at the
  points of `P` are words of the wires;
* `pinCopyJ_fix_copyPresent_sorted`: `pinCopyJ` at `(cB, cD)` fixes the copy of the presentation at `(cB', cD)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker



namespace RNatCell


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.FId Notation.LObjY
  Notation.AlphY Notation.CTY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CBaseY Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.bw Notation.EActY Notation.VacY
  Notation.Xc Notation.Wv Notation.SSY Notation.GW Notation.CRY

section Words

/-- **The transport of the identity of a word read through a map of coordinates** depends only on the word and on the
map up to heterogeneous equality. -/
theorem copyTransport_id_submatrix_heq {T : Type} {w w' : Detectors.Alpha.AWords (FObjY)} (e : w = w')
    (f : T → FYw[w]) (f' : T → FYw[w']) (h : ∀ t, HEq (f t) (f' t)) :
    ((FCTY) FId[w]).submatrix (Prod.map (id : Fin Y.O.k → Fin Y.O.k) f) (Prod.map (id : Fin Y.O.k → Fin Y.O.k) f) =
      ((FCTY) FId[w']).submatrix (Prod.map (id : Fin Y.O.k → Fin Y.O.k) f')
        (Prod.map (id : Fin Y.O.k → Fin Y.O.k) f') := by
  subst e
  have hf : f = f' := funext fun t => eq_of_heq (h t)
  subst hf
  rfl

end Words

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw Sw' Sw'' : N.τ → Detectors.Alpha.AWords (LObjY))

open scoped Notation.TAY_2

/-- **The copy word of a family whose words at the points of `P` are words of the wires does not depend on the pairs
of the points of `P`.** -/
theorem copyCellWord_sorted_eq_left (Pb : (Σ t, Cd.X (Sum.inr t)) → Prop) [DecidablePred Pb]
    (cB cB' : {a // Pb a} → PositionPair S.outer Y.O) (hw : ∀ a, Pb a → ∃ l, Sw'' a.1 = wireListWord Y l)
    (cD : {a // ¬ Pb a} → PositionPair S.outer Y.O) :
    copyCellWord Y Sw'' (newPairs Y N (sortedJoin S.outer Y.O Pb cB cD)) =
      copyCellWord Y Sw'' (newPairs Y N (sortedJoin S.outer Y.O Pb cB' cD)) := by
  apply cellCopyWord_congr
  simp only [copyFactors, newPairs, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp]
  by_cases h : Pb (FrameChain.newPoint S.outer N.G N.mixed Cd i)
  · obtain ⟨l, e⟩ := hw _ h
    rw [e]
    exact cellWordAtPair_wire Y _ _ l
  · simp only [sortedJoin, h, dite_false]

/-- **`pinCopyJ` at the pairs `(cB, cD)` does not depend on `cB`** when the words of `Sw''` at the points of `P` are
words of the wires (Section 15). -/
theorem pinCopyJ_sorted_eq (h'' : ∀ t, Sw'' t = Sw t ∨ Sw'' t = wireListWord Y ((AlphY).rword (Sw t)))
    (Pb : (Σ t, Cd.X (Sum.inr t)) → Prop) [DecidablePred Pb] (cB cB' : {a // Pb a} → PositionPair S.outer Y.O)
    (hw : ∀ a, Pb a → ∃ l, Sw'' a.1 = wireListWord Y l) (cD : {a // ¬ Pb a} → PositionPair S.outer Y.O) :
    pinCopyJ Y N Sw Sw'' h'' (sortedJoin S.outer Y.O Pb cB' cD) =
      pinCopyJ Y N Sw Sw'' h'' (sortedJoin S.outer Y.O Pb cB cD) := by
  have hr := fun c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O =>
    copyCellWord_rword_choice Y Sw Sw'' h'' (newPairs Y N c)
  have k := copyTransport_id_submatrix_heq Y (copyCellWord_sorted_eq_left Y N Sw'' Pb cB' cB hw cD)
    (fun t => Equiv.cast (congrArg (GW) (hr (sortedJoin S.outer Y.O Pb cB' cD)))
      ((cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB' cD)).symm t))
    (fun t => Equiv.cast (congrArg (GW) (hr (sortedJoin S.outer Y.O Pb cB cD)))
      ((cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Pb cB cD)).symm t))
    (fun t => (cast_heq _ _).trans ((cellCopyEquiv_symm_heq Y N Sw _ _ t).trans (cast_heq _ _).symm))
  unfold pinCopyJ
  kernel_exact k

/-- **`pinCopyJ` at the pairs `(cB, cD)` fixes the copy of the presentation at `(cB', cD)`** (Section 15):
`pinCopyJ_fix_copyPresent` at `(cB', cD)` and `pinCopyJ_sorted_eq`. -/
theorem pinCopyJ_fix_copyPresent_sorted
    (hch : ∀ t, (Sw' t = Sw t ∧ Sw'' t = wireListWord Y ((AlphY).rword (Sw t))) ∨
      (Sw' t = wireListWord Y ((AlphY).rword (Sw t)) ∧ Sw'' t = Sw t))
    (h'' : ∀ t, Sw'' t = Sw t ∨ Sw'' t = wireListWord Y ((AlphY).rword (Sw t)))
    (Pb : (Σ t, Cd.X (Sum.inr t)) → Prop) [DecidablePred Pb] (hw : ∀ a, Pb a → ∃ l, Sw'' a.1 = wireListWord Y l)
    {I : N.τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
    (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
    (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)
    (hf : ∀ t, (CRY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (Sw t)) *
        FrameChain.cellPairRead S.outer Y.O (ofEquiv (eI t) * emb t) =
      FrameChain.cellPairRead S.outer Y.O (ofEquiv (eI t) * emb t))
    (cB cB' : {a // Pb a} → PositionPair S.outer Y.O) (cD : {a // ¬ Pb a} → PositionPair S.outer Y.O) :
    pinCopyJ Y N Sw Sw'' h'' (sortedJoin S.outer Y.O Pb cB cD) *
        FrameChain.copyPresent S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI
          (sortedJoin S.outer Y.O Pb cB' cD) =
      FrameChain.copyPresent S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI
        (sortedJoin S.outer Y.O Pb cB' cD) := by
  have e := pinCopyJ_sorted_eq Y N Sw Sw'' h'' Pb cB cB' hw cD
  have k := pinCopyJ_fix_copyPresent Y N Sw Sw' Sw'' hch h'' eI emb (sortedJoin S.outer Y.O Pb cB' cD) hf
  rw [← e]
  exact k

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
