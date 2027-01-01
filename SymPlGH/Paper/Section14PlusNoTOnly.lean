module

public import SymPlGH.Paper.Section14PlusKeyCover
public import SymPlGH.Paper.Section14PlusTextKeysNodup

/-!
# No variable of the expansion without a key of the disc of the root (Lemma 14.36, with Lemma 14.43)

At a record whose nodes refer to earlier nodes only and below whose root no node lies twice, the keys of the expansion
have no repetition (`Record.textKeys_nodup`); every key of the expansion is a key of the disc of the root with the seams
(`textKeys_subset_discKeys'`), where the sides of the maps of rotated forms are identities of nodes or have one wire in
their source and in their target. So every variable of the closed text of the expansion has the variable of the closed
text of the disc with its key (`keyVarMap_surj_root'`): the expansion has no variable that the bridge read through the
keys leaves without a variable of the disc.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

/-- **Keys without repetition list the variables once each.** -/
theorem keysInj_of_nodup {ks : List PlusVarKey} (h : ks.Nodup) (m : ℕ) (hm : m ≤ ks.length) : KeysInj ks m := by
  intro a b ha hb hab
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), Option.some.injEq] at hab
  rw [← h.idxOf_getElem a (by omega), ← h.idxOf_getElem b (by omega), hab]

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option maxHeartbeats 2000000 in
/-- **Every variable of the expansion has the variable of the disc of the root with its key** (Lemma 14.36): at a
record whose nodes refer to earlier nodes only, below whose root no node lies twice, and at whose maps of rotated forms
every side is the identity of a node or has one wire in its source and in its target, with the keys `rotTextKeys` of
the expansion and `rotDiscKeysS` (the counters `seamCtrA`, `seamCtrI`) of the disc with the seams. -/
theorem keyVarMap_surj_root' (cands : Bool → List Letter) {r : Record} (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands r.rootNode) (hB : r.ExprsBackward)
    (hN : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hshape : ∀ i tR tL j k cJ cR cL cLt cRt,
      RotNodeAt (recordKit X Cp.tagPeriod) r i tR tL j k cJ cR cL cLt cRt →
      ((∃ p, r.exprs.getD tR (.cup 0) = .ident p) ∨ ∃ a b, cR.1 = [.wire a] ∧ cRt.2 = [.wire b]) ∧
        ((∃ p, r.exprs.getD tL (.cup 0) = .ident p) ∨ ∃ a b, cL.1 = [.wire a] ∧ cLt.2 = [.wire b]))
    (v' : Fin t.ps.length) :
    ∃ v : Fin tD.ps.length, keyVarMap (psT := t.ps)
      (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
        (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r)
      (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
        (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
          (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) r.rootNode)
      v = some v' := by
  have hsub := textKeys_subset_discKeys' (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) cands
    (fun M => rfl) (fun X' Z M => trW_append _ X' Z M) hshape tD.Δ hroot
  have hnd := Record.textKeys_nodup (concreteCat X) (recordKit X Cp.tagPeriod) hB hN
  have hD := discDLeaf_root' (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) cands r.rootNode tD.Δ
    hroot
  have hpsD : tD.ps.length =
      (plusVarLeaves (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program)))).length := by
    rw [plusVarCount_expandVars _ _ _ tD.hE]
    exact plusVarCount_eq_length (S := (plusRD X (routeTyping X) (concExtra X)).signature) _
  cases hox : (PlusCatalogue.plusFrom (concreteCat X) r.program
      ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r))
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none with
  | none =>
      have hc : runText X Cp r = .identity ((concreteCat X).emptyAddr r.program, false) := by
        show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
        rw [hox]; rfl
      have h0 := plusVarCount_expandVars _ _ _ t.hE
      rw [hc] at h0
      have h1 : (v' : ℕ) < t.ps.length := v'.2
      have h2 : t.ps.length = 0 := by rw [h0]; rfl
      omega
  | some x =>
      have hc : runText X Cp r = x := by
        show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
        rw [hox]; rfl
      have hT := textTrans_root (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) _ hox
      have hpsT : t.ps.length = (plusVarLeaves x).length := by
        rw [plusVarCount_expandVars _ _ _ t.hE, hc]
        exact plusVarCount_eq_length (S := (plusRD X (routeTyping X) (concExtra X)).signature) x
      have hlT : t.ps.length ≤ (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
          (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r).length := by
        rw [hpsT]; exact le_of_eq hT.length_eq.symm
      exact keyVarMap_surj _ _ hlT (by rw [hpsD]; exact le_of_eq hD.length_eq) (keysInj_of_nodup hnd _ hlT) hsub v'

end SymPlGH.Paper.Section14Record
