module

public import SymPlGH.Paper.Section14RecordMoveWLPEmissionLegs

/-!
# The items of the emitted vector before its last rotation (Lemma 14.13, (B5), proof of Lemma 14.23)

The facts of the aligned form of the bigon that the emission at a hub uses (`Record.WlpAlignedFacts`): the record of
the alignment keeps its old expressions, the aligned form is sound, its wires lie in the banks, its map is generated,
and its node and its map read the same target items. They hold under the hypotheses of the run of the emission
(`Record.leafAligned_wlpFacts`). With an exposed wire `M` the emitted vector before its last rotation reads the target
items of the aligned node and then the dual of `M` on the left side, the dual of `M` and then those items on the right
side (`Record.wlpEmit_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

variable (K Kt bank Gen) in
/-- **The facts of the aligned form of the bigon** used by the emission. -/
structure Record.WlpAlignedFacts (s : Record) (f : BVForm) : Prop where
  old : OldExprs K s
  sound : s.FormSoundAt K Kt f
  right : OptBank bank true f.right
  left : OptBank bank false f.left
  gen : Gen (nodeValue K s f.map)
  legs : ∃ S T, s.exprLegs K f.node = some ([], T) ∧ s.exprLegs K f.map = some (S, T)

/-- **The aligned form of the bigon has the facts used by the emission**, under the hypotheses of the run of the
emission. -/
theorem Record.leafAligned_wlpFacts (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {r : Record} {d : ℕ} (hO : OldExprs K r)
    (hf : r.FormSoundAt K Kt (r.bigonForm d)) (hR : OptBank bank true (r.bigonForm d).right)
    (hL : OptBank bank false (r.bigonForm d).left) (hgen : Gen (nodeValue K r (r.bigonForm d).map))
    (hon : ProgAll (MagicBlocks.OnWord letters) r.program)
    (hl₁ : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, x.1 < r.program.length)
    (hl₁ne : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, crossWord r.program x.1 x.2 ≠ [])
    {S T₁ T₂ TU : List Item} {Ns : List (List Item)}
    (hc : r.exprLegs K (r.bigonForm d).node = some ([], T₁ ++ T₂))
    (hm : r.exprLegs K (r.bigonForm d).map = some (S, T₁ ++ T₂)) (hTT : T₂ ++ T₁ = TU ++ Ns.flatten)
    (hw₁ : itemsWord r.program T₁ = itemsString r.program ((r.bigonPre d).map r.wlpItemPair))
    (hne₁ : ∀ it ∈ T₁, it.word r.program ≠ [])
    (hwU : itemsWord r.program TU = itemsString r.program (r.leafUPairs d)) :
    Record.WlpAlignedFacts K Kt bank Gen (r.leafAligned ops d).1 (r.leafAligned ops d).2 := by
  obtain ⟨cs, ct, hce, hcs, hct, hcon⟩ := hO.typed _ hf.1
  rw [hc] at hce; cases hce
  obtain ⟨ms, mt, hme, hms, hmt, hmon⟩ := hO.typed _ hf.2.1
  rw [hm] at hme; cases hme
  have hv : (nodeValue K r (r.bigonForm d).node).tgt =
      itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ itemsWord r.program T₂ := by
    rw [← hct, itemsWord_app, hw₁]
  have hJ : (nodeValue K r (r.bigonForm d).map).tgt =
      itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ itemsWord r.program T₂ := by
    rw [← hmt, itemsWord_app, hw₁]
  have hRY : itemsWord r.program T₂ ++ itemsString r.program ((r.bigonPre d).map r.wlpItemPair) =
      itemsString r.program (r.leafUPairs d) ++ itemsWord r.program Ns.flatten := by
    rw [← hw₁, ← itemsWord_app, hTT, itemsWord_app, hwU]
  have hQ := onWord_itemsString hon _ hl₁
  obtain ⟨aS, aR, aL, aG, -, -, -, -⟩ :=
    leafAligned_spec hK hdim PL ops MC hbl ⟨hO.backward, hO.below⟩ hf hR hL hgen hl₁ hv hJ hQ hRY
  obtain ⟨tO, tN, S₁, tM⟩ := wlpRotStep_typed ops hrot MC hO hf hR hL _ hl₁ hon hl₁ne hc hm hw₁ hne₁
  exact ⟨tO, aS, aR, aL, aG, S₁, _, tN, tM⟩

/-- **The emitted vector before its last rotation reads the target items of the aligned node and the dual of the
exposed wire**: after them on the left side, before them on the right side. -/
theorem Record.wlpEmit_legs (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (cT : ℕ → ℕ) {s : Record} {f : BVForm}
    (hA : Record.WlpAlignedFacts K Kt bank Gen s f) (side : Bool) {m : ℕ} (hm : f.sideWire side = some m)
    {T : List Item} (hN : s.exprLegs K f.node = some ([], T)) :
    OldExprs K (emitStep ops cT side s f).1 ∧
      (emitStep ops cT side s f).1.exprLegs K (emitStep ops cT side s f).2.node =
        some ([], if side then [Item.node (s.program.length + 1) false] ++ T
          else T ++ [Item.node (s.program.length + 1) false]) := by
  obtain ⟨S, T', hN', hM⟩ := hA.legs
  rw [hN] at hN'
  have hT : T' = T := by cases hN'; rfl
  subst hT
  have hK := hA.old.detached
  cases side
  · have hLm : f.left = some m := hm
    cases hRo : f.right with
    | some a =>
      obtain ⟨e₁, e₂, -⟩ := emitStep_left_some_typed hK hdim PL ops MC hbl cT hA.old hA.sound hRo
        (hA.right a hRo) hLm (hA.left m hLm) hA.gen hM
      exact ⟨e₁, by simpa using e₂⟩
    | none =>
      obtain ⟨e₁, e₂, -⟩ := emitStep_left_none_typed hK hdim PL ops MC hbl cT hA.old hA.sound hRo hLm
        (hA.left m hLm) hA.gen hM
      exact ⟨e₁, by simpa using e₂⟩
  · have hRm : f.right = some m := hm
    cases hLo : f.left with
    | some a =>
      obtain ⟨e₁, e₂, -⟩ := emitStep_right_some_typed hK hdim PL ops MC hbl cT hA.old hA.sound hRm
        (hA.right m hRm) hLo (hA.left a hLo) hA.gen hM
      exact ⟨e₁, by simpa using e₂⟩
    | none =>
      obtain ⟨e₁, e₂, -⟩ := emitStep_right_none_typed hK hdim PL ops MC hbl cT hA.old hA.sound hRm hLo
        (hA.right m hRm) hA.gen hM
      exact ⟨e₁, by simpa using e₂⟩

end SymPlGH.Paper.Section14Record
