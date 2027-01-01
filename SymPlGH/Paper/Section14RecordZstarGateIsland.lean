module

public import SymPlGH.Paper.Section14RecordZstarGateNodes
public import SymPlGH.Paper.Section14RecordZstarGateDecoders
public import SymPlGH.Paper.Section14RecordZstarGateAligned

/-!
# The island core of a detached tree reads and selects well with its kept selections forward (Section 14.10, Step
'the name carried by a run'; Lemma 14.37)

The evaluation of a detached tree is the island core after the chain of legs of its bank wire, beside the identity of
the empty word. When the bank legs are dual readers and identities of one letter before the closure, a root leaf, and
the rest of the core is built from decoders aligned with orientations with the listed readouts of the rest of the
detached tree, the evaluation reads and selects well, and its kept selections for the island sites with the bank
start are forward (`nodeInv_island`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

theorem selMaskAt_shiftSrc {ob : Fin n → Bool} {c : CExpr S} {src : List (Option ℕ)} (h : SelMaskAt ob c src)
    (k : ℕ) : SelMaskAt ob c (shiftSrc k src) :=
  fun vb o q ls j v hm hv hk => h vb o q ls j v hm hv (getElem?_shiftSrc_ne k src _ hk)

/-- **The kept reads of decoders aligned with orientations are forward.** -/
theorem decGood_mask_aligned {ob : Fin n → Bool} {fc : Fin S.coupons → Bool} {c : CExpr S} (hc : DecGood c)
    {U : List (WrapUnit S)} (hA : ReadsAlignedO fc ob U (decoderUnits c)) :
    SelMaskAt ob c (decSrc (readoutUnits fc 0 U) 0 (decoderUnits c)) :=
  decGood_mask _ hc 0 fun idx kd m hD off u hR o hfl =>
    readsAlignedO_get hA 0 idx kd m hD off u (by simpa using hR) o hfl

section Kit

variable {P : PlusData} {Cat : PlusCatalogue P} {wsE : WordProgram} {ob : Fin P.R.letters → Bool}
  {rootK : CExpr P.R.signature → Prop} {d : ℕ}

/-- **The evaluation of a detached tree reads and selects well with its kept selections forward** for the island
sites with the bank start, when its bank legs are dual readers and identities of one letter before its closure, a
root leaf, and the rest of its core is built from decoders aligned with orientations with the listed readouts of the
rest of the detached tree. -/
theorem nodeInv_island (X : CompressedExpansion P.R.signature) (wsP : WordProgram) (fc : Fin P.R.signature.coupons → Bool)
    (c₁ : Fin d) {Rl core Pd : CExpr P.R.signature} {e pN root : ℕ × Bool} {l : ℕ}
    (hR : LegsDual wsE ob Rl) (hlenR : (reflSrc X wsP Rl).length = nVars Rl) (hroot : rootK (.table l pN root))
    (hcore : DecGood core) (hA : ReadsAlignedO fc ob (wrapUnits Pd) (decoderUnits core)) (k : ℕ)
    (F : List (Option (Fin d))) :
    NodeInv Cat wsE ob rootK (.tensor (.identity e) (.comp Rl (.comp (.table l pN root) core)))
      (reflSrc X wsP Rl ++ shiftSrc k ([] ++ shiftSrc 1 (islandSites fc c₁ Pd core).1), F) := by
  have hX := islandSites_eq_decSrc fc c₁ Pd core
  have hlc := decGood_length (readoutUnits fc 0 (wrapUnits Pd)) hcore 0
  refine ⟨.tensor (.atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))
      (.legs hR hroot (decGood_rdGood hcore)),
    .tensor (.atom (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h))
      (.comp (selGood_legsDual hR) (.comp (.atom (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h)) (decGood_selGood hcore))), ?_, ?_⟩
  · simp only [List.length_append, shiftSrc, List.length_map, List.nil_append, hlenR, hX, hlc]
    simp [nVars_tensor_sites, nVars_comp_sites, nVars, CExpr.varKinds]
  · have hid : PFrame Cat wsE ob rootK (.identity e) := frame_identity e
    have htab : PFrame Cat wsE ob rootK (.table l pN root) := frame_table l pN root
    have hcm : SelMaskAt ob core (shiftSrc k ([] ++ shiftSrc 1 (islandSites fc c₁ Pd core).1)) := by
      rw [List.nil_append, hX]
      exact selMaskAt_shiftSrc (selMaskAt_shiftSrc (decGood_mask_aligned hcore hA) 1) k
    have h2 : SelMaskAt ob (CExpr.comp (.table l pN root) core)
        (shiftSrc k ([] ++ shiftSrc 1 (islandSites fc c₁ Pd core).1)) :=
      selMaskAt_frame hcm htab.2.2 rfl (Or.inl ⟨fun _ => rfl, fun _ _ => rfl⟩)
    have h3 := selMaskAt_append (selMaskAt_noSel (noSel_legsDual hR) (reflSrc X wsP Rl)) h2 hlenR
      (c := CExpr.comp Rl (.comp (.table l pN root) core)) (fun _ => rfl) (fun _ _ => rfl)
    exact selMaskAt_frame h3 hid.2.2 rfl (Or.inl ⟨fun _ => rfl, fun _ _ => rfl⟩)

end Kit

end SymPlGH.Paper.Section14Record
