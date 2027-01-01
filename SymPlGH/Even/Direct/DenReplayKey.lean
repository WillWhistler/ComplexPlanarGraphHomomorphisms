module

public import SymPlGH.Even.Direct.DenRailOff

/-!
# The walk values against the replay values

Lemma 14.37, at the typed datum of Lemmas 13.27 and 14.37. At a key
whose pieces carry a rail, when no slot of the value is on the rails, the merged value and the replay value have the
same slots off the rails, so the same slots, and select one word; at the other keys the reset replay value is the
replay value (`den_replay_key`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Den

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

/-- **The walk values over the compressed program select the words of the replay values** (Lemma 14.37 at the typed
datum), key by key, when at the keys with a rail no slot of the split merged value is on the rails: there the slots of
the split merged value and of the replay value are the same off the rails, hence the same, and the selected words agree
(`selAgreesOff_of_slotsOff` with no summed letter); at the other keys as in `den_mergedVal_railFree`. -/
theorem den_replay_key [RT.PrincipalReaders] (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (rail : Letter → Bool) (S : SharedPositions R₀) {P₀ Pc : DecoProgram} (ψ : ℕ → ℕ)
    (cv : List (ℕ × DecoSel R₀ ℕ)) (origins : ℕ → List (KeyPiece R₀)) (kinds : List ℕ)
    (rv : ℕ → DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {κ₀ κ' : ℕ → H}
    (hκ₀ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P₀ i u →
      TypesNode T lo st (fun h => (pv h).right) P₀ i (κ₀ i))
    (hκ' : ∀ i u, TypesNode T lo st (fun h => (pv h).right) (compactProg S Pc) i u →
      TypesNode T lo st (fun h => (pv h).right) (compactProg S Pc) i (κ' i))
    (K : ℕ → Prop) (lifts : List (List H)) (hK : ∀ off, ¬ K off → cv.lookup off = none ∧ origins off = [])
    (hmv : ∀ off, K off → ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ origins off →
      w < P₀.length ∧ ψ w < Pc.length ∧ Pc.word (ψ w) = P₀.word w)
    (hrun : ∀ off, K off → kinds.getD off 0 ≠ 1 → kinds.getD off 0 ≠ 2 → kinds.getD off 0 ≠ 3 →
      RunsAlong T (lifts.getD off []) (decoSelLetters lo (compactProg S P₀)
        (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins off)) ∨
        PiecesShort lo (compactProg S P₀) (origins off))
    (hwhole : ∀ off, K off → (kinds.getD off 0 = 1 ∨ kinds.getD off 0 = 2 ∨ kinds.getD off 0 = 3) →
      (origins off).any (pieceHasRail (compactProg S P₀) rail) = true →
      ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ origins off → s = 0 ∧ e = (compactProg S P₀).len w ∧
        offIn (compactProg S P₀) rail w b 0 ((compactProg S P₀).len w) = false)
    (hty : ∀ off, K off → TypedSelM hτ pv lo (compactProg S P₀) st
      (normAt (compactProg S P₀).len (kinds.getD off 0)
        (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins off))
      (lifts.getD off []))
    (k : ℕ)
    (hpN : (origins k).any (pieceHasRail (compactProg S P₀) rail) = false →
      PathTerm (normAt (compactProg S P₀).len (kinds.getD k 0)
        (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k)))
    (hpR : (origins k).any (pieceHasRail (compactProg S P₀) rail) = false → PathTerm (rv k))
    (hsl : (origins k).any (pieceHasRail (compactProg S P₀) rail) = false →
      CutGraph.slotDataM hτ pv P₀ (rv k) = CutGraph.slotDataM hτ pv (compactProg S P₀)
        (normAt (compactProg S P₀).len (kinds.getD k 0)
          (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k)))
    (hrunN : (origins k).any (pieceHasRail (compactProg S P₀) rail) = false →
      RunsAlong T (lifts.getD k []) (decoSelLetters lo (compactProg S P₀)
        (normAt (compactProg S P₀).len (kinds.getD k 0)
          (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k))) ∨
        RunLiftsIn T lo (compactProg S P₀) (normAt (compactProg S P₀).len (kinds.getD k 0)
          (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k))
          (lifts.getD k []) ∧ RunLiftsIn T lo P₀ (rv k) (lifts.getD k []))
    (htyR : (origins k).any (pieceHasRail (compactProg S P₀) rail) = true →
      TypedSelM hτ pv lo P₀ st (rv k) (lifts.getD k []))
    (hslR : (origins k).any (pieceHasRail (compactProg S P₀) rail) = true →
      List.Forall₂ (CutGraph.SameSlotOff hτ lo rail) (CutGraph.slotDataM hτ pv (compactProg S P₀)
        (normAt (compactProg S P₀).len (kinds.getD k 0)
          (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k)))
        (CutGraph.slotDataM hτ pv P₀ (rv k)))
    (hliftsR : (origins k).any (pieceHasRail (compactProg S P₀) rail) = true →
      CutGraph.usedLifts T lo (compactProg S P₀) (normAt (compactProg S P₀).len (kinds.getD k 0)
          (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k))
          (lifts.getD k []) =
        CutGraph.usedLifts T lo P₀ (rv k) (lifts.getD k []))
    (hnr : (origins k).any (pieceHasRail (compactProg S P₀) rail) = true →
      ∀ x, Sum.inl x ∈ CutGraph.slotDataM hτ pv (compactProg S P₀)
        (normAt (compactProg S P₀).len (kinds.getD k 0)
          (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k)) →
        rail x.1.1 = false) :
    DecoSel.den (typedDecoProgram T lo tl (compactProg S Pc))
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) (compactProg S Pc) act κ')
        (tdOracleL T lo hreaders (compactProg S Pc) (fun k => (normAt (compactProg S Pc).len (kinds.getD k 0)
          (mergedOracle (compactProg S Pc) pv rail (cv.map fun t => (t.1, t.2.shiftRefs Pc.length))
            (fun k => (origins k).map (movePiece ψ)) k)).map fun x => x.left) lifts k) =
      DecoSel.den (typedDecoProgram T lo tl P₀)
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P₀ act κ₀)
        (tdOracleL T lo hreaders P₀ (fun k => (rv k).map fun x => x.left) lifts k) := by
  classical
  by_cases hr : (origins k).any (pieceHasRail (compactProg S P₀) rail) = true
  · let κc : ℕ → H := fun i =>
      if h : ∃ u, TypesNode T lo st (fun h => (pv h).right) (compactProg S P₀) i u then h.choose else 1
    have hκc : ∀ i u, TypesNode T lo st (fun h => (pv h).right) (compactProg S P₀) i u →
        TypesNode T lo st (fun h => (pv h).right) (compactProg S P₀) i (κc i) := by
      intro i u hu
      have he : ∃ u, TypesNode T lo st (fun h => (pv h).right) (compactProg S P₀) i u := ⟨u, hu⟩
      simp only [κc, he, ↓reduceDIte]
      exact he.choose_spec
    have hk : K k := by
      by_contra hk
      rw [(hK k hk).2] at hr
      exact absurd hr (by simp)
    rw [den_tdOracleL_split hτ pv st hpos hlo hmate hdual hsd D₀ untyped hcount rail S ψ cv origins kinds hκc hκ' K
      lifts hK hmv hrun hwhole hty k]
    simp only [tdOracleL]
    have h := selAgreesOff_of_slotsOff hτ pv st hpos hlo hmate hdual hsd D₀ untyped hcount hκc hκ₀ rail
      (fun _ => false) (hty k hk) (htyR hr) (hslR hr) (hliftsR hr)
      (fun x hx hx1 => absurd hx1 (by rw [hnr hr x hx]; decide))
    have he := h.2
    simpa only [eraseSummed, Bool.not_false, List.filter_true] using he
  · have hr' : (origins k).any (pieceHasRail (compactProg S P₀) rail) = false := by simpa using hr
    exact den_mergedVal_railFree hτ pv st hpos hlo hmate hdual hsd D₀ untyped hcount rail S ψ cv origins kinds rv hκ₀
      hκ' K lifts hK hmv hrun hwhole hty k (hpN hr') (hpR hr') (hsl hr') (hrunN hr')

end Den

end SymPlGH.Record.Direct
