module

public import SymPlGH.Even.Direct.DenReplayKey
public import SymPlGH.Even.Direct.DenFamilyOracle

/-!
# The walk of an entry against the replay values

Lemmas 14.22, 14.23, 14.36 and 14.37 at the typed datum: the oracle of the walk of an entry reads the split
merged table at the values of the extended group words (`tableOracle_normTurns_routeMerged`), so it selects at every key
the word of the replay value (`den_replay_key`, `den_family_replay`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Family

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

/-- **The walk of an entry selects at every key the word of the replay value**
(Lemmas 14.22, 14.23, 14.36 and 14.37 at the
typed datum): its oracle reads the split merged values over the compressed program
(`tableOracle_normTurns_routeMerged`), and `den_replay_key` applies. -/
theorem den_family_replay [RT.PrincipalReaders] (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (rail : Letter → Bool) (S : SharedPositions R₀) {P₀ Pc : DecoProgram} (ψ : ℕ → ℕ)
    (cv : List (ℕ × DecoSel R₀ ℕ)) (origins : ℕ → List (KeyPiece R₀)) (kinds : List ℕ)
    (rv : ℕ → DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {κ₀ κ' : ℕ → H} (tab : List (ℕ × ℕ))
    (origs : List (ℕ × List (KeyPiece R₀))) (leaf : ℕ → RT.Perms × H) (h0 : S.words[0]? = some .one)
    (hpv : pv = pairValue hτ.act hτ.mul S.words leaf) (hψ : ψ = KeyRuns.phiOf tab) (hcv : cv = S.turns)
    (horig : ∀ o, origins o = (origs.lookup o).getD [])
    (hκ₀ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P₀ i u →
      TypesNode T lo st (fun h => (pv h).right) P₀ i (κ₀ i))
    (hκ' : ∀ i u, TypesNode T lo st (fun h => (pv h).right) (compactProg S Pc) i u →
      TypesNode T lo st (fun h => (pv h).right) (compactProg S Pc) i (κ' i))
    (K : ℕ → Prop) (lifts : List (List H)) (hK : ∀ off, ¬ K off → cv.lookup off = none ∧ origins off = [])
    (hmv : ∀ off, K off → ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ origins off →
      w < P₀.length ∧ ψ w < Pc.length ∧ Pc.word (ψ w) = P₀.word w)
    (hrun : ∀ off, K off → kinds.getD off 0 ≠ 1 → kinds.getD off 0 ≠ 2 → kinds.getD off 0 ≠ 3 →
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
        (tdOracleL T lo hreaders (compactProg S Pc)
          (tableOracle (normTurns (compactProg S Pc).len kinds (routeMerged S Pc tab rail S.turns origs).1)
            (fun m => (pairValue hτ.act hτ.mul (routeMerged S Pc tab rail S.turns origs).2 leaf m).left)) lifts k) =
      DecoSel.den (typedDecoProgram T lo tl P₀)
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P₀ act κ₀)
        (tdOracleL T lo hreaders P₀ (fun k => (rv k).map fun x => x.left) lifts k) := by
  have h := den_replay_key hτ pv st hpos hlo hmate hdual hsd D₀ untyped hcount rail S ψ cv origins kinds rv hκ₀ hκ'
    K lifts hK hmv (fun off hk h1 h2 h3 => Or.inr (hrun off hk h1 h2 h3)) hwhole hty k hpN hpR hsl hrunN htyR hslR
    hliftsR hnr
  have ho : origins = fun o => (origs.lookup o).getD [] := funext horig
  subst hpv hψ hcv ho
  simp only [tdOracleL] at h ⊢
  rw [tableOracle_normTurns_routeMerged hτ S Pc tab rail origs _ kinds leaf h0 k]
  exact h

end Family

end SymPlGH.Record.Direct
