module

public import SymPlGH.Even.Direct.DenCapTurns
public import SymPlGH.Even.Direct.DenFamilyOracle

/-!
# The walk of an entry against the replay values at a read cap

Lemmas 14.23 and 14.37, the diagonal rule of Section 14, Lemmas 14.22 and 14.36, at the typed datum. At a read cap whose
key carries no rail, the oracle of the walk reads the split merged value over the compressed program, which selects the
word of the split merged value over the replay program (`tableOracle_normTurns_routeMerged`, `den_tdOracleL_split`). The
merged value along one path with its letter midpoint aligned and the replay value with its slots select words of two
halves with one second half, the walk word diagonal (`capHalves_family`, from `capHalves_den`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Family

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

/-- **At a read cap without rails the walk of an entry and the replay value select words of two halves with one second
half, the walk word diagonal** (Lemmas 14.23 and 14.37, the diagonal rule of Section 14, at the
typed datum): the oracle of the
walk reads the split merged value over the replay program (`tableOracle_normTurns_routeMerged`, `den_tdOracleL_split`);
the merged value lies along one path with its letter midpoint aligned, the replay value has its slots and is typed, and
the lifts run along the letters of the merged value and of its split (`capHalves_den`). -/
theorem capHalves_family (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (huntyped : ∀ l a, untyped (T.lo l a) = a)
    (hstart : ∀ lab x, (D₀.start lab (lo (dualLetter x))).val = (D₀.start lab (lo x)).val)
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
    (k : ℕ) (h2 : kinds.getD k 0 = 2)
    (hpM : PathTerm (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length))
      origins k))
    (hmid : 2 * (((mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length))
        origins k).refs.take (midRefs (compactProg S P₀).len (mergedOracle (compactProg S P₀) pv rail
          (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k))).map fun r => (compactProg S P₀).len r.1).sum =
      ((mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length))
        origins k).refs.map fun r => (compactProg S P₀).len r.1).sum)
    (hpR : PathTerm (rv k))
    (hsl : CutGraph.slotDataM hτ pv P₀ (rv k) = CutGraph.slotDataM hτ pv (compactProg S P₀)
      (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k))
    (hrunN : RunsAlong T (lifts.getD k []) (decoSelLetters lo (compactProg S P₀)
      (normAt (compactProg S P₀).len (kinds.getD k 0)
        (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k))))
    (hrunM : RunsAlong T (lifts.getD k []) (decoSelLetters lo (compactProg S P₀)
      (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k)))
    (htyR : TypedSelM hτ pv lo P₀ st (rv k) (lifts.getD k [])) :
    ∃ m, (DecoSel.den (typedDecoProgram T lo tl (compactProg S Pc))
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) (compactProg S Pc) act κ')
        (tdOracleL T lo hreaders (compactProg S Pc)
          (tableOracle (normTurns (compactProg S Pc).len kinds (routeMerged S Pc tab rail S.turns origs).1)
            (fun m => (pairValue hτ.act hτ.mul (routeMerged S Pc tab rail S.turns origs).2 leaf m).left)) lifts
          k)).length = m + m ∧
      (DecoSel.den (typedDecoProgram T lo tl P₀) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P₀ act κ₀)
        (tdOracleL T lo hreaders P₀ (fun k => (rv k).map fun x => x.left) lifts k)).length = m + m ∧
      (DecoSel.den (typedDecoProgram T lo tl (compactProg S Pc))
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) (compactProg S Pc) act κ')
        (tdOracleL T lo hreaders (compactProg S Pc)
          (tableOracle (normTurns (compactProg S Pc).len kinds (routeMerged S Pc tab rail S.turns origs).1)
            (fun m => (pairValue hτ.act hτ.mul (routeMerged S Pc tab rail S.turns origs).2 leaf m).left)) lifts
          k)).drop m =
      (DecoSel.den (typedDecoProgram T lo tl P₀) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P₀ act κ₀)
        (tdOracleL T lo hreaders P₀ (fun k => (rv k).map fun x => x.left) lifts k)).drop m ∧
      TurnDiag m (RT.posOf (DecoSel.den (typedDecoProgram T lo tl (compactProg S Pc))
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) (compactProg S Pc) act κ')
        (tdOracleL T lo hreaders (compactProg S Pc)
          (tableOracle (normTurns (compactProg S Pc).len kinds (routeMerged S Pc tab rail S.turns origs).1)
            (fun m => (pairValue hτ.act hτ.mul (routeMerged S Pc tab rail S.turns origs).2 leaf m).left)) lifts
          k))) := by
  classical
  let κc : ℕ → H := fun i =>
    if h : ∃ u, TypesNode T lo st (fun h => (pv h).right) (compactProg S P₀) i u then h.choose else 1
  have hκc : ∀ i u, TypesNode T lo st (fun h => (pv h).right) (compactProg S P₀) i u →
      TypesNode T lo st (fun h => (pv h).right) (compactProg S P₀) i (κc i) := by
    intro i u hu
    have he : ∃ u, TypesNode T lo st (fun h => (pv h).right) (compactProg S P₀) i u := ⟨u, hu⟩
    simp only [κc, he, ↓reduceDIte]
    exact he.choose_spec
  have htyk : TypedSelM hτ pv lo (compactProg S P₀) st
      (normAt (compactProg S P₀).len (kinds.getD k 0)
        (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k))
      (lifts.getD k []) := by
    by_cases hk : K k
    · exact hty k hk
    · obtain ⟨hcv', ho⟩ := hK k hk
      rw [mergedOracle_off _ pv rail cv _ origins k hcv' ho, normAt_lit_nil]
      trivial
  rw [h2, normAt_cap] at htyk hrunN
  have hsplit := den_tdOracleL_split hτ pv st hpos hlo hmate hdual hsd D₀ untyped hcount rail S ψ cv origins kinds
    hκc hκ' K lifts hK hmv (fun off hk h1 h2 h3 => Or.inr (hrun off hk h1 h2 h3)) hwhole hty k
  have hcapH := capHalves_den hτ st D₀ untyped pv hpos hlo hmate hdual hsd hcount huntyped hstart
    (P := compactProg S P₀) (P' := P₀) hκc hκ₀ hpM hmid hpR hsl hrunN hrunM htyk htyR
  have hW : DecoSel.den (typedDecoProgram T lo tl (compactProg S Pc))
      (tdReading D₀ loT untyped hcount (fun h => (pv h).left) (compactProg S Pc) act κ')
      (tdOracleL T lo hreaders (compactProg S Pc)
        (tableOracle (normTurns (compactProg S Pc).len kinds (routeMerged S Pc tab rail S.turns origs).1)
          (fun m => (pairValue hτ.act hτ.mul (routeMerged S Pc tab rail S.turns origs).2 leaf m).left)) lifts k) =
      DecoSel.den (typedDecoProgram T lo tl (compactProg S P₀))
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) (compactProg S P₀) act κc)
        (typedSelL T lo hreaders (compactProg S P₀)
          ((capNorm (compactProg S P₀).len (mergedOracle (compactProg S P₀) pv rail
            (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k)).map fun x => x.left) (lifts.getD k [])) := by
    have ho : origins = fun o => (origs.lookup o).getD [] := funext horig
    subst hpv hψ hcv ho
    simp only [tdOracleL] at hsplit ⊢
    rw [tableOracle_normTurns_routeMerged hτ S Pc tab rail origs _ kinds leaf h0 k, hsplit, h2, normAt_cap]
  rw [hW]
  simp only [tdOracleL]
  exact hcapH

end Family

end SymPlGH.Record.Direct
