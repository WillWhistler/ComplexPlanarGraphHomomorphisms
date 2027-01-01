module

public import SymPlGH.Even.Direct.DenLeafLifts

/-!
# The replay values with the rails reset, and the walk values over the compressed program

Lemma 14.37 (the rails are summed: a stretch of rails carries no member), at the
typed datum of Lemmas 13.25, 13.27 and 14.37.

The walk reads the value of a key with a rail piece by piece, block by block: a block on the rails from the node of
its piece under `1`, a block off the rails from the node of the reference of its part (`mergeKey`); these lie below a
bound when the nodes of the pieces and of the references do (`refsBelow_mergeKey_rail`). The **replay values with the
rails reset** (`resetVal`) are these values, split by the kinds of their word nodes, at the keys with a rail, and the
replay values at the other keys. The walk values over the compressed program select, at every key, the word of the
reset replay value over the replay program with the standalone nodes after it (`den_resetVal_key`): at a key with a rail
the reset value is the split merged value; at a key without one the walk value is the compact value, whose slots are
those of the replay value. At a key without rails the walk value selects the word of the replay value over the replay
program itself (`den_mergedVal_railFree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Terms on the first nodes of a program -/

section Below

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type}

variable [Group G] (P : DecoProgram) (dv : ℕ → G)

end Below

/-! ## The replay values with the rails reset -/

section Reset

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} [Group G]

end Reset

/-! ## The walk values against the reset replay values -/

section Den

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

/-- **At a key without rails the walk value over the compressed program selects the word of the replay value over
the replay program** (Lemma 14.37 at the typed datum, Lemmas 13.25, 13.27 and 14.37): the walk
value selects the word of the split merged value over `compactProg S P₀` (`den_tdOracleL_split`), which lies with the
replay value along one path with the same slots, read at lifts running along the letters of the split value or
running inside the references of both (`den_typedSelL_of_slotDataM_or`). -/
theorem den_mergedVal_railFree [RT.PrincipalReaders]
    (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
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
    (hpN : PathTerm (normAt (compactProg S P₀).len (kinds.getD k 0)
        (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k)))
    (hpR : PathTerm (rv k))
    (hsl : CutGraph.slotDataM hτ pv P₀ (rv k) = CutGraph.slotDataM hτ pv (compactProg S P₀)
      (normAt (compactProg S P₀).len (kinds.getD k 0)
        (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k)))
    (hrunN : RunsAlong T (lifts.getD k []) (decoSelLetters lo (compactProg S P₀)
        (normAt (compactProg S P₀).len (kinds.getD k 0)
          (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k))) ∨
      RunLiftsIn T lo (compactProg S P₀) (normAt (compactProg S P₀).len (kinds.getD k 0)
          (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k))
        (lifts.getD k []) ∧ RunLiftsIn T lo P₀ (rv k) (lifts.getD k [])) :
    DecoSel.den (typedDecoProgram T lo tl (compactProg S Pc))
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) (compactProg S Pc) act κ')
        (tdOracleL T lo hreaders (compactProg S Pc) (fun k => (normAt (compactProg S Pc).len (kinds.getD k 0)
          (mergedOracle (compactProg S Pc) pv rail (cv.map fun t => (t.1, t.2.shiftRefs Pc.length))
            (fun k => (origins k).map (movePiece ψ)) k)).map fun x => x.left) lifts k) =
      DecoSel.den (typedDecoProgram T lo tl P₀)
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P₀ act κ₀)
        (tdOracleL T lo hreaders P₀ (fun k => (rv k).map fun x => x.left) lifts k) := by
  classical
  let κc : ℕ → H := fun i =>
    if h : ∃ u, TypesNode T lo st (fun h => (pv h).right) (compactProg S P₀) i u then h.choose else 1
  have hκc : ∀ i u, TypesNode T lo st (fun h => (pv h).right) (compactProg S P₀) i u →
      TypesNode T lo st (fun h => (pv h).right) (compactProg S P₀) i (κc i) := by
    intro i u hu
    have he : ∃ u, TypesNode T lo st (fun h => (pv h).right) (compactProg S P₀) i u := ⟨u, hu⟩
    simp only [κc, he, ↓reduceDIte]
    exact he.choose_spec
  rw [den_tdOracleL_split hτ pv st hpos hlo hmate hdual hsd D₀ untyped hcount rail S ψ cv origins kinds hκc hκ' K
    lifts hK hmv hrun hwhole hty k]
  simp only [tdOracleL]
  have htyk : TypedSelM hτ pv lo (compactProg S P₀) st
      (normAt (compactProg S P₀).len (kinds.getD k 0)
        (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k))
      (lifts.getD k []) := by
    by_cases hk : K k
    · exact hty k hk
    · obtain ⟨hcv, ho⟩ := hK k hk
      rw [mergedOracle_off _ pv rail cv _ origins k hcv ho, normAt_lit_nil]
      trivial
  exact (den_typedSelL_of_slotDataM_or hτ pv st hpos hlo hmate hdual hsd D₀ untyped hcount hκc hκ₀ hpN hpR hsl hrunN
    htyk).symm

end Den

end SymPlGH.Record.Direct
