module

public import SymPlGH.Even.Direct.DenCapFamily
public import SymPlGH.Even.Direct.DenKappaRoute
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkRoute

/-!
# The walk of an entry at a tuple of codes against the replay values at a read cap

Lemmas 14.23 and 14.37, the diagonal rule of Section 14, Lemmas 14.22 and 14.36, at the typed datum of
Lemmas 13.25 and 14.37. At a read cap without rails the typed oracle of the walk at a tuple of codes
(`rwOr`), read through the typed reading of the tuple (`rwDT`), and the replay value select words of two halves with one
second half, the walk word diagonal (`capHalves_rwOr`): the walk runs on the compressed program with the split merged
table, its twists of the decorations read off the typing table (`routeKappaL_types_pairValue`), so `capHalves_family`
applies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Walk

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) =
    (C₀.datum f conj).readerCount a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (X : CompressedExpansion (C₀.datum f conj).signature)
  (tl : Letter → Equiv.Perm V → Letter) (loT : Letter → Fin (C.datum f conj).letters)
  (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act (C₀.datum f conj).readerCount hreaders τ)
  (pv : ℕ → (C.datum f conj).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm V)

/-- **The typed oracle of the walk of an entry at a tuple of codes and the replay value select words of two halves with
one second half at a read cap without rails, the walk word diagonal** (Lemmas 14.23 and 14.37, the
diagonal rule of Section 14,
at the typed datum, Lemmas 13.25 and 14.37): the walk on the compressed program `compactProg S Pc` with the split
merged table, read through the typed reading of the tuple, against the replay value over the replay program at the
same lifts (`capHalves_family`, `routeKappaL_types_pairValue`). -/
theorem capHalves_rwOr (st : ℕ × ℕ → (Equiv.Perm V) × Fin (C₀.datum f conj).letters) (hpos : ∀ a, 0 < (C₀.datum f
    conj).readerCount a)
    (hlo : ∀ x l, loT (tl x l) = (routeLiftedU C f conj s C₀).lo l (X.letterOf x)) (hmate : ∀ x, (routeLiftedU C f
        conj s C₀).σ (X.letterOf (dualLetter x)) = ((routeLiftedU C f conj s C₀).σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) ((routeLiftedU C f conj s C₀).σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, (C.datum f conj).letterSort (loT (dualLetter y)) = (C.datum f conj).letterSort (loT y))
    (c : CExpr (C₀.datum f conj).signature) (mk : StartMarks) (wp : CExpr (C₀.datum f conj).signature → List ℕ)
    (D₀ : List (Fin d) → DecoReading (C₀.datum f conj)) (Y : List (Fin d)) (huntyped : ∀ l a, un ((routeLiftedU C f
        conj s C₀).lo l a) = a)
    (hstart : ∀ lab x, ((D₀ Y).start lab (X.letterOf (dualLetter x))).val = ((D₀ Y).start lab (X.letterOf x)).val)
    (rail : Letter → Bool) (S : SharedPositions (C₀.datum f conj)) {P₀ Pc : DecoProgram} (ψ : ℕ → ℕ)
    (cv : List (ℕ × DecoSel (C₀.datum f conj) ℕ)) (origins : ℕ → List (KeyPiece (C₀.datum f conj))) (kinds : List ℕ)
    (rv : ℕ → DecoSel (C₀.datum f conj) ((C.datum f conj).Perms ⋊[actHom hτ.act hτ.mul] (Equiv.Perm V))) {κ₀ : ℕ →
        (Equiv.Perm V)} (tab : List (ℕ × ℕ))
    (origs : List (ℕ × List (KeyPiece (C₀.datum f conj)))) (h0 : S.words[0]? = some .one)
    (hpv : pv = pairValue hτ.act hτ.mul S.words
      (liftLeaf (routeLiftedU C f conj s C₀) code (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated
          (compactProg S Pc))) c Y))
    (hst : st = routeStart (routeLiftedU C f conj s C₀) X (eraseDecorated (compactProg S Pc)) c mk (labelDefault X
        (compactProg S Pc))) (hψ : ψ = KeyRuns.phiOf tab) (hcv : cv = S.turns)
    (horig : ∀ o, origins o = (origs.lookup o).getD [])
    (hκ₀ : ∀ i u, TypesNode (routeLiftedU C f conj s C₀) X.letterOf st (fun h => (pv h).right) P₀ i u →
      TypesNode (routeLiftedU C f conj s C₀) X.letterOf st (fun h => (pv h).right) P₀ i (κ₀ i))
    (K : ℕ → Prop) (lifts : List (List (Equiv.Perm V)))
    (hlifts : lifts = slotLiftsC (routeLiftedU C f conj s C₀) X (eraseDecorated (compactProg S Pc)) wp
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated (compactProg S Pc))) 1 c) (hK : ∀ off, ¬ K off →
          cv.lookup off = none ∧ origins off = [])
    (hmv : ∀ off, K off → ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece (C₀.datum f conj)) ∈ origins off →
      w < P₀.length ∧ ψ w < Pc.length ∧ Pc.word (ψ w) = P₀.word w)
    (hrun : ∀ off, K off → kinds.getD off 0 ≠ 1 → kinds.getD off 0 ≠ 2 → kinds.getD off 0 ≠ 3 →
      PiecesShort X.letterOf (compactProg S P₀) (origins off))
    (hwhole : ∀ off, K off → (kinds.getD off 0 = 1 ∨ kinds.getD off 0 = 2 ∨ kinds.getD off 0 = 3) →
      (origins off).any (pieceHasRail (compactProg S P₀) rail) = true →
      ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece (C₀.datum f conj)) ∈ origins off → s = 0 ∧ e = (compactProg S
          P₀).len w ∧ offIn (compactProg S P₀) rail w b 0 ((compactProg S P₀).len w) = false)
    (hty : ∀ off, K off → TypedSelM hτ pv X.letterOf (compactProg S P₀) st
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
    (hrunN : RunsAlong (routeLiftedU C f conj s C₀) (lifts.getD k []) (decoSelLetters X.letterOf (compactProg S P₀)
      (normAt (compactProg S P₀).len (kinds.getD k 0)
        (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k))))
    (hrunM : RunsAlong (routeLiftedU C f conj s C₀) (lifts.getD k []) (decoSelLetters X.letterOf (compactProg S P₀)
      (mergedOracle (compactProg S P₀) pv rail (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) origins k)))
    (htyR : TypedSelM hτ pv X.letterOf P₀ st (rv k) (lifts.getD k [])) :
    ∃ m, ((decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (compactProg S Pc))
        (rwDT C f conj s C₀ A act (C₀.datum f conj).readerCount hreaders code X loT un hcount hτ (compactProg S Pc) c
            mk S.words D₀
          Y)).den
        (rwOr C f conj s C₀ A act (C₀.datum f conj).readerCount hreaders code X hreaders hτ (compactProg S Pc) c
          (normTurns (compactProg S Pc).len kinds (routeMerged S Pc tab rail S.turns origs).1)
          (routeMerged S Pc tab rail S.turns origs).2 wp Y k)).length = m + m ∧
      (DecoSel.den (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P₀)
        (tdReading (D₀ Y) loT un hcount (fun h => (pv h).left) P₀ act κ₀)
        (tdOracleL (routeLiftedU C f conj s C₀) X.letterOf hreaders P₀ (fun k => (rv k).map fun x => x.left) lifts
            k)).length = m + m ∧
      ((decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl (compactProg S Pc))
        (rwDT C f conj s C₀ A act (C₀.datum f conj).readerCount hreaders code X loT un hcount hτ (compactProg S Pc) c
            mk S.words D₀
          Y)).den
        (rwOr C f conj s C₀ A act (C₀.datum f conj).readerCount hreaders code X hreaders hτ (compactProg S Pc) c
          (normTurns (compactProg S Pc).len kinds (routeMerged S Pc tab rail S.turns origs).1)
          (routeMerged S Pc tab rail S.turns origs).2 wp Y k)).drop m =
      (DecoSel.den (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P₀)
        (tdReading (D₀ Y) loT un hcount (fun h => (pv h).left) P₀ act κ₀)
        (tdOracleL (routeLiftedU C f conj s C₀) X.letterOf hreaders P₀ (fun k => (rv k).map fun x => x.left) lifts
            k)).drop m ∧
      TurnDiag m ((C.datum f conj).posOf ((decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl
          (compactProg S Pc))
        (rwDT C f conj s C₀ A act (C₀.datum f conj).readerCount hreaders code X loT un hcount hτ (compactProg S Pc) c
            mk S.words D₀
          Y)).den
        (rwOr C f conj s C₀ A act (C₀.datum f conj).readerCount hreaders code X hreaders hτ (compactProg S Pc) c
          (normTurns (compactProg S Pc).len kinds (routeMerged S Pc tab rail S.turns origs).1)
          (routeMerged S Pc tab rail S.turns origs).2 wp Y k))) := by
  subst hpv hst hlifts
  exact capHalves_family hτ _ _ hpos hlo hmate hdual hsd (D₀ Y) un hcount huntyped hstart rail S ψ cv origins kinds rv
    tab origs (liftLeaf (routeLiftedU C f conj s C₀) code (EvenProg.outPC (routeLiftedU C f conj s C₀) X
        (eraseDecorated (compactProg S Pc))) c Y) h0 rfl hψ hcv horig hκ₀
    (routeKappaL_types_pairValue (routeLiftedU C f conj s C₀) X (eraseDecorated (compactProg S Pc)) code hτ.act hτ.mul
        c Y mk S.words
      (compactProg S Pc))
    K _ hK hmv hrun hwhole hty k h2 hpM hmid hpR hsl hrunN hrunM htyR

end Walk

end SymPlGH.Record.Direct
