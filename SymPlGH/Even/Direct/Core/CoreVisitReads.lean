module

public import SymPlGH.Even.Direct.Route.RouteBentReads
public import SymPlGH.Evaluation.Odd.Record.Core.CoreReachedOutputs
public import SymPlGH.Even.Direct.Core.CoreWalkMapSig

/-!
# The layers of readers of the output selected words of the visits of a core

Lemma 14.36 (the supports are pulled back through the positions and lists of `v`,
slot images of group words, which commute with `φ_κ`), Lemma 13.27, read in the labelled frame of
Lemmas 13.25 and 13.27.

At a visit of a core whose output selected word is the output of its node (`CoreVisit.OutAt`), the layer of readers
of the output selected word, read on given letters, has legs commuting with the operation when the codes of the
selected letters of the output of the node, read on those letters, at their left lift combine
(`coreVisit_reads_commutingLegs`, from `LiftedLetters.commutingLegs_readsOn_of_slots`). The codes of the selected
letters of the output of a visit combine at its map along a map of coupon signatures when they do at the visit
(`slotsCombine_outSel_mapSig`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr readsOn)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws} {readers : Fin n → ℕ}
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {q d : ℕ} (hq : R.slotWidth ≤ q) {N : ℕ}
  (op : Fin q → Fin q → Fin q → Fin q) (D : (Fin N → Fin q) → Prop)

/-- **The layer of readers of the output selected word of a visit has commuting legs** (Lemmas 13.27 and 14.36) when
the output selected word is the output of the node on the domain and the codes of the selected letters of that output,
read on the letters `u` (`TSel.orFirst`), at the left lift of `u` combine. -/
theorem coreVisit_reads_commutingLegs [R.PrincipalReaders] (hD : PreservesRelation op D)
    (code : R.Perms ↪ Fin d)
    (hr : ∀ a, readers a ≤ d) (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (A : H → Matrix R.Reg R.Reg L.K) {d' : ℕ} {Wk : CoreWalk R S H d' (T.moveSel readers hreaders) (Fin N → Fin q)}
    {w : CoreVisit.Of Wk} (hsv : CoreVisit.OutAt Wk D w) (hpos : ∀ a, 0 < readers a) (u : List (Fin n))
    (hc : SlotsCombine hq op D (fun z => T.selWord readers hreaders
      (TSel.orFirst hpos u (w.row.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z))
      (leftLift T.σ u w.row.ρ))) :
    T.CommutingLegs (RecordCodeLegs.ofSlots R hq laws) code hr mat A op w.row.ρ (readsOn (S := S) u) D
      (fun z => Expr.selReadsLabelsOn (S := S) u (TSel.orFirst hpos u ((Wk.AL z).den (w.sv z)))
        (TSel.letters_orFirst hpos u _)) :=
  T.commutingLegs_readsOn_of_slots hreaders hq op D code hr mat A u w.row.ρ
    (fun z => TSel.orFirst hpos u ((Wk.AL z).den (w.sv z))) (fun z => TSel.letters_orFirst hpos u _)
    (slotsCombine_congr_on hD (fun z hz => by rw [hsv z hz]) hc)


variable {S' : CouponSignature n} {f : Fin S.coupons → Fin S'.coupons} {d' : ℕ}
  {Wk : CoreWalk R S H d' (T.moveSel readers hreaders) (Fin N → Fin q)}

end SymPlGH.Evaluation.Odd.Record
