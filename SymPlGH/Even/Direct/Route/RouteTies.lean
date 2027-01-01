module

public import SymPlGH.Even.Direct.Route.RouteTableReps
public import SymPlGH.Even.Direct.Route.RoutePhysicalWord
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandCompat

/-!
# The reader slots of the COPY entries: tied to the ports or internal

Lemma 14.34 (every strand of the expansion of Lemma 14.23 has a chosen start, and its position at a piece is the start
variable carried along the strand), Theorem 14.1 (COPY of a strand), Lemma 14.7.

COPY on the word `a :: [b_1, …, b_m]` of rail letters is the unit state of `a`, its leg duplicated for `b_m`, …, `b_1`
(innermost first). Its reader slots, in the order of `readSlots`, are the slot of the unit state (index `0`) and the
pairs (a-slot, b-slot) of the duplications of `b_m`, …, `b_1` (indices `1, 2`, …, `2m - 1, 2m`). The positions of its
output, at the empty input word, are the values of the slots `tieIdx m`: the a-slot of the outermost duplication for
the leg `a`, the b-slot of the duplication of `b_j` for the leg `b_j` (`copyFoldOn_tie`, `copyRoute_tie`); the other
slots, `copyIntl m` (the unit state and the a-slots of the inner duplications, the leg `a` between duplications), are
internal. Every slot is either tied to exactly one port or internal (`copyIntl_tieIdx_perm`). No relation between the
slots of one duplication is used: the selections of a strand read in a Fourier basis need not be diagonal for COPY.
The one slot of a transport entry, the bounded read of its new current, is tied to that current (`trRead_tie`,
Lemma 14.37).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Tie

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)

/-- The positions of a selected word. -/
def posList (sw : SelWord R) : List ℕ := sw.map fun s => s.2.val

/-- **A reader layer on the empty word outputs its slot values.** -/
theorem posList_outSel_readsOn_nil : ∀ (ls : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)),
    posList (outSel couponOut (readsOn ls) ℓ []) = readVals (readsOn ls) ℓ
  | [], _ => rfl
  | a :: ls, ℓ => by
    change posList (([⟨a, ℓ.2.1.2⟩] : SelWord R) ++
      outSel couponOut (readsOn ls) ℓ.2.2 (([] : SelWord R).drop [a].length)) =
      [ℓ.2.1.2.val] ++ readVals (readsOn ls) ℓ.2.2
    rw [List.drop_nil, ← posList_outSel_readsOn_nil ls ℓ.2.2]
    rfl

/-- A read selection reads one value per letter. -/
theorem length_readVals_readsOn : ∀ (ls : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)),
    (readVals (readsOn ls) ℓ).length = ls.length
  | [], _ => rfl
  | a :: ls, ℓ => by
    change ([ℓ.2.1.2.val] ++ readVals (readsOn ls) ℓ.2.2).length = _
    rw [List.length_append, length_readVals_readsOn ls ℓ.2.2]
    simp [Nat.add_comm]

variable (P : Fin R.letters → Prop) (one : ∀ a, P a → Fin R.signature.coupons)
  (oneIn : ∀ a ha, R.signature.input (one a ha) = []) (oneOut : ∀ a ha, R.signature.output (one a ha) = [a])
  (dup : ∀ a b, P a → P b → Fin R.signature.coupons)
  (dupIn : ∀ a b ha hb, R.signature.input (dup a b ha hb) = [a])
  (dupOut : ∀ a b ha hb, R.signature.output (dup a b ha hb) = [a, b])

end Tie

section Route

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ}

namespace RouteCoupons

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K) (nodup : κ.names.Nodup)

end RouteCoupons

end Route

end SymPlGH.Record.Direct
