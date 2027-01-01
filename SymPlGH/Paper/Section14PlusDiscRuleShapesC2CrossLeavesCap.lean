module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Base
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPieces

/-!
# The read caps and read cups of a crossing wrap at one slot (Lemma 14.51)

In the proof of Lemma 14.51 (Rule 2) the cup of a numbered letter pairs a summand with its image under the matching,
and the crossings of the letter with the colour wires bend the letter along a cup and a cap. At the expansion `D⁺` a
cap is read at its input (a layer of readers, then the genuine cap) and a cup at its output. At a consistent label the
readers fix the slots of the two letters (`unitOf_readCapT`, `unitOf_readCupT`). When the genuine cap is killed by the
readers of its input at two different slots, so is the read cap (`readCapT_kill`), and the reader of the dual letter
and that of the letter at one slot agree before it (`readCapT_inEq`); likewise the readers of the output of a read cup
at one slot agree on it when those at two different slots kill the genuine cup (`readCupT_outEq`, `readCupT_kill`).
The genuine caps and cups of the letters of an even datum satisfy these hypotheses
(`readCap_datumCapE_inEq`, `readCap_datumCapE_kill`, `readCup_datumCupE_outEq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

section ReadCap

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The value at the unit of a read cap**: the genuine cap after the readers of its input at the slots fixed by the
labels of the reader layer. -/
theorem unitOf_readCapT {y' y : Fin R.letters} (capT : Expr R.signature [y', y] [])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (readsOn (S := R.signature) [y', y]) capT))
    (hc : R.ConsistentNode laws (Expr.comp (readsOn (S := R.signature) [y', y]) capT) ℓ) :
    R.unitOf laws (Expr.comp (readsOn (S := R.signature) [y', y]) capT) ℓ =
      R.unitOf laws capT ℓ.2.2 * R.selAt laws [y', y] (readsPos [y', y] ℓ.2.1) := by
  rw [R.unitOf_comp laws _ capT ℓ hc, unitOf_readsOn laws [y', y] ℓ.2.1 hc.1]

/-- **The value at the unit of a read cup**: the genuine cup followed by the readers of its output at the slots fixed
by the labels of the reader layer. -/
theorem unitOf_readCupT {y y' : Fin R.letters} (cupT : Expr R.signature [] [y, y'])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp cupT (readsOn (S := R.signature) [y, y'])))
    (hc : R.ConsistentNode laws (Expr.comp cupT (readsOn (S := R.signature) [y, y'])) ℓ) :
    R.unitOf laws (Expr.comp cupT (readsOn (S := R.signature) [y, y'])) ℓ =
      R.selAt laws [y, y'] (readsPos [y, y'] ℓ.2.2) * R.unitOf laws cupT ℓ.2.1 := by
  rw [R.unitOf_comp laws cupT _ ℓ hc, unitOf_readsOn laws [y, y'] ℓ.2.2 hc.2.1]

/-- The readers of a two-letter word at the slots of a function agree with those at the slots of its first two
values. -/
theorem selAt_pair_eq_ite (a b : Fin R.letters) (r : ℕ → ℕ) :
    R.selAt laws [a, b] r = R.selAt laws [a, b] (fun k => if k = 0 then r 0 else r 1) := by
  refine selAt_eq_of_agree laws [a, b] fun k hk => ?_
  rcases k with _ | _ | k
  · rfl
  · rfl
  · simp at hk

/-- **A read cap is killed by the readers of its input at two different slots** (Lemma 14.51, the pairing of a
numbered letter with its dual; Lemma 14.23): when the genuine cap is killed by the readers of its input at any two
different slots. -/
theorem readCapT_kill {y' y : Fin R.letters} (capT : Expr R.signature [y', y] [])
    (hK : ∀ i j : ℕ, i ≠ j → ∀ ℓk, R.ConsistentNode laws capT ℓk →
      R.unitOf laws capT ℓk * R.selAt laws [y', y] (fun k => if k = 0 then i else j) = 0)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (readsOn (S := R.signature) [y', y]) capT))
    (hc : R.ConsistentNode laws (Expr.comp (readsOn (S := R.signature) [y', y]) capT) ℓ) (i j : ℕ) (hij : i ≠ j) :
    R.unitOf laws (Expr.comp (readsOn (S := R.signature) [y', y]) capT) ℓ *
      R.selAt laws [y', y] (fun k => if k = 0 then i else j) = 0 := by
  classical
  rw [unitOf_readCapT laws capT ℓ hc, Matrix.mul_assoc, R.selAt_mul laws]
  by_cases hag : R.Agree [y', y] (readsPos [y', y] ℓ.2.1) (fun k => if k = 0 then i else j)
  · simp only [hag, ↓reduceIte]
    rw [selAt_pair_eq_ite laws _ _ _]
    have h0 : readsPos [y', y] ℓ.2.1 0 = i := hag 0 (by simp)
    have h1 : readsPos [y', y] ℓ.2.1 1 = j := hag 1 (by simp)
    rw [h0, h1]
    exact hK i j hij _ hc.2.1
  · simp only [hag, ↓reduceIte]
    rw [Matrix.mul_zero]

/-- **The reader of the dual letter and that of the letter at one slot agree before a read cap** (Lemmas 14.23 and
14.51): the genuine cap being killed by the readers of its input at any two different slots. -/
theorem readCapT_inEq {y' y : Fin R.letters} (capT : Expr R.signature [y', y] [])
    (hK : ∀ i j : ℕ, i ≠ j → ∀ ℓk, R.ConsistentNode laws capT ℓk →
      R.unitOf laws capT ℓk * R.selAt laws [y', y] (fun k => if k = 0 then i else j) = 0) (n : ℕ) :
    InEqProp R laws (optPos [some n, none]) (optPos [none, some n]) _ _
      (Expr.comp (readsOn (S := R.signature) [y', y]) capT) :=
  fun ℓ hc => selAtO_inEq_of_kill _ (fun i j hij => readCapT_kill laws capT hK ℓ hc i j hij) n

/-- **A read cup is killed by the readers of its output at two different slots** (Lemma 14.23): when the genuine cup
is. -/
theorem readCupT_kill {y y' : Fin R.letters} (cupT : Expr R.signature [] [y, y'])
    (hK : ∀ i j : ℕ, i ≠ j → KillProp R laws (optPos [some i, some j]) _ _ cupT)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp cupT (readsOn (S := R.signature) [y, y'])))
    (hc : R.ConsistentNode laws (Expr.comp cupT (readsOn (S := R.signature) [y, y'])) ℓ) (i j : ℕ) (hij : i ≠ j) :
    R.selAt laws [y, y'] (fun k => if k = 0 then i else j) *
      R.unitOf laws (Expr.comp cupT (readsOn (S := R.signature) [y, y'])) ℓ = 0 := by
  classical
  rw [unitOf_readCupT laws cupT ℓ hc, ← Matrix.mul_assoc, R.selAt_mul laws]
  by_cases hag : R.Agree [y, y'] (fun k => if k = 0 then i else j) (readsPos [y, y'] ℓ.2.2)
  · simp only [hag, ↓reduceIte]
    have hk := hK i j hij ℓ.2.1 hc.1
    rw [selAtO_pair_some_some laws y y' i j] at hk
    exact hk
  · simp only [hag, ↓reduceIte]
    rw [Matrix.zero_mul]

/-- **The reader of the letter and that of its dual at one slot agree on a read cup** (Lemmas 14.23 and 14.51): the
genuine cup being killed by the readers of its output at any two different slots. -/
theorem readCupT_outEq {y y' : Fin R.letters} (cupT : Expr R.signature [] [y, y'])
    (hK : ∀ i j : ℕ, i ≠ j → KillProp R laws (optPos [some i, some j]) _ _ cupT) (n : ℕ) :
    OutEqProp R laws (optPos [some n, none]) (optPos [none, some n]) _ _
      (Expr.comp cupT (readsOn (S := R.signature) [y, y'])) :=
  fun ℓ hc => selAtO_outEq_of_kill _ (fun i j hij => readCupT_kill laws cupT hK ℓ hc i j hij) n

end ReadCap

section Datum

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

include hf hc in
/-- **The read cap coupon of a letter of an even datum is killed by the readers of its input at two different slots**
(Lemmas 13.19, 14.23 and 14.51). -/
theorem readCap_datumCapE_kill (laws : (C.datum f conj).Laws) (b : Fin (2 * names.length))
    (ℓ : Expr.Labels (C.datum f conj).Perms (C.datum f conj).readerCount
      (Expr.comp (readsOn (S := (C.datum f conj).signature) [(C.datum f conj).dual b, b]) (datumCapE (C.datum f conj) b)))
    (hcn : (C.datum f conj).ConsistentNode laws
      (Expr.comp (readsOn (S := (C.datum f conj).signature) [(C.datum f conj).dual b, b]) (datumCapE (C.datum f conj) b))
      ℓ) (i j : ℕ) (hij : i ≠ j) :
    (C.datum f conj).unitOf laws
        (Expr.comp (readsOn (S := (C.datum f conj).signature) [(C.datum f conj).dual b, b])
          (datumCapE (C.datum f conj) b)) ℓ *
      (C.datum f conj).selAt laws [(C.datum f conj).dual b, b] (fun k => if k = 0 then i else j) = 0 :=
  readCapT_kill laws _ (fun i j hij ℓk hk => by
    rw [unitOf_datumCapE laws b ℓk hk]
    exact C.capDiag_ne hf hc laws b i j hij) ℓ hcn i j hij

include hf hc in
/-- **The reader of the dual letter and that of the letter at one slot agree before the read cap coupon of a letter
of an even datum** (Lemmas 13.19, 14.23 and 14.51). -/
theorem readCap_datumCapE_inEq (laws : (C.datum f conj).Laws) (b : Fin (2 * names.length)) (n : ℕ) :
    InEqProp (C.datum f conj) laws (optPos [some n, none]) (optPos [none, some n]) _ _
      (Expr.comp (readsOn (S := (C.datum f conj).signature) [(C.datum f conj).dual b, b])
        (datumCapE (C.datum f conj) b)) :=
  readCapT_inEq laws _ (fun i j hij ℓk hk => by
    rw [unitOf_datumCapE laws b ℓk hk]
    exact C.capDiag_ne hf hc laws b i j hij) n

include hf hc in
/-- **The reader of the letter and that of its dual at one slot agree on the read cup coupon of a letter of an even
datum** (Lemmas 13.19, 14.23 and 14.51). -/
theorem readCup_datumCupE_outEq (laws : (C.datum f conj).Laws) (b : Fin (2 * names.length)) (n : ℕ) :
    OutEqProp (C.datum f conj) laws (optPos [some n, none]) (optPos [none, some n]) _ _
      (Expr.comp (datumCupE (C.datum f conj) b) (readsOn (S := (C.datum f conj).signature)
        [b, (C.datum f conj).dual b])) :=
  readCupT_outEq laws _ (fun i j hij => killProp_datumCupE C hf hc laws b i j hij) n

end Datum

end SymPlGH.Paper.StepsDiscs
