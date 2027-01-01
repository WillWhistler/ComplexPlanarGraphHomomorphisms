module

public import SymPlGH.Even.Direct.TD.TDGateLegs
public import SymPlGH.Even.Direct.Typed.TypedImageSel

/-!
# The middle of a typed strip at every selected input

Lemma 14.37 (a word subdivision is the read gate of its letters on one gate
family; the enlarged leg `[Aᵛ, Aᵛ, A]`: the left rail and the leg port pass every letter, the right rail
is closed by its cap and opened again by its cup at every letter), at the lifts of the letters (Lemma 14.24).

A coupon of the typed datum outputs its selected word by kind: a passage keeps the slot of the travelling letter, a
cup outputs first slots. On the enlarged leg the left rail and the leg port pass a letter only through passages, so
their slots are kept; the right rail is capped and recreated by a cup, so it sits at its first slot after the letter.
The untyped slot change across a letter of a strip is `railReset`: the last letter of the leg at its first slot. The
gate law of the strips at an untyped selected input is `GateMid`; under it the gate fold of a typed strip word carries
a selected leg to the leg at the lift after the word, its slots changed by `stripMid` (`mid_tdGateFold`), and so does
the read gate of the word, its readers reading only the far and dual words (`mid_readFold_eq`,
`RouteIslandC.mid_typedStrip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The slot change across a letter of a strip -/

section Reset

variable {n : ℕ} (readers : Fin n → ℕ)

/-- **The right rail opened again**: the last letter of an untyped selected word at its first slot. -/
def railReset : TSel readers → TSel readers
  | [] => []
  | [x] => if h : 0 < readers x.1 then [⟨x.1, ⟨0, h⟩⟩] else [x]
  | x :: y :: r => x :: railReset (y :: r)

/-- **The slot change across a strip word of `k` letters**: none for the empty word, `railReset` otherwise. -/
def stripMid (k : ℕ) (t : TSel readers) : TSel readers := if k = 0 then t else railReset readers t

/-- Resetting the rails of a nonempty tail keeps the head. -/
theorem railReset_cons {x : Σ a : Fin n, Fin (readers a)} {t : TSel readers} (ht : t ≠ []) :
    railReset readers (x :: t) = x :: railReset readers t := by
  match t, ht with
  | _ :: _, _ => rfl

/-- Resetting the rails keeps the length. -/
theorem length_railReset : ∀ t : TSel readers, (railReset readers t).length = t.length
  | [] => rfl
  | [x] => by
      unfold railReset
      split_ifs <;> rfl
  | x :: y :: r => congrArg Nat.succ (length_railReset (y :: r))

/-- Resetting the rails keeps the letters. -/
theorem letters_railReset : ∀ t : TSel readers, TSel.letters (railReset readers t) = TSel.letters t
  | [] => rfl
  | [x] => by
      unfold railReset
      split_ifs <;> rfl
  | x :: y :: r => congrArg (List.cons x.1) (letters_railReset (y :: r))

/-- Resetting the rails is idempotent. -/
theorem railReset_railReset : ∀ t : TSel readers, railReset readers (railReset readers t) = railReset readers t
  | [] => rfl
  | [x] => by
      by_cases h : 0 < readers x.1
      · simp only [railReset, h, ↓reduceDIte]
      · simp only [railReset, h, ↓reduceDIte]
  | x :: y :: r => by
      have hne : railReset readers (y :: r) ≠ [] := by
        intro h
        have := congrArg List.length h
        rw [length_railReset] at this
        exact Nat.succ_ne_zero _ this
      change railReset readers (x :: railReset readers (y :: r)) = x :: railReset readers (y :: r)
      rw [railReset_cons readers hne, railReset_railReset (y :: r)]

end Reset

/-! ## The middle of a read gate is the middle of its gate fold -/

section Fold

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (far dualL : Fin R.letters → Fin R.letters)
  (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
    OExpr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))

/-- **The middle of the output of a read gate is the middle of the output of its gate fold** (Lemma 14.37): the
readers of
the read gate read only the far and dual words, so the inner port is the middle of the gate fold, at labels carried
from the read gate with their consistency. -/
theorem mid_readFold_eq (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (W Q : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (readFold far dualL nextPort gate W Q))
    (hc : R.ConsistentNode laws (readFold far dualL nextPort gate W Q) ℓ) (su : SelWord R) (hs : su.letters = Q) :
    ∃ ℓ' : Expr.Labels R.Perms R.readerCount (gateFold far dualL nextPort gate W Q),
      R.ConsistentNode laws (gateFold far dualL nextPort gate W Q) ℓ' ∧
      ((outSel couponOut (readFold far dualL nextPort gate W Q) ℓ su).drop W.length).take
          (innerPort nextPort W Q).length =
        ((outSel couponOut (gateFold far dualL nextPort gate W Q) ℓ' su).drop W.length).take
          (innerPort nextPort W Q).length := by
  obtain ⟨ℓ', hsel, hc'⟩ := outSel_castTarget_eq (laws := laws) couponOut
    (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q)) (gateFold far dualL nextPort gate W Q) ℓ.2.1
  refine ⟨ℓ', hc' hc.1, ?_⟩
  have hlx : (outSel couponOut (castTarget (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q))
      (gateFold far dualL nextPort gate W Q)) ℓ.2.1 su).letters =
      W.map far ++ (innerPort nextPort W Q ++ (W.map dualL).reverse) :=
    letters_outSel couponLetters _ ℓ.2.1 su hs
  change ((outSel couponOut (SymPlGH.Evaluation.Odd.Record.Expr.tensor (readsOn (W.map far))
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (innerPort nextPort W Q))
      (readsOn (W.map dualL).reverse))) ℓ.2.2 (outSel couponOut (castTarget (stripOut_eq far dualL nextPort W Q
      (innerPort nextPort W Q)) (gateFold far dualL nextPort gate W Q)) ℓ.2.1 su)).drop
        W.length).take (innerPort nextPort W Q).length = _
  rw [outSel_readLayers couponOut ℓ.2.2 hc.2.1 _ hlx, hsel su]
  have h₁ := length_outSel_readsOn_nil couponOut (W.map far) ℓ.2.2.2.1
  rw [List.length_map] at h₁
  have hlen : (List.take (innerPort nextPort W Q).length (List.drop (W.map far).length
      (outSel couponOut (gateFold far dualL nextPort gate W Q) ℓ' su))).length = (innerPort nextPort W Q).length := by
    have hl' := congrArg List.length ((congrArg SelWord.letters (hsel su)).symm.trans hlx)
    simp only [SelWord.letters, List.length_map, List.length_append, List.length_reverse] at hl'
    simp only [List.length_take, List.length_drop, List.length_map]
    omega
  rw [List.drop_left' h₁]
  simp only [List.length_map] at hlen ⊢
  rw [List.take_left' hlen]

end Fold

/-! ## The typed strips at every selected input -/

section Island

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
  (couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
    SelWord (TD.datum f conj))
  (readers : Fin (C.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  (un : Fin (TD.datum f conj).letters → Fin (C.datum f conj).letters)
  (hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x))

/-- **The gate law of the strips at a selected input** (Lemma 14.37 at the lifts): at a typed good letter and
a typed leg port of one lift, the middle of the output of the typed gate on a selected word of the port is the leg at
the lift after the letter, its untyped slots changed by `railReset` (the left rail and the leg port pass the letter,
the right rail is capped and opened again by its cup). -/
def GateMid : Prop :=
  ∀ a, D.good a → ∀ P, D.leg P → ∀ (l : Equiv.Perm V)
    (ℓg : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
      (D.tdGate I ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l)))
    (su : SelWord (TD.datum f conj)),
    (TD.datum f conj).ConsistentNode laws
      (D.tdGate I ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l)) ℓg →
    su.letters = (routeLifted TD f conj s).word P l →
    ((outSel couponOut (D.tdGate I ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l)) ℓg
        su).drop 1).take P.length =
      (routeLifted TD f conj s).selWord readers hreaders (railReset readers (untypeSel readers un hun su))
        ((routeLifted TD f conj s).σ a * l)

variable {D I couponOut readers hreaders un hun}

/-- **The gate fold of a typed strip word on a selected typed leg** (Lemma 14.37 at the lifts): under the gate
law of the strips, the middle of its output is the leg at the lift after the word, its untyped slots changed by
`stripMid` of the length of the word. -/
theorem mid_tdGateFold (hgm : D.GateMid I couponOut readers hreaders un hun)
    (couponLetters : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
      (couponOut k g su).letters = (TD.datum f conj).signature.output k)
    (hunlo : ∀ l a, un ((routeLifted TD f conj s).lo l a) = a) :
    ∀ (W : List (Fin (C.datum f conj).letters)), (∀ a ∈ W, D.good a) → ∀ (P : List (Fin (C.datum f conj).letters)),
      D.leg P → ∀ (l : Equiv.Perm V) (Q' : List (Fin (TD.datum f conj).letters)),
      Q' = (routeLifted TD f conj s).word P l →
      ∀ (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
        (gateFold D.tdFar D.tdDual D.tdNext (D.tdGate I) ((routeLifted TD f conj s).word W l) Q'))
        (su : SelWord (TD.datum f conj)),
      (TD.datum f conj).ConsistentNode laws
        (gateFold D.tdFar D.tdDual D.tdNext (D.tdGate I) ((routeLifted TD f conj s).word W l) Q') ℓ →
      su.letters = Q' →
      ((outSel couponOut (gateFold D.tdFar D.tdDual D.tdNext (D.tdGate I) ((routeLifted TD f conj s).word W l) Q')
          ℓ su).drop W.length).take P.length =
        (routeLifted TD f conj s).selWord readers hreaders (stripMid readers W.length (untypeSel readers un hun su))
          (wordPerm (routeLifted TD f conj s).σ W * l)
  | [], _, P, _, l, Q', hQ, ℓ, su, _, hs => by
      subst hQ
      have hl : su.length = P.length := by
        have h := congrArg List.length hs
        simp only [SelWord.letters, List.length_map] at h
        exact h.trans (LiftedLetters.length_word _ _ _)
      change (su.drop 0).take P.length = (routeLifted TD f conj s).selWord readers hreaders
        (untypeSel readers un hun su) (1 * l)
      rw [List.drop_zero, ← hl, List.take_length, one_mul]
      exact (selWord_untypeSel (routeLifted TD f conj s) readers hreaders un hun hunlo su P l hs).symm
  | a :: W, hW, P, hP, l, Q', hQ, ℓ, su, hc, hs => by
      subst hQ
      have ha : D.good a := hW a List.mem_cons_self
      have hW' : ∀ b ∈ W, D.good b := fun b hb => hW b (List.mem_cons_of_mem a hb)
      have hnx : D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l) =
          (routeLifted TD f conj s).word P ((routeLifted TD f conj s).σ a * l) :=
        D.gateLaws.typedNext_matched hP ha l
      have hnl : (D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l)).length =
          P.length := by
        rw [hnx]
        exact LiftedLetters.length_word _ _ _
      have hx := letters_outSel couponLetters (D.tdGate I ((routeLifted TD f conj s).lo l a)
        ((routeLifted TD f conj s).word P l)) ℓ.2.1 su hs
      have hlx : (outSel couponOut (D.tdGate I ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l))
          ℓ.2.1 su).length = P.length + 1 + 1 := by
        have := congrArg List.length hx
        simp only [SelWord.letters, List.length_map, List.length_append, List.length_cons, List.length_nil,
          hnl] at this
        omega
      have hg := hgm a ha P hP l ℓ.2.1 su hc.1 hs
      set s₁ := (routeLifted TD f conj s).selWord readers hreaders (railReset readers (untypeSel readers un hun su))
        ((routeLifted TD f conj s).σ a * l) with hs₁
      have hs' : SelWord.letters s₁ =
          D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l) := by
        rw [hnx, hs₁]
        refine LiftedLetters.letters_selWord _ readers hreaders _ _ ?_
        rw [letters_railReset, letters_untypeSel, hs]
        exact map_un_word _ un hunlo P l
      have t₂ : (TD.datum f conj).topLabel (SymPlGH.Evaluation.Odd.Record.Expr.id
          (S := (TD.datum f conj).signature) [D.tdDual ((routeLifted TD f conj s).lo l a)]) ℓ.2.2.2.2.2.2 = 1 :=
        forced_topLabel (SymPlGH.Evaluation.Odd.Record.Expr.id [D.tdDual ((routeLifted TD f conj s).lo l a)]) trivial _
          hc.2.1.2.1.2.1
      have e₀ : outSel couponOut (gateFold D.tdFar D.tdDual D.tdNext (D.tdGate I)
          ((routeLifted TD f conj s).word (a :: W) l) ((routeLifted TD f conj s).word P l)) ℓ su =
          SelWord.move ((TD.datum f conj).topLabel (SymPlGH.Evaluation.Odd.Record.Expr.tensor
            (gateFold D.tdFar D.tdDual D.tdNext (D.tdGate I) ((routeLifted TD f conj s).word W
              ((routeLifted TD f conj s).σ a * l))
              (D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l)))
            (SymPlGH.Evaluation.Odd.Record.Expr.id (S := (TD.datum f conj).signature)
              [D.tdDual ((routeLifted TD f conj s).lo l a)])) ℓ.2.2.2.2)
            ((outSel couponOut (D.tdGate I ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l))
              ℓ.2.1 su).take 1) ++
            (outSel couponOut (gateFold D.tdFar D.tdDual D.tdNext (D.tdGate I) ((routeLifted TD f conj s).word W
              ((routeLifted TD f conj s).σ a * l))
              (D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l))) ℓ.2.2.2.2.2.1
                (SelWord.move ((TD.datum f conj).topLabel (SymPlGH.Evaluation.Odd.Record.Expr.id
                  (S := (TD.datum f conj).signature) [D.tdDual ((routeLifted TD f conj s).lo l a)]) ℓ.2.2.2.2.2.2)
                  (((outSel couponOut (D.tdGate I ((routeLifted TD f conj s).lo l a)
                    ((routeLifted TD f conj s).word P l)) ℓ.2.1 su).drop 1).take
                    (D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l)).length)) ++
              ((outSel couponOut (D.tdGate I ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l))
                ℓ.2.1 su).drop 1).drop
                (D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l)).length) := rfl
      have hmid : ((outSel couponOut (D.tdGate I ((routeLifted TD f conj s).lo l a)
          ((routeLifted TD f conj s).word P l)) ℓ.2.1 su).drop 1).take
          (D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l)).length = s₁ := by
        rw [hnl]
        exact hg
      have hin := letters_outSel couponLetters (gateFold D.tdFar D.tdDual D.tdNext (D.tdGate I)
        ((routeLifted TD f conj s).word W ((routeLifted TD f conj s).σ a * l))
        (D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l))) ℓ.2.2.2.2.2.1 _ hs'
      have hlin : (outSel couponOut (gateFold D.tdFar D.tdDual D.tdNext (D.tdGate I)
          ((routeLifted TD f conj s).word W ((routeLifted TD f conj s).σ a * l))
          (D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l))) ℓ.2.2.2.2.2.1
          s₁).length = W.length + ((innerPort D.tdNext ((routeLifted TD f conj s).word W
            ((routeLifted TD f conj s).σ a * l))
            (D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l))).length + W.length) := by
        have hwl : ((routeLifted TD f conj s).word W ((routeLifted TD f conj s).σ a * l)).length = W.length :=
          LiftedLetters.length_word _ _ _
        have := congrArg List.length hin
        simp [SelWord.letters, stripOut_eq] at this
        rw [hwl] at this
        exact this
      have hinner : (innerPort D.tdNext ((routeLifted TD f conj s).word W ((routeLifted TD f conj s).σ a * l))
          (D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l))).length = P.length := by
        have h := D.gateLaws.innerPort_typed (ℓ₀T := D.ℓ₀) W hW' P hP ((routeLifted TD f conj s).σ a * l)
        rw [hnx]
        exact (congrArg List.length h).trans (LiftedLetters.length_word _ _ _)
      have ih := mid_tdGateFold hgm couponLetters hunlo W hW' P hP ((routeLifted TD f conj s).σ a * l) _ hnx
        ℓ.2.2.2.2.2.1 s₁ hc.2.1.2.1.1 hs'
      refine (congrArg (fun z => List.take P.length (List.drop (a :: W).length z)) e₀).trans ?_
      dsimp only
      rw [t₂, SelWord.move_one, hmid, List.length_cons,
        mid_of_append _ _ _ _ _ (by rw [length_move_sel, List.length_take, hlx]; simp)
          (by rw [hlin, hinner]; omega), ih, hs₁]
      have hu : untypeSel readers un hun ((routeLifted TD f conj s).selWord readers hreaders
          (railReset readers (untypeSel readers un hun su)) ((routeLifted TD f conj s).σ a * l)) =
          railReset readers (untypeSel readers un hun su) :=
        untypeSel_selWord (routeLifted TD f conj s) readers hreaders un hun hunlo _ _
      rw [hu]
      refine congrArg₂ ((routeLifted TD f conj s).selWord readers hreaders) ?_ (mul_assoc _ _ _).symm
      unfold stripMid
      by_cases hW0 : W.length = 0
      · simp [hW0]
        rfl
      · simp [hW0, railReset_railReset]
        rfl

/-- **The middle of a typed strip at a selected input** (Lemma 14.37 at the lifts): at a strip entry of the
table, the read gate of its strip word `W` at its leg, under the gate law of the strips the typed image at a right lift
`ρ` on a selected word of the typed leg outputs, between the far letters and the dual letters, the typed leg at the
lift after the strip word, its untyped slots changed by `stripMid` of the length of the word, at every consistent
labelling. -/
theorem mid_typedStrip (hgm : D.GateMid I couponOut readers hreaders un hun)
    (couponLetters : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
      (couponOut k g su).letters = (TD.datum f conj).signature.output k)
    (hunlo : ∀ l a, un ((routeLifted TD f conj s).lo l a) = a) {l : ℕ} (hl : D.stripL l = true) {us vs : Word}
    {e₀ : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)} (he₀ : table l us vs = some e₀)
    (hU : Expr.Untwisted (routeLifted TD f conj s).σ e₀) {W : List (Fin (C.datum f conj).letters)}
    (hW : D.stripOf l us vs = some W) (ρ : Equiv.Perm V)
    (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount (LiftedLetters.typedImage I ρ e₀ hU))
    (hc : (TD.datum f conj).ConsistentNode laws (LiftedLetters.typedImage I ρ e₀ hU) ℓ)
    (su : SelWord (TD.datum f conj)) (hsu : su.letters = (routeLifted TD f conj s).word (us.map C.lo) ρ) :
    ((outSel couponOut (LiftedLetters.typedImage I ρ e₀ hU) ℓ su).drop W.length).take (us.map C.lo).length =
      (routeLifted TD f conj s).selWord readers hreaders (stripMid readers W.length (untypeSel readers un hun su))
        (wordPerm (routeLifted TD f conj s).σ W * ρ) := by
  obtain ⟨W₀, hWg, hst, hleg, hv₀, rfl⟩ := D.strip l us vs e₀ hl he₀
  obtain rfl : W = W₀ := (Option.some.inj (hst.symm.trans hW)).symm
  have hσ := (congrArg (fun x => (⟨_, _, x⟩ : Σ a b, OExpr (TD.datum f conj).signature a b))
    (typedImage_castTarget I ρ hv₀ _ hU)).trans ((sigma_castTarget _ _).trans
      (TypedGateLaws.sigma_typedImage_readFold (R₀ := C.datum f conj) (T := routeLifted TD f conj s) (ℓ₀T := D.ℓ₀) I
        D.gateLaws hWg hleg ρ
        ((untwisted_castTarget hv₀ _).mp hU)))
  obtain ⟨ℓ₂, hsel, hc₂⟩ := outSel_of_sigma (laws := laws) couponOut hσ ℓ
  obtain ⟨ℓ', hc', hmid⟩ := mid_readFold_eq (laws := laws) couponOut D.tdFar D.tdDual D.tdNext (D.tdGate I)
    couponLetters ((routeLifted TD f conj s).word W ρ) ((routeLifted TD f conj s).word (us.map C.lo) ρ) ℓ₂ (hc₂ hc)
    su hsu
  have hin : (innerPort D.tdNext ((routeLifted TD f conj s).word W ρ)
      ((routeLifted TD f conj s).word (us.map C.lo) ρ)).length = (us.map C.lo).length := by
    exact (congrArg List.length (D.gateLaws.innerPort_typed W hWg (us.map C.lo) hleg ρ)).trans
      (LiftedLetters.length_word _ _ _)
  have hl₂ : ((routeLifted TD f conj s).word W ρ).length = W.length := LiftedLetters.length_word _ _ _
  rw [hin, hl₂] at hmid
  refine (congrArg (fun z => List.take (us.map C.lo).length (List.drop W.length z)) (hsel su)).trans ?_
  exact hmid.trans (mid_tdGateFold hgm couponLetters hunlo W hWg (us.map C.lo) hleg ρ _ rfl ℓ' su hc' hsu)

end RouteIslandC

end Island

end SymPlGH.Record.Direct
