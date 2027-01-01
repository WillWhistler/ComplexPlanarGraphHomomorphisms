module

public import SymPlGH.Even.Direct.Route.RouteRetypeRefs

/-!
# Selected words at the lifts as typed terms retyped at every move

Lemma 14.37, at the typed datum, read in the labelled frame of Lemma 14.34
(the re-lift at `a'`; the lifted tensor rule `t_{f₁⊗f₂}(ρ) = t_{f₁}(σ_{V₂}⁻¹ρ) t_{f₂}(ρ)`).

The typed program has a node per lift (`typedAddr i μ`). A term of the walk moved at a lift `l` is retyped from `l`
(`retypeRef`): a reference to the typed copy of a node is replaced by the reference to the copy at the lift of its port
read from `l`, its member moved by the twist between the two copies; an explicit word is typed letter by letter at its
lifts from `l`; the second part of a concatenation is retyped from the lift after the first. The relifting algebra
(`liftSelRelift`) has the terms, the denotation, the explicit words, the cuts and the concatenation of the typed terms
(`liftSelTyped`), and the move `retypeRef l ∘ moveTyped g l`. Where retyping keeps the untyped selected word (`hrtD`)
the moved term denotes the moved untyped selected word, and where retyping types the letters (`hrtL`) the typed letters
of a moved term are the typed word of its untyped letters from the lift of the move (`liftSelRelift_letters_move`), so
the typed letters follow the walk lift. The laws of the moves hold at the level of the untyped selected words
(`liftSelRelift_den_move_one`, `liftSelRelift_den_take_move`, `liftSelRelift_den_drop_move`,
`liftSelRelift_den_move_move`, `liftSelRelift_den_move_lift`); the move by `1` is the retyping
(`liftSelRelift_move_one_val`), the identity on a term without stale tokens (`liftSelRelift_move_one_of_not_stale`).
At the typed decorated program the premises `hrtD` and `hrtL` are `untypeSel_den_retypeRef` and
`letters_den_retypeRef` (`liftSelReliftTD`, `liftSelReliftTD_letters_move`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)

section MoveLift

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  {act : H → RT.Perms → RT.Perms}

end MoveLift

section Alg

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  (lo : Letter → Fin R₀.letters) (P : DecoProgram)
  (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), NoDupRef σ →
    untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
      untypeSel readers un hun (DecoSel.den PT DT σ))

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

/-- **The selected words at the lifts as typed terms retyped at every move** (Lemma 14.37 at the typed datum;
Lemma 14.34): the terms, the denotation, the explicit words, the cuts and the concatenation of `liftSelTyped`; a move by
`g` at the lift `l` carries the label to the start lift of every reference (`moveTyped`) and retypes the term from `l`
(`retypeRef`), so that the typed letters follow the lift of the move. -/
def liftSelRelift : LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders) where
  Sel := (AL).Sel
  den := (AL).den
  lit := (AL).lit
  den_lit := (AL).den_lit
  take := (AL).take
  den_take := (AL).den_take
  drop := (AL).drop
  den_drop := (AL).den_drop
  cat := (AL).cat
  den_cat := (AL).den_cat
  move g l τ := ⟨retypeRef T readers hreaders un hun act PT DT lo P l
      (moveTyped T readers hreaders un hun act PT DT g l τ.1),
    noDupRef_retypeRef T readers hreaders un hun act PT DT lo P l _
      (noDupRef_moveTyped T readers hreaders un hun act PT DT g l τ.1 τ.2)⟩
  den_move g l τ := (hrtD l _ (noDupRef_moveTyped T readers hreaders un hun act PT DT g l τ.1 τ.2)).trans
    ((AL).den_move g l τ)

local notation "AR" => liftSelRelift T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD

/-- The term of a move is the retyped moved term. -/
theorem liftSelRelift_move_val (g : RT.Perms) (l : H) (σ : (AR).Sel) :
    ((AR).move g l σ).1 =
      retypeRef T readers hreaders un hun act PT DT lo P l (moveTyped T readers hreaders un hun act PT DT g l σ.1) :=
  rfl

/-- **The typed letters of a moved term are the typed word of its untyped letters from the lift of the move**
(Lemma 14.34), where retyping types the letters (`hrtL`). -/
theorem liftSelRelift_letters_move
    (hrtL : ∀ (l : H) (σ : DecoSel RT RT.Perms), NoDupRef σ →
      SelWord.letters (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
        T.word ((untypeSel readers un hun (DecoSel.den PT DT σ)).map Sigma.fst) l)
    (g : RT.Perms) (l : H) (σ : (AR).Sel) :
    SelWord.letters (DecoSel.den PT DT ((AR).move g l σ).1) = T.word (TSel.letters ((AR).den σ)) l := by
  rw [liftSelRelift_move_val, hrtL l _ (noDupRef_moveTyped T readers hreaders un hun act PT DT g l σ.1 σ.2)]
  exact congrArg (fun u => T.word u l)
    ((congrArg TSel.letters ((AL).den_move g l σ)).trans (T.letters_moveSel readers hreaders g l _))

/-- **The move by `1` is the retyping** from the lift of the move, when the action is by group morphisms. -/
theorem liftSelRelift_move_one_val (hmul : ∀ t a b, act t (a * b) = act t a * act t b) (l : H) (σ : (AR).Sel) :
    ((AR).move 1 l σ).1 = retypeRef T readers hreaders un hun act PT DT lo P l σ.1 := by
  rw [liftSelRelift_move_val, moveTyped_one T readers hreaders un hun act PT DT hmul]

/-- **The move by `1` keeps a term without stale tokens** at the lift of the move. -/
theorem liftSelRelift_move_one_of_not_stale (hmul : ∀ t a b, act t (a * b) = act t a * act t b)
    (hact1 : ∀ g, act 1 g = g) (l : H) (σ : (AR).Sel)
    (h : staleRef T readers hreaders un hun PT DT lo P l σ.1 = false) : (AR).move 1 l σ = σ :=
  Subtype.ext ((liftSelRelift_move_one_val T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD hmul l σ).trans
    (retypeRef_of_not_stale T readers hreaders un hun act PT DT lo P hact1 l σ.1 h))

end Alg

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (P : DecoProgram) (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms) (κ : ℕ → H)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT untyped hcount vals P act κ

/-- **The relifting algebra at the typed decorated program** (for Lemma 12.4), with the reading at the typed datum:
every reference has the typed word of its untyped word from its start lift (`refCons_typed`) and retyping keeps the
untyped selected words (`untypeSel_den_retypeRef`). -/
abbrev liftSelReliftTD [RT.PrincipalReaders] : LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders) :=
  liftSelRelift T readers hreaders untyped hun act PT DT hunlo hS
    (refCons_typed T untyped lo tl P DT hmate hdual hlo hunlo) lo P
    (untypeSel_den_retypeRef lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual)

include hτ hunlo hlo hdual in
/-- A retyped term has the permutation of the untyped letters of the term. -/
theorem selPerm_den_retypeRef [RT.PrincipalReaders] (l : H) (σ : DecoSel RT RT.Perms) (h : NoDupRef σ) :
    selPerm T untyped (DecoSel.den PT DT (retypeRef T readers hreaders untyped hun act PT DT lo P l σ)) =
      selPerm T untyped (DecoSel.den PT DT σ) := by
  rw [selPerm_eq_map T readers untyped hun, selPerm_eq_map T readers untyped hun,
    untypeSel_den_retypeRef lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual l σ h]

include hτ hunlo hlo hdual hmate in
/-- **Retyping from a lift after a move there forgets an earlier retyping** (Lemma 14.34): the copy of a node
at the lift of its port read from the last lift does not depend on the copy it came from, and the twists between the
copies compose. -/
theorem retypeRef_moveTyped_retypeRef [RT.PrincipalReaders]
    (g : RT.Perms) : ∀ (l l' : H) (σ : DecoSel RT RT.Perms), NoDupRef σ →
    retypeRef T readers hreaders untyped hun act PT DT lo P l'
        (moveTyped T readers hreaders untyped hun act PT DT g l'
          (retypeRef T readers hreaders untyped hun act PT DT lo P l σ)) =
      retypeRef T readers hreaders untyped hun act PT DT lo P l'
        (moveTyped T readers hreaders untyped hun act PT DT g l' σ)
  | l, l', .lit s, _ => by
      simp only [retypeRef, moveTyped, untypeSel_moveLit, untypeSel_selWord T readers hreaders untyped hun hunlo]
  | l, l', .ref a k b, _ => by
      by_cases ha' : a = 0 ∨ (PT).len a = 0
      · have e : retypeRef T readers hreaders untyped hun act PT DT lo P l (.ref a k b) = .ref a k b :=
          by unfold retypeRef; simp only [ha', ↓reduceIte]
        rw [e]
      · have ha : a ≠ 0 := fun h' => ha' (Or.inl h')
        have hlen : (PT).len a ≠ 0 := fun h' => ha' (Or.inr h')
        have hmul : ∀ t a b, act t (a * b) = act t a * act t b := act_mul_of hτ.act
        have hcomp : ∀ s t g, act (s * t) g = act s (act t g) := fun s t g => (act_act_of hτ.act hτ.mul s t g).symm
        have ea : typedAddr ((a - 1) / Fintype.card H) (addrLift H a) = a :=
          typedAddr_addrLift (H := H) (Nat.one_le_iff_ne_zero.mpr ha)
        have hA0 : typedAddr ((a - 1) / Fintype.card H) (portLiftAt T lo P ((a - 1) / Fintype.card H) b l) ≠ 0 := by
          unfold typedAddr
          omega
        have hL0 : (PT).len (typedAddr ((a - 1) / Fintype.card H) (portLiftAt T lo P ((a - 1) / Fintype.card H) b l)) ≠
            0 := by
          rw [len_typedAddr_deco (hmate := hmate) (hdual := hdual)]
          rwa [← ea, len_typedAddr_deco (hmate := hmate) (hdual := hdual)] at hlen
        have hra : refLift T untyped PT DT a b = if b then addrLift H a else
            decoNodePerm T lo P ((a - 1) / Fintype.card H) * addrLift H a := by
          conv_lhs => rw [← ea]
          exact refLift_typedAddr T untyped lo tl P DT hmate hdual hlo hunlo _ _ b
        simp only [retypeRef, moveTyped, ha, hlen, hA0, hL0, or_self, ↓reduceIte, typedAddr_div,
          addrLift_typedAddr, refLift_typedAddr T untyped lo tl P DT hmate hdual hlo hunlo, hra]
        congr 1
        rw [hmul, hmul, ← hcomp, ← hcomp, ← hcomp]
        congr 2
        · cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, portLiftAt, decoNodePerm, portLetters, decoWordAt]
            group
          · simp only [↓reduceIte, portLiftAt]
            group
        · group
  | l, l', .cat x y, h => by
      simp only [retypeRef, moveTyped, selPerm_den_moveTyped]
      rw [selPerm_den_retypeRef lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual l x h.1,
        retypeRef_moveTyped_retypeRef g l l' x h.1, retypeRef_moveTyped_retypeRef g _ _ y h.2]
  | _, _, .dupRef _ _ _ _, h => h.elim

include hτ hunlo hlo hdual hmate in
/-- **Retyping twice is retyping from the last lift.** -/
theorem retypeRef_retypeRef [RT.PrincipalReaders] (l l' : H) (σ : DecoSel RT RT.Perms) (h : NoDupRef σ) :
    retypeRef T readers hreaders untyped hun act PT DT lo P l'
        (retypeRef T readers hreaders untyped hun act PT DT lo P l σ) =
      retypeRef T readers hreaders untyped hun act PT DT lo P l' σ := by
  have e := retypeRef_moveTyped_retypeRef lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate 1 l l' σ h
  rwa [moveTyped_one T readers hreaders untyped hun act PT DT (act_mul_of hτ.act),
    moveTyped_one T readers hreaders untyped hun act PT DT (act_mul_of hτ.act)] at e

include hτ hunlo hlo hdual hmate in
/-- **A move after a move at another lift is one move at the second lift** in the relifting algebra (the law
`move_move_lift` of the walk): the label of the first move carried by the action of the lift between them. -/
theorem liftSelReliftTD_move_move_lift [RT.PrincipalReaders] (a b : RT.Perms) (l l' : H)
    (σ : (liftSelReliftTD lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS).Sel) :
    (liftSelReliftTD lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS).move a l'
        ((liftSelReliftTD lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS).move b l σ) =
      (liftSelReliftTD lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS).move
        (a * act (l'⁻¹ * l) b) l' σ := by
  apply Subtype.ext
  change retypeRef T readers hreaders untyped hun act PT DT lo P l'
      (moveTyped T readers hreaders untyped hun act PT DT a l'
        (retypeRef T readers hreaders untyped hun act PT DT lo P l
          (moveTyped T readers hreaders untyped hun act PT DT b l σ.1))) =
    retypeRef T readers hreaders untyped hun act PT DT lo P l'
      (moveTyped T readers hreaders untyped hun act PT DT (a * act (l'⁻¹ * l) b) l' σ.1)
  rw [retypeRef_moveTyped_retypeRef lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate a l l'
      _ (noDupRef_moveTyped T readers hreaders untyped hun act PT DT b l σ.1 σ.2),
    moveTyped_lift T readers hreaders untyped hun act PT DT hS (fun s t g => (act_act_of hτ.act hτ.mul s t g).symm) b
      σ.1 l' l,
    moveTyped_moveTyped T readers hreaders untyped hun act PT DT (act_mul_of hτ.act)]

end Typed

end SymPlGH.Record.Direct
