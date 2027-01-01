module

public import SymPlGH.Evaluation.Odd.Record.VisibleReach

/-!
# The word classes of the reached pairs

Lemmas 12.4 and 12.9 (the word tables run over every block with its pair in `C_0`, and the concatenation step
takes the union over the classes `H'` with the representative `b_{H'}`): words
of line letters carry reached pairs to reached pairs, so only the classes of reached pairs enter.

* `WordClasses.restrict`: **the word classes of the pairs satisfying a predicate**, constant on the classes and closed
  under the steps of the line letters: the classes whose representative satisfies it, re-numbered;
  `WordClasses.restrict_rep` (every representative satisfies the predicate), `WordClasses.restrict_classOf_isSome`,
  `WordClasses.restrict_classOf` (at a pair satisfying it, the class re-numbered);
* `LoopCaps.visibleReached`: **the visible classes of the reached pairs**, with `visibleReached_rep_reached` (every
  representative is reached) and `visibleReached_classOf_isSome` (every reached pair has a class).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]

namespace WordClasses

attribute [local instance] Classical.propDecidable

variable {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) (p : H → Fin M.blocks → Prop)

/-- The classes whose representative satisfies the predicate. -/
abbrev RestrictClass : Type := {K : Fin VC.classes // p (VC.rep K).1 (VC.rep K).2}

/-- The classes whose representative satisfies the predicate, numbered. -/
def restrictIdx : RestrictClass VC p ≃ Fin (Fintype.card (RestrictClass VC p)) := Fintype.equivFin _

/-- The number of a class among the classes whose representative satisfies the predicate. -/
def restrictCode (K : Fin VC.classes) : Option (Fin (Fintype.card (RestrictClass VC p))) :=
  if hK : p (VC.rep K).1 (VC.rep K).2 then some (restrictIdx VC p ⟨K, hK⟩) else none

/-- The restricted code of a class satisfying `p` is its restricted index. -/
theorem restrictCode_of {K : Fin VC.classes} (hK : p (VC.rep K).1 (VC.rep K).2) :
    restrictCode VC p K = some (restrictIdx VC p ⟨K, hK⟩) := by
  unfold restrictCode
  rw [dite_eq_left hK]

/-- Restricted codes are injective. -/
theorem restrictCode_inj {K K' : Fin VC.classes} {x : Fin (Fintype.card (RestrictClass VC p))}
    (h : restrictCode VC p K = some x) (h' : restrictCode VC p K' = some x) : K = K' := by
  unfold restrictCode at h h'
  split_ifs at h h' with hK hK'
  have e := (restrictIdx VC p).injective ((Option.some.inj h).trans (Option.some.inj h').symm)
  exact congrArg Subtype.val e

variable {VC p}

/-- **The word classes of the pairs satisfying a predicate** (Lemma 14.36): when the predicate is
constant on the classes
and closed under the steps of the line letters, the classes whose representative satisfies it, re-numbered, and no
class at the other pairs. -/
def restrict (hconst : ∀ l c l' c', VC.classOf l c = VC.classOf l' c' → (VC.classOf l c).isSome → p l c → p l' c')
    (hclosed : ∀ (a : Fin n) (l : H) (i : Fin (R.readerCount (T.lo l a))), M.isLine (T.lo l a) →
      ∀ c d : Fin M.blocks, p (T.σ a * l) c → M.leftOf [⟨T.lo l a, i⟩] c = some d → p l d) :
    WordClasses T M := by
  classical
  exact {
    classes := Fintype.card (RestrictClass VC p)
    classOf := fun l c => if p l c then (VC.classOf l c).bind (restrictCode VC p) else none
    rep := fun K' => VC.rep ((restrictIdx VC p).symm K').1
    classOf_rep := fun K' => by
      have hk := ((restrictIdx VC p).symm K').2
      simp only [hk, ↓reduceIte, VC.classOf_rep, Option.bind_some]
      rw [restrictCode_of VC p hk, Subtype.coe_eta, Equiv.apply_symm_apply]
    lift_eq := fun l c K' h => by
      split_ifs at h with hp
      obtain ⟨K, hK, hc⟩ := Option.bind_eq_some_iff.mp h
      have hrep : (VC.rep K).1 = l := VC.lift_eq l c K hK
      have hpK : p (VC.rep K).1 (VC.rep K).2 := hconst l c _ _ (by rw [hK, VC.classOf_rep]) (by rw [hK]; rfl) hp
      rw [restrictCode_of VC p hpK] at hc
      have e : (restrictIdx VC p).symm K' = ⟨K, hpK⟩ := by
        rw [← Option.some.inj hc, Equiv.symm_apply_apply]
      show (VC.rep ((restrictIdx VC p).symm K').1).1 = l
      rw [e]
      exact hrep
    closed := fun a l i hx c d hc hcd => by
      by_cases hp : p (T.σ a * l) c
      · simp only [hp, ↓reduceIte] at hc
        have hc' : (VC.classOf (T.σ a * l) c).isSome := by
          cases h : VC.classOf (T.σ a * l) c with
          | none => rw [h] at hc; simp at hc
          | some K => rfl
        have hpd := hclosed a l i hx c d hp hcd
        have hd := VC.closed a l i hx c d hc' hcd
        obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp hd
        have hpK : p (VC.rep K).1 (VC.rep K).2 := hconst l d _ _ (by rw [hK, VC.classOf_rep]) hd hpd
        simp only [hpd, ↓reduceIte, hK, Option.bind_some, restrictCode_of VC p hpK, Option.isSome_some]
      · simp only [hp, ↓reduceIte] at hc
        simp at hc
    letter := fun a l i hx c c' heq hsome => by
      by_cases hp : p (T.σ a * l) c
      swap
      · simp only [hp, ↓reduceIte] at hsome
        simp at hsome
      simp only [hp, ↓reduceIte] at hsome
      have hc : (VC.classOf (T.σ a * l) c).isSome := by
        cases h : VC.classOf (T.σ a * l) c with
        | none => rw [h] at hsome; simp at hsome
        | some K => rfl
      obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp hc
      have hpK : p (VC.rep K).1 (VC.rep K).2 := hconst _ _ _ _ (by rw [hK, VC.classOf_rep]) hc hp
      have hp' : p (T.σ a * l) c' := by
        by_contra hn
        simp only [hp, hn, ↓reduceIte, hK, Option.bind_some, restrictCode_of VC p hpK] at heq
        exact absurd heq (by simp)
      simp only [hp, hp', ↓reduceIte, hK, Option.bind_some, restrictCode_of VC p hpK] at heq
      obtain ⟨K₁, hK₁, hc₁⟩ := Option.bind_eq_some_iff.mp heq.symm
      have e : K₁ = K := restrictCode_inj VC p hc₁ (restrictCode_of VC p hpK)
      subst e
      have hK' : VC.classOf (T.σ a * l) c' = some K₁ := hK₁
      have hVC := VC.letter a l i hx c c' (hK.trans hK'.symm) (by rw [hK]; rfl)
      cases hd : M.leftOf [⟨T.lo l a, i⟩] c with
      | none =>
          cases hd' : M.leftOf [⟨T.lo l a, i⟩] c' with
          | none => rfl
          | some d' =>
              rw [hd, hd'] at hVC
              have := VC.closed a l i hx c' d' (by rw [hK']; rfl) hd'
              simp only [Option.bind_some] at hVC
              rw [← hVC] at this
              simp at this
      | some d =>
          cases hd' : M.leftOf [⟨T.lo l a, i⟩] c' with
          | none =>
              rw [hd, hd'] at hVC
              have := VC.closed a l i hx c d (by rw [hK]; rfl) hd
              simp only [Option.bind_some] at hVC
              rw [hVC] at this
              simp at this
          | some d' =>
              rw [hd, hd'] at hVC
              simp only [Option.bind_some] at hVC ⊢
              have hpd := hclosed a l i hx c d hp hd
              have hpd' := hclosed a l i hx c' d' hp' hd'
              simp only [hpd, hpd', ↓reduceIte, hVC] }

variable (hconst : ∀ l c l' c', VC.classOf l c = VC.classOf l' c' → (VC.classOf l c).isSome → p l c → p l' c')
  (hclosed : ∀ (a : Fin n) (l : H) (i : Fin (R.readerCount (T.lo l a))), M.isLine (T.lo l a) →
    ∀ c d : Fin M.blocks, p (T.σ a * l) c → M.leftOf [⟨T.lo l a, i⟩] c = some d → p l d)

/-- **Every representative of the restricted classes satisfies the predicate.** -/
theorem restrict_rep (K : Fin (VC.restrict hconst hclosed).classes) :
    p ((VC.restrict hconst hclosed).rep K).1 ((VC.restrict hconst hclosed).rep K).2 :=
  ((restrictIdx VC p).symm K).2

/-- **The restricted class of a pair satisfying the predicate** is its class re-numbered. -/
theorem restrict_classOf {l : H} {c : Fin M.blocks} (hp : p l c) :
    (VC.restrict hconst hclosed).classOf l c = (VC.classOf l c).bind (restrictCode VC p) := by
  show (if p l c then (VC.classOf l c).bind (restrictCode VC p) else none) = _
  rw [ite_eq_left hp]

/-- **A pair not satisfying the predicate has no restricted class.** -/
theorem restrict_classOf_of_not {l : H} {c : Fin M.blocks} (hp : ¬ p l c) :
    (VC.restrict hconst hclosed).classOf l c = none := by
  show (if p l c then (VC.classOf l c).bind (restrictCode VC p) else none) = _
  rw [ite_eq_right hp]
  rfl

/-- **A pair satisfying the predicate with a class has a restricted class.** -/
theorem restrict_classOf_isSome {l : H} {c : Fin M.blocks} (hp : p l c) (hc : (VC.classOf l c).isSome) :
    ((VC.restrict hconst hclosed).classOf l c).isSome := by
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp hc
  have hpK : p (VC.rep K).1 (VC.rep K).2 := hconst l c _ _ (by rw [hK, VC.classOf_rep]) hc hp
  show (if p l c then (VC.classOf l c).bind (restrictCode VC p) else none).isSome
  simp only [hp, ↓reduceIte, hK, Option.bind_some, restrictCode_of VC p hpK, Option.isSome_some]

end WordClasses

/-! ## The visible classes of the reached pairs -/

namespace LoopCaps

variable {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {act : H → R.Perms → R.Perms}
  (M : MoritaLines R laws) [Finite H] (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {dual : Fin n → Fin n}
  (hL : T.TotalLines M dual)

/-- **Reached is constant on the visible classes** (Lemma 14.36): pairs of one class are line-connected. -/
theorem visibleClasses_reached_const : ∀ l c l' c',
    (K.visibleClasses readers hreaders M hA hT hL).classOf l c =
      (K.visibleClasses readers hreaders M hA hT hL).classOf l' c' →
    ((K.visibleClasses readers hreaders M hA hT hL).classOf l c).isSome → T.Reached M l c → T.Reached M l' c' :=
  fun ρ c ρ' c' h _ hc =>
    LiftedLetters.Reached.of_reflTransGen (p := (ρ, c)) (q := (ρ', c'))
      (hL.reach_of_eqvGen ((K.visibleClasses_classOf_eq_iff M hA hT hL ρ ρ' c c').mp h).1) hc

/-- **The visible classes of the reached pairs** (Lemma 12.9). -/
def visibleReached : WordClasses T M :=
  (K.visibleClasses readers hreaders M hA hT hL).restrict (K.visibleClasses_reached_const readers hreaders M hA hT hL)
    (fun a _ i hx _ _ hc hcd => LiftedLetters.Reached.step a i hx hc hcd)

/-- **Every representative of the visible classes of the reached pairs is reached.** -/
theorem visibleReached_rep_reached (Kc : Fin (K.visibleReached readers hreaders M hA hT hL).classes) :
    T.Reached M ((K.visibleReached readers hreaders M hA hT hL).rep Kc).1
      ((K.visibleReached readers hreaders M hA hT hL).rep Kc).2 :=
  WordClasses.restrict_rep _ _ Kc

/-- **Every reached pair has a visible class of the reached pairs.** -/
theorem visibleReached_classOf_isSome {l : H} {c : Fin M.blocks} (hc : T.Reached M l c) :
    ((K.visibleReached readers hreaders M hA hT hL).classOf l c).isSome :=
  WordClasses.restrict_classOf_isSome _ _ hc (K.visibleClasses_classOf_isSome M hA hT hL l c)

end LoopCaps

end SymPlGH.Evaluation.Odd.Record
