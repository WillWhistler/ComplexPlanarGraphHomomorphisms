module

public import SymPlGH.Even.Direct.Typed.TypedWordNodes

/-!
# The typed image of a compressed expression at a right lift

Lemma 13.25 (the typed image of an untwisted expression at a right lift);
Lemmas 14.34 and 14.37.

A compressed expression over the untyped datum is read at a right lift `ρ` as a compressed expression over the typed
datum (`typedCExpr`): an occurrence is its typed coupon at the right lift, a reader and a selection read the typed
letters, a table coupon and a word node read the typed ports of their words at the left lifts of the words, a composite
keeps the right lift, and in a tensor product the first arm is read at the right lift `(outP g)⁻¹ ρ` after the output
of the second arm `g`. Over the typed word program and the expansion of the typed datum, when the typed table coupons
are the typed images of the table coupons, the expansion of the typed node of an expression with an untwisted
expansion is the typed image of its expansion, with the same coordinates of the variables
(`expandVars_typedCExpr`), and so over the expansions with unread rail caps of the two datums, for a rail test on the
typed letters that reads the letter of each typed letter (`expandVars_typedCExprAt`; the expansion over the datum is
the one without rail letters, `datumExpansionAt_noRail`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- The coordinates of the reader slots of a word depend only on its length. -/
theorem readsSlots_congr_length {n m : ℕ} : ∀ (w : List (Fin n)) (w' : List (Fin m)), w.length = w'.length →
    readsSlots w = readsSlots w'
  | [], [], _ => rfl
  | _ :: w, _ :: w', h => by
      simp only [readsSlots, readsSlots_congr_length w w' (Nat.succ.inj h)]
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)

section Nodes

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {lo' : Letter → Fin R.letters}
  {tl : Letter → H → Letter}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}

variable (T lo) in
/-- **The typed node of a compressed expression at a right lift** (Lemma 13.25): an occurrence is its typed coupon,
a reader and a selection read the typed letters at the left lift, a table coupon and a word node the typed ports of
their words at the left lifts of the words; a composite keeps the right lift, and in a tensor product the first arm is
read at the right lift after the output of the second arm, `outP` being the permutation of the output word. -/
def typedCExpr (I : T.CouponImage mat) (ws : WordProgram) (outP : CExpr R₀.signature → H) :
    H → CExpr R₀.signature → CExpr R.signature
  | ρ, .occ k => .occ (I.coupon ρ k)
  | ρ, .read a => .read (T.lo (leftLift T.σ [a] ρ) a)
  | ρ, .table l s t => .table l (typedPort T lo ws s (leftLift T.σ ((portWordAt ws s).map lo) ρ))
      (typedPort T lo ws t (leftLift T.σ ((portWordAt ws t).map lo) ρ))
  | ρ, .identity q => typedTurnNode T lo ws ρ (.identity q)
  | ρ, .cup q => typedTurnNode T lo ws ρ (.cup q)
  | ρ, .cap q => typedTurnNode T lo ws ρ (.cap q)
  | ρ, .select ls => .select (T.word ls (leftLift T.σ ls ρ))
  | ρ, .comp f g => .comp (typedCExpr I ws outP ρ f) (typedCExpr I ws outP ρ g)
  | ρ, .tensor f g => .tensor (typedCExpr I ws outP ((outP g)⁻¹ * ρ) f) (typedCExpr I ws outP ρ g)

/-- **The expansion of the typed node is the typed image of the expansion, with unread rail caps**
(Lemmas 13.25, 14.34 and 14.37): over the expansions with unread rail caps of the two datums, for a
rail test on the typed
letters that reads the letter of each typed letter, and over the typed word program, at every right lift, for an
expression with an untwisted expansion, when the typed table coupons are the typed images of the table coupons and
`outP` reads the permutations of the output words; the coordinates of the variables are those of the expression. -/
theorem expandVars_typedCExprAt (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (I : T.CouponImage mat) (hd₀ : ∀ a, lo (dualLetter a) = R₀.dual (lo a))
    (hd : ∀ a, lo' (dualLetter a) = R.dual (lo' a))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup R₀ (lo a)) = datumCup R (lo' (tl a ρ)))
    (hcap : ∀ ρ a, I.coupon ρ (datumCap R₀ (lo a)) = datumCap R (lo' (tl a ((T.σ (lo a))⁻¹ * ρ))))
    {rail rail' : Letter → Bool} (hrail : ∀ x l, rail' (tl x l) = rail x)
    (table : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo) (v.map lo)))
    (table' : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo') (v.map lo'))) (ws : WordProgram)
    (outP : CExpr R₀.signature → H)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo hd₀ rail table) ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htable : ∀ (ρ : H) (l : ℕ) (us vs : Word) (e : OExpr R₀.signature (us.map lo) (vs.map lo)),
      table l us vs = some e → ∀ hU : Expr.Untwisted T.σ e,
        (table' l (typedWordAt T lo tl us (leftLift T.σ (us.map lo) ρ))
            (typedWordAt T lo tl vs (leftLift T.σ (vs.map lo) ρ))).map
          (fun e' => ((⟨_, _, e'⟩ : Σ u v, OExpr R.signature u v), ([] : List ℕ))) =
          some (⟨_, _, LiftedLetters.typedImage I ρ e hU⟩, [])) :
    ∀ (ρ : H) (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo hd₀ rail table) ws c = some (E, ps) → ∀ hU : Expr.Untwisted T.σ E.2.2,
        CExpr.expandVars (datumExpansionAt lo' hd rail' table') (typedProgram T lo tl ws)
          (typedCExpr T lo I ws outP ρ c) =
          some (⟨_, _, LiftedLetters.typedImage I ρ E.2.2 hU⟩, ps)
  | ρ, .occ k, E, ps, hE, hU => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      simp only [typedCExpr, CExpr.expandVars, Option.some.injEq, Prod.mk.injEq, and_true]
      exact (sigma_typedImage_coupon I ρ k hU).symm
  | ρ, .read a, E, ps, hE, hU => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      rfl
  | ρ, .table l s t, E, ps, hE, hU => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, rfl⟩ := hE
      simp only [typedCExpr, CExpr.expandVars]
      rw [portWordAt_typedPort hmate hdual, portWordAt_typedPort hmate hdual]
      exact htable ρ l _ _ e he hU
  | ρ, .identity q, E, ps, hE, hU =>
      expandVars_typedTurnNodeAt hlo hmate hdual I hd₀ hd hcup hcap hrail table table' ws ρ (.identity q) trivial hE hU
  | ρ, .cup q, E, ps, hE, hU =>
      expandVars_typedTurnNodeAt hlo hmate hdual I hd₀ hd hcup hcap hrail table table' ws ρ (.cup q) trivial hE hU
  | ρ, .cap q, E, ps, hE, hU =>
      expandVars_typedTurnNodeAt hlo hmate hdual I hd₀ hd hcup hcap hrail table table' ws ρ (.cap q) trivial hE hU
  | ρ, .select ls, E, ps, hE, hU => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      simp only [typedCExpr, CExpr.expandVars, Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, readsSlots_congr_length _ _ (T.length_word ls _)⟩
      rw [typedImage_readsOn I ρ ls hU]
  | ρ, .comp f g, E, ps, hE, hU => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf v' w e' pg hf hg
        split_ifs at hE with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        subst hv
        have hUe' : Expr.Untwisted T.σ e' := hU.2
        have IHf := expandVars_typedCExprAt hlo hmate hdual I hd₀ hd hcup hcap hrail table table' ws outP
          houtP htable ρ f hf
          hU.1
        have IHg := expandVars_typedCExprAt hlo hmate hdual I hd₀ hd hcup hcap hrail table table' ws outP
          houtP htable ρ g hg
          hUe'
        simp only [typedCExpr, CExpr.expandVars, IHf, IHg, dite_true, arity_typedImage]
        rfl
      · exact absurd hE (by simp)
  | ρ, .tensor f g, E, ps, hE, hU => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have hP : (outP g)⁻¹ * ρ = leftLift T.σ v' ρ := by rw [houtP g hg]; rfl
        have IHf := expandVars_typedCExprAt hlo hmate hdual I hd₀ hd hcup hcap hrail table table' ws outP houtP htable
          (leftLift T.σ v' ρ) f hf hU.1
        have IHg := expandVars_typedCExprAt hlo hmate hdual I hd₀ hd hcup hcap hrail table table' ws outP
          houtP htable ρ g hg
          hU.2
        simp only [typedCExpr, hP, CExpr.expandVars, IHf, IHg, arity_typedImage, Option.some.injEq, Prod.mk.injEq,
          and_true]
        exact (sigma_typedImage_tensor I ρ e e' hU).symm
      · exact absurd hE (by simp)

/-- **The expansion of the typed node is the typed image of the expansion** (Lemmas 13.25 and 14.34): over the
typed word program and the expansion of the typed datum, at every right lift, for an expression with an untwisted
expansion, when the typed table coupons are the typed images of the table coupons and `outP` reads the permutations of
the output words; the coordinates of the variables are those of the expression (`expandVars_typedCExprAt` without rail
letters). -/
theorem expandVars_typedCExpr (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (I : T.CouponImage mat) (hd₀ : ∀ a, lo (dualLetter a) = R₀.dual (lo a))
    (hd : ∀ a, lo' (dualLetter a) = R.dual (lo' a))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup R₀ (lo a)) = datumCup R (lo' (tl a ρ)))
    (hcap : ∀ ρ a, I.coupon ρ (datumCap R₀ (lo a)) = datumCap R (lo' (tl a ((T.σ (lo a))⁻¹ * ρ))))
    (table : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo) (v.map lo)))
    (table' : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo') (v.map lo'))) (ws : WordProgram)
    (outP : CExpr R₀.signature → H)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansion lo hd₀ table) ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htable : ∀ (ρ : H) (l : ℕ) (us vs : Word) (e : OExpr R₀.signature (us.map lo) (vs.map lo)),
      table l us vs = some e → ∀ hU : Expr.Untwisted T.σ e,
        (table' l (typedWordAt T lo tl us (leftLift T.σ (us.map lo) ρ))
            (typedWordAt T lo tl vs (leftLift T.σ (vs.map lo) ρ))).map
          (fun e' => ((⟨_, _, e'⟩ : Σ u v, OExpr R.signature u v), ([] : List ℕ))) =
          some (⟨_, _, LiftedLetters.typedImage I ρ e hU⟩, [])) :
    ∀ (ρ : H) (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansion lo hd₀ table) ws c = some (E, ps) → ∀ hU : Expr.Untwisted T.σ E.2.2,
        CExpr.expandVars (datumExpansion lo' hd table') (typedProgram T lo tl ws) (typedCExpr T lo I ws outP ρ c) =
          some (⟨_, _, LiftedLetters.typedImage I ρ E.2.2 hU⟩, ps) := by
  intro ρ c E ps hE hU
  rw [← datumExpansionAt_noRail lo hd₀ table] at hE
  rw [← datumExpansionAt_noRail lo' hd table']
  exact expandVars_typedCExprAt hlo hmate hdual I hd₀ hd hcup hcap (fun _ _ => rfl) table table' ws outP
    (fun c' E' ps' h' => houtP c' (by rwa [← datumExpansionAt_noRail lo hd₀ table])) htable ρ c hE hU

end Nodes

end SymPlGH.Record.Direct
