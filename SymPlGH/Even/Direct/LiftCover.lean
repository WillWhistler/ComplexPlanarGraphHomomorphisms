module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftForced
public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLive
public import SymPlGH.Evaluation.Odd.Record.CompileGood
public import SymPlGH.Even.Direct.RouteCore.RouteCoreStripsLift
public import SymPlGH.Even.Direct.Route.RouteTextKinds

/-!
# Every coordinate of an expansion is a variable of the text, a turn slot, or fixed by consistency

Lemma 14.34: every occurrence of a completed local map of kind F
carries a variable `g_f`, while gates, host passages, transports and identity grouping junctions carry the list `1`;
every strand of the expansion (Lemma 14.23) has a chosen start with a variable `x_τ`; a natural coupon carries only
the identity list, read in the labelled frame, where cabling the code equations proves naturality for the frame at
each of these
maps. Such a map needs no nontrivial list, and Lemma 14.34 gives the lists of a split, a passage and a reader.

The labels of the expansion of a compressed expression (`CExpr.expandVars`) at a lift are of three kinds: the
variables of the text (the label of an occurrence, the slot of a reader, the slots of a selected reader layer), the
turn slots of its word nodes (`turnCoords`: the reader slots of the expansions of its table coupons, of its read cups
after their genuine cups, and of its caps), and the coordinates fixed by consistency at the lift
(`LiftedLetters.FreeCoord`: the labels of composites, tensor products, identities and reads, and those of coupons
natural at their lifts). This holds as soon as every coupon of the expansions of the word nodes is natural at every
lift, since every reader of an expansion has its slot among its reader slots (`readSlots`).

* `couponsIn_of_forcedBy`, `couponsIn_of_isReadLayer`, `couponsIn_of_forcedRBy`: an expression forced by a law (up
  to its read layers) has every coupon satisfying the law; `forcedBy_wordCup_of`, `forcedBy_wordCap_of`,
  `couponsIn_wordCapAt_of`: the genuine cups and caps of words and the caps of the expansion, from forced cups and
  caps of the letters.
* `LiftedLetters.cover_forcedBy`, `LiftedLetters.cover_readSlots`: **every coordinate of an expression forced by a law
  of coupons natural at every lift is fixed by consistency; every coordinate of an expression whose coupons are
  natural at every lift is a reader slot or fixed by consistency**, at every lift.
* `LiftedLetters.cover_expandVars`: **every coordinate of the expansion of a compressed expression is a variable of
  the text, a turn slot or fixed by consistency** at every lift, when the cups of the expansion are the read cups of
  letter cups forced by a law of natural coupons, and the coupons of its table entries and of its caps satisfy the
  law.
* `LiftedLetters.cover_closedOf`: the same at the closed expansion, with the variables of the text
  (`CExpr.textVars`); `LiftedLetters.cover_not_freeCoord`: the form with the coordinates not fixed by consistency.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The coupons of the forced expressions -/

section Coupons

variable {n : ℕ} {S : CouponSignature n} {good : Fin S.coupons → Prop}

/-- **An expression forced by a law has every coupon satisfying it.** -/
theorem couponsIn_of_forcedBy : ∀ {u v : List (Fin n)} (e : OExpr S u v), ForcedBy good e → Bend.CouponsIn good e
  | _, _, .coupon _, h => h
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .comp f g, h => ⟨couponsIn_of_forcedBy f h.1, couponsIn_of_forcedBy g h.2⟩
  | _, _, .tensor f g, h => ⟨couponsIn_of_forcedBy f h.1, couponsIn_of_forcedBy g h.2⟩

/-- **A read layer has no coupon.** -/
theorem couponsIn_of_isReadLayer : ∀ {u v : List (Fin n)} (e : OExpr S u v), Expr.IsReadLayer e →
    Bend.CouponsIn good e
  | _, _, .coupon _, h => h.elim
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .comp _ _, h => h.elim
  | _, _, .tensor f g, h => ⟨couponsIn_of_isReadLayer f h.1, couponsIn_of_isReadLayer g h.2⟩

/-- **An expression forced by a law up to its read layers has every coupon satisfying it.** -/
theorem couponsIn_of_forcedRBy : ∀ {u v : List (Fin n)} (e : OExpr S u v), ForcedRBy good e →
    Bend.CouponsIn good e
  | _, _, .coupon _, h => h
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .comp f g, h => by
      rcases h with ⟨hf, hg⟩ | ⟨hf, hg⟩ | ⟨hf, hg⟩
      · exact ⟨couponsIn_of_forcedRBy f hf, couponsIn_of_forcedRBy g hg⟩
      · exact ⟨couponsIn_of_forcedBy f hf, couponsIn_of_isReadLayer g hg⟩
      · exact ⟨couponsIn_of_isReadLayer f hf, couponsIn_of_forcedBy g hg⟩
  | _, _, .tensor f g, h => ⟨couponsIn_of_forcedRBy f h.1, couponsIn_of_forcedRBy g h.2⟩

variable {lo : Letter → Fin n}

/-- **The genuine cup of a word is forced by a law that forces the cups of its letters.** -/
theorem forcedBy_wordCup_of {letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)]}
    (h : ∀ a, ForcedBy good (letterCup a)) : ∀ w : Word, ForcedBy good (wordCup lo letterCup w)
  | [] => trivial
  | a :: w => (forcedBy_castTarget _ _).mpr ⟨h a, ⟨trivial, forcedBy_wordCup_of h w⟩, trivial⟩

/-- **The genuine cap of a word is forced by a law that forces the caps of its letters.** -/
theorem forcedBy_wordCap_of {letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] []}
    (h : ∀ a, ForcedBy good (letterCap a)) : ∀ w : Word, ForcedBy good (wordCap lo letterCap w)
  | [] => trivial
  | a :: w => (forcedBy_castSource _ _).mpr
      ⟨⟨⟨trivial, h a⟩, trivial⟩, (forcedBy_castSource _ _).mpr (forcedBy_wordCap_of h w)⟩

/-- **The coupons of the cap of a word in the expansion satisfy a law that forces the caps of the letters**: the
genuine cap at a rail word, the read cap elsewhere. -/
theorem couponsIn_wordCapAt_of {letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] []}
    (h : ∀ a, ForcedBy good (letterCap a)) (rail : Letter → Bool) (w : Word) :
    Bend.CouponsIn good (wordCapAt lo letterCap rail w) := by
  unfold wordCapAt
  split_ifs
  · exact couponsIn_of_forcedBy _ (forcedBy_wordCap_of h w)
  · exact ⟨couponsIn_of_isReadLayer _ (isReadLayer_readsOn _), couponsIn_of_forcedBy _ (forcedBy_wordCap_of h w)⟩

end Coupons

end SymPlGH.Record.Direct

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram Letter Word dualLetter castSource
  castTarget readsOn readsSlots readCup wordCup portWordAt ForcedBy ForcedRBy closedOf couponsIn_of_isReadLayer
  forcedBy_wordCup_of)

namespace LiftedLetters

/-! ## The coordinates of an expression with natural coupons -/

section Read

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K}

/-- Casting the source does not change the free coordinates. -/
theorem freeCoord_castSource {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) (ρ : H) (j : ℕ) :
    T.FreeCoord laws mat A ρ (castSource h e) j ↔ T.FreeCoord laws mat A ρ e j := by
  subst h
  rfl

/-- **Every coordinate of an expression forced by a law of coupons natural at every lift is fixed by consistency**,
at every lift (Lemma 14.34): it has no reader, its coupons are natural at their lifts, and the
labels of its composites, tensor products and identities are fixed. -/
theorem cover_forcedBy {good : Fin S.coupons → Prop}
    (hgood : ∀ k, good k → ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), ForcedBy good e → ∀ (ρ : H) (j : ℕ), j < Expr.arity e →
      T.FreeCoord laws mat A ρ e j
  | _, _, .coupon k, hc, ρ, j, hj => by
      change j < 1 at hj
      exact ⟨by omega, hgood k hc ρ⟩
  | _, _, .id _, _, _, j, hj => by
      change j < 1 at hj
      show j = 0
      omega
  | _, _, .read _, h, _, _, _ => h.elim
  | _, _, .comp f g, h, ρ, j, hj => by
      change j < 1 + Expr.arity f + Expr.arity g at hj
      by_cases h0 : j = 0
      · exact Or.inl h0
      by_cases hlt : j < 1 + Expr.arity f
      · exact Or.inr (Or.inl ⟨by omega, hlt, cover_forcedBy hgood f h.1 ρ (j - 1) (by omega)⟩)
      · exact Or.inr (Or.inr ⟨by omega, cover_forcedBy hgood g h.2 ρ (j - 1 - Expr.arity f) (by omega)⟩)
  | _, _, .tensor (v' := v') f g, h, ρ, j, hj => by
      change j < 1 + Expr.arity f + Expr.arity g at hj
      by_cases h0 : j = 0
      · exact Or.inl h0
      by_cases hlt : j < 1 + Expr.arity f
      · exact Or.inr (Or.inl ⟨by omega, hlt, cover_forcedBy hgood f h.1 (leftLift T.σ v' ρ) (j - 1) (by omega)⟩)
      · exact Or.inr (Or.inr ⟨by omega, cover_forcedBy hgood g h.2 ρ (j - 1 - Expr.arity f) (by omega)⟩)

/-- **Every coordinate of an expression whose coupons are natural at every lift is a reader slot or fixed by
consistency**, at every lift (Lemma 14.34): the labels of composites, tensor products,
identities and reads, and those of coupons natural at their lifts, are fixed; the slot of every reader is a reader
slot. -/
theorem cover_readSlots {good : Fin S.coupons → Prop}
    (hgood : ∀ k, good k → ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Bend.CouponsIn good e → ∀ (ρ : H) (j : ℕ), j < Expr.arity e →
      j ∈ readSlots e ∨ T.FreeCoord laws mat A ρ e j
  | _, _, .coupon k, hc, ρ, j, hj => by
      change j < 1 at hj
      exact Or.inr ⟨by omega, hgood k hc ρ⟩
  | _, _, .id _, _, _, j, hj => by
      change j < 1 at hj
      exact Or.inr (show j = 0 by omega)
  | _, _, .read _, _, _, j, hj => by
      change j < 2 at hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (List.mem_singleton.mpr rfl)
  | _, _, .comp f g, hc, ρ, j, hj => by
      change j < 1 + Expr.arity f + Expr.arity g at hj
      by_cases h0 : j = 0
      · exact Or.inr (Or.inl h0)
      by_cases hlt : j < 1 + Expr.arity f
      · rcases cover_readSlots hgood f hc.1 ρ (j - 1) (by omega) with hm | hfr
        · refine Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j - 1, hm, ?_⟩)))
          show j - 1 + 1 = j
          omega
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, hlt, hfr⟩))
      · rcases cover_readSlots hgood g hc.2 ρ (j - 1 - Expr.arity f) (by omega) with hm | hfr
        · refine Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j - 1 - Expr.arity f, hm, ?_⟩)))
          show j - 1 - Expr.arity f + (1 + Expr.arity f) = j
          omega
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, hfr⟩))
  | _, _, .tensor (v' := v') f g, hc, ρ, j, hj => by
      change j < 1 + Expr.arity f + Expr.arity g at hj
      by_cases h0 : j = 0
      · exact Or.inr (Or.inl h0)
      by_cases hlt : j < 1 + Expr.arity f
      · rcases cover_readSlots hgood f hc.1 (leftLift T.σ v' ρ) (j - 1) (by omega) with hm | hfr
        · refine Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j - 1, hm, ?_⟩)))
          show j - 1 + 1 = j
          omega
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, hlt, hfr⟩))
      · rcases cover_readSlots hgood g hc.2 ρ (j - 1 - Expr.arity f) (by omega) with hm | hfr
        · refine Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j - 1 - Expr.arity f, hm, ?_⟩)))
          show j - 1 - Expr.arity f + (1 + Expr.arity f) = j
          omega
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, hfr⟩))

end Read

/-! ## Every coordinate of an expansion is a variable of the text, a turn slot or fixed -/

section Expansion

variable {L : ExactFieldPresentation} {R R₀ : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R R₀.letters H) {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (X : CompressedExpansion R₀.signature)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  {good : Fin R₀.signature.coupons → Prop}

/-- **Every coordinate of the expansion of a compressed expression is a variable of the text, a turn slot or fixed
by consistency** (Lemma 14.34), at every lift: the label of an occurrence and the slot of a
reader are variables of the text, and so are the slots of a selected reader layer; the reader slots of a table entry
and of a cap, and those of the reader layer of a read cup, are its turn slots (`turnCoords`); the other labels, of
the composites, tensor products, identities and reads and of the coupons of the word nodes, are fixed by consistency.
The coupons of the word nodes satisfy a law of coupons natural at every lift: those of the table entries and the caps,
and the letter cups, whose read cups are the cups of the expansion. -/
theorem cover_expandVars
    (hgood : ∀ k, good k → ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k)
    (htable : ∀ l u v e, X.table l u v = some e → Bend.CouponsIn good e)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w)) (hcup : ∀ a, ForcedBy good (letterCup a))
    (hcap : ∀ w e, X.cap w = some e → Bend.CouponsIn good e) (ws : WordProgram) :
    ∀ (c : CExpr R₀.signature) (ρ : H) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ j, j < Expr.arity E.2.2 →
        (j ∈ ps ∨ j ∈ wordCoords ws X (turnCoords X letterCup ws) c) ∨ T.FreeCoord laws mat A ρ E.2.2 j
  | .occ k, ρ, E, ps, hE => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      intro j hj
      change j < 1 at hj
      exact Or.inl (Or.inl (List.mem_singleton.mpr (by omega)))
  | .read a, ρ, E, ps, hE => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      intro j hj
      change j < 2 at hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (Or.inl (List.mem_singleton.mpr rfl))
  | .table l s t, ρ, E, ps, hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, rfl⟩ := hE
      intro j hj
      rcases T.cover_readSlots hgood e (htable _ _ _ e he) ρ j hj with hm | hfr
      · refine Or.inl (Or.inr ?_)
        simp only [wordCoords, turnCoords, he]
        exact hm
      · exact Or.inr hfr
  | .identity w, ρ, E, ps, hE => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      intro j hj
      change j < 1 at hj
      exact Or.inr (show j = 0 by omega)
  | .cup q, ρ, E, ps, hE => by
      simp only [CExpr.expandVars, hcupX, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      intro j hj
      change j < 1 + Expr.arity (wordCup X.letterOf letterCup (portWordAt ws q)) +
        Expr.arity (readsOn (S := R₀.signature)
          ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf)) at hj
      by_cases h0 : j = 0
      · exact Or.inr (Or.inl h0)
      by_cases hlt : j < 1 + Expr.arity (wordCup X.letterOf letterCup (portWordAt ws q))
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, hlt,
          T.cover_forcedBy hgood _ (forcedBy_wordCup_of hcup (portWordAt ws q)) ρ (j - 1) (by omega)⟩))
      · rcases T.cover_readSlots hgood
          (readsOn (S := R₀.signature) ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf))
          (couponsIn_of_isReadLayer (good := good) _ (isReadLayer_readsOn _)) ρ
          (j - 1 - Expr.arity (wordCup X.letterOf letterCup (portWordAt ws q))) (by omega) with hm | hfr
        · refine Or.inl (Or.inr ?_)
          rw [readSlots_readsOn] at hm
          show j ∈ (readsSlots ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf)).map
            (· + (1 + Expr.arity (wordCup X.letterOf letterCup (portWordAt ws q))))
          refine List.mem_map.mpr ⟨_, hm, ?_⟩
          show j - 1 - Expr.arity (wordCup X.letterOf letterCup (portWordAt ws q)) +
            (1 + Expr.arity (wordCup X.letterOf letterCup (portWordAt ws q))) = j
          omega
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, hfr⟩))
  | .cap q, ρ, E, ps, hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, rfl⟩ := hE
      intro j hj
      rcases T.cover_readSlots hgood e (hcap _ e he) ρ j hj with hm | hfr
      · refine Or.inl (Or.inr ?_)
        simp only [wordCoords, turnCoords, he]
        exact hm
      · exact Or.inr hfr
  | .select ls, ρ, E, ps, hE => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      intro j hj
      rcases T.cover_readSlots hgood (readsOn (S := R₀.signature) ls)
        (couponsIn_of_isReadLayer (good := good) _ (isReadLayer_readsOn ls)) ρ j hj with hm | hfr
      · refine Or.inl (Or.inl ?_)
        rw [readSlots_readsOn] at hm
        exact hm
      · exact Or.inr hfr
  | .comp f g, ρ, E, ps, hE => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE with hv
        subst hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        intro j hj
        simp only [Expr.arity, SymPlGH.Record.Direct.arity_castSource] at hj
        have hwc : wordCoords ws X (turnCoords X letterCup ws) (.comp f g) =
            (wordCoords ws X (turnCoords X letterCup ws) f).map (· + 1) ++
              (wordCoords ws X (turnCoords X letterCup ws) g).map (· + (1 + Expr.arity e)) := by
          simp only [wordCoords, arityC_eq ws hf]
        rw [hwc]
        by_cases h0 : j = 0
        · exact Or.inr (Or.inl h0)
        by_cases hlt : j < 1 + Expr.arity e
        · rcases cover_expandVars hgood htable hcupX hcup hcap ws f ρ hf (j - 1)
            (show j - 1 < Expr.arity e by omega) with (hm | hm) | hfr
          · refine Or.inl (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j - 1, hm, ?_⟩))))
            show j - 1 + 1 = j
            omega
          · refine Or.inl (Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j - 1, hm, ?_⟩))))
            show j - 1 + 1 = j
            omega
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, hlt, hfr⟩))
        · rcases cover_expandVars hgood htable hcupX hcup hcap ws g ρ hg (j - 1 - Expr.arity e)
            (show j - 1 - Expr.arity e < Expr.arity e' by omega) with (hm | hm) | hfr
          · refine Or.inl (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j - 1 - Expr.arity e, hm, ?_⟩))))
            show j - 1 - Expr.arity e + (1 + Expr.arity e) = j
            omega
          · refine Or.inl (Or.inr (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j - 1 - Expr.arity e, hm, ?_⟩))))
            show j - 1 - Expr.arity e + (1 + Expr.arity e) = j
            omega
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, (T.freeCoord_castSource _ _ _ _).mpr hfr⟩))
      · exact absurd hE (by simp)
  | .tensor f g, ρ, E, ps, hE => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        intro j hj
        simp only [Expr.arity] at hj
        have hwc : wordCoords ws X (turnCoords X letterCup ws) (.tensor f g) =
            (wordCoords ws X (turnCoords X letterCup ws) f).map (· + 1) ++
              (wordCoords ws X (turnCoords X letterCup ws) g).map (· + (1 + Expr.arity e)) := by
          simp only [wordCoords, arityC_eq ws hf]
        rw [hwc]
        by_cases h0 : j = 0
        · exact Or.inr (Or.inl h0)
        by_cases hlt : j < 1 + Expr.arity e
        · rcases cover_expandVars hgood htable hcupX hcup hcap ws f (leftLift T.σ v' ρ) hf (j - 1)
            (show j - 1 < Expr.arity e by omega) with (hm | hm) | hfr
          · refine Or.inl (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j - 1, hm, ?_⟩))))
            show j - 1 + 1 = j
            omega
          · refine Or.inl (Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j - 1, hm, ?_⟩))))
            show j - 1 + 1 = j
            omega
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, hlt, hfr⟩))
        · rcases cover_expandVars hgood htable hcupX hcup hcap ws g ρ hg (j - 1 - Expr.arity e)
            (show j - 1 - Expr.arity e < Expr.arity e' by omega) with (hm | hm) | hfr
          · refine Or.inl (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j - 1 - Expr.arity e, hm, ?_⟩))))
            show j - 1 - Expr.arity e + (1 + Expr.arity e) = j
            omega
          · refine Or.inl (Or.inr (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j - 1 - Expr.arity e, hm, ?_⟩))))
            show j - 1 - Expr.arity e + (1 + Expr.arity e) = j
            omega
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, hfr⟩))
      · exact absurd hE (by simp)

end Expansion

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
