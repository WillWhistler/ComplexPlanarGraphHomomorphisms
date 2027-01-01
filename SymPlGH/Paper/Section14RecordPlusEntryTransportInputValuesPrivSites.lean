module

public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesPrivSteps
public import SymPlGH.Paper.Section14RecordPlusEval
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoSiteMap

/-!
# The evaluation expression is `D⁺` with its special sites replaced (Section 14.10; proof of Lemma 14.23)

The evaluation expression of a record (`Record.evalWithG`) is built as the expansion `D⁺` (`Record.plusWithG`), node by
node with the same legs, except at the detached trees and the fixed tensors, which it replaces by their island cores
and by their coupons read at all outputs (`evalNode`). So the two expressions are related by `Sited` (`sited_root`):
equal subterms, composites and tensor products of related arms, and the pairs of the expansions of a special node
(`Record.SpecSite`), as soon as every special node with an expansion has an evaluation and conversely.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- **Two expressions related off their sites**: equal subterms, composites and tensor products of related arms, and
pairs of sites. -/
inductive Sited (Site : CExpr S → CExpr S → Prop) : CExpr S → CExpr S → Prop
  | refl (c : CExpr S) : Sited Site c c
  | comp {f g f' g' : CExpr S} : Sited Site f f' → Sited Site g g' → Sited Site (.comp f g) (.comp f' g')
  | tensor {f g f' g' : CExpr S} : Sited Site f f' → Sited Site g g' → Sited Site (.tensor f g) (.tensor f' g')
  | site {d d' : CExpr S} : Site d d' → Sited Site d d'

/-- **Two optional expressions related off their sites**: both absent, or both present and related. -/
def OptSited (Site : CExpr S → CExpr S → Prop) (a b : Option (CExpr S)) : Prop :=
  (a = none ∧ b = none) ∨ ∃ x x', a = some x ∧ b = some x' ∧ Sited Site x x'

variable {Site : CExpr S → CExpr S → Prop}

theorem OptSited.refl (a : Option (CExpr S)) : OptSited Site a a := by
  cases a with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some x => exact Or.inr ⟨x, x, rfl, rfl, .refl x⟩

theorem optSited_map {α : Type} (o : Option α) (F F' : α → CExpr S) (h : ∀ a, Sited Site (F a) (F' a)) :
    OptSited Site (o.map F) (o.map F') := by
  cases o with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some a => exact Or.inr ⟨_, _, rfl, rfl, h a⟩

theorem optSited_bind {α : Type} (o : Option α) (G G' : α → Option (CExpr S))
    (h : ∀ a, OptSited Site (G a) (G' a)) : OptSited Site (o.bind G) (o.bind G') := by
  cases o with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some a => exact h a

theorem optSited_bind₂ (a b : Option (CExpr S)) (G G' : CExpr S → Option (CExpr S)) (hab : OptSited Site a b)
    (h : ∀ x x', Sited Site x x' → OptSited Site (G x) (G' x')) :
    OptSited Site (a.bind G) (b.bind G') := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨x, x', rfl, rfl, hx⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact h x x' hx

theorem optSited_map₂ (a b : Option (CExpr S)) (F F' : CExpr S → CExpr S) (hab : OptSited Site a b)
    (h : ∀ x x', Sited Site x x' → Sited Site (F x) (F' x')) :
    OptSited Site (a.map F) (b.map F') := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨x, x', rfl, rfl, hx⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨_, _, rfl, rfl, h x x' hx⟩

theorem OptSited.getD {a b : Option (CExpr S)} (h : OptSited Site a b) (c : CExpr S) :
    Sited Site (a.getD c) (b.getD c) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, x', rfl, rfl, hx⟩
  · exact .refl c
  · exact hx

theorem forall₂_optSited_getD {l l' : List (Option (CExpr S))} (h : List.Forall₂ (OptSited Site) l l') (j : ℕ) :
    OptSited Site (l.getD j none) (l'.getD j none) := by
  induction h generalizing j with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hab _ ih =>
      cases j with
      | zero => exact hab
      | succ j => exact ih j

end Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **A side of a rotation keeps related expressions related.** -/
theorem sited_sideE {Site : CExpr P.R.signature → CExpr P.R.signature → Prop} (D : List (ℕ × Bool)) (ok : Bool)
    (wires tgtWires : List Item) {x x' : CExpr P.R.signature} (hx : Sited Site x x') :
    Sited Site (Cat.sideE ws D ok wires tgtWires x) (Cat.sideE ws D ok wires tgtWires x') := by
  unfold PlusCatalogue.sideE
  split_ifs with hok
  swap
  · exact hx
  unfold PlusCatalogue.sideCore
  split
  · exact .refl _
  · split
    · split_ifs
      · exact .refl _
      · exact hx
    · split_ifs
      · exact .refl _
      · exact hx
    · exact hx
  · exact hx

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)

/-- **An ordinary node keeps related expressions related**: the expansion of a node that is neither a detached tree
nor a fixed tensor, at two environments related node by node. -/
theorem optSited_nodePlus {Site : CExpr P.R.signature → CExpr P.R.signature → Prop}
    (legs : ℕ → Option (List Item × List Item)) (env env' : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j, OptSited Site (env j) (env' j)) (i : ℕ) (e : ENode)
    (hd : ∀ t w, e ≠ .detached t w) (hf : ∀ t s g, e ≠ .fixed t s g) (hm : ∀ t s g, e ≠ .fixedMap t s g) :
    OptSited Site (Cat.nodePlus ws leg K legs env i e) (Cat.nodePlus ws leg K legs env' i e) := by
  cases e with
  | fixed t s g => exact absurd rfl (hf t s g)
  | fixedMap t s g => exact absurd rfl (hm t s g)
  | detached t w => exact absurd rfl (hd t w)
  | cup p => exact OptSited.refl _
  | ident p => exact OptSited.refl _
  | transport p w inv => exact OptSited.refl _
  | rotMap tR tL j k =>
      simp only [PlusCatalogue.nodePlus]
      refine optSited_bind₂ _ _ _ _ (henv tR) fun xR xR' hR => ?_
      refine optSited_bind₂ _ _ _ _ (henv tL) fun xL xL' hL => ?_
      refine optSited_bind₂ _ _ _ _ (henv j) fun xJ xJ' hJ => ?_
      refine optSited_bind _ _ _ fun lR => optSited_bind _ _ _ fun lL => optSited_bind _ _ _ fun lJ => ?_
      refine optSited_bind _ _ _ fun cJ => optSited_bind _ _ _ fun cR => optSited_bind _ _ _ fun cL => ?_
      refine optSited_bind _ _ _ fun cLt => optSited_map _ _ _ fun cRt => ?_
      exact .comp (.refl _) (.comp (.tensor (.comp (.tensor (.refl _) (sited_sideE Cat ws _ _ _ _ hL))
        (.tensor (sited_sideE Cat ws _ _ _ _ hR) (.refl _))) (.refl _))
        (.comp (.tensor (.refl _) (.tensor hJ (.refl _))) (.refl _)))
  | juxt a b =>
      simp only [PlusCatalogue.nodePlus]
      exact optSited_bind₂ _ _ _ _ (henv a) fun x x' hx =>
        optSited_map₂ _ _ _ _ (henv b) fun y y' hy => .tensor hx hy
  | mtensor a b =>
      simp only [PlusCatalogue.nodePlus]
      exact optSited_bind₂ _ _ _ _ (henv a) fun x x' hx =>
        optSited_map₂ _ _ _ _ (henv b) fun y y' hy => .tensor hx hy
  | apply m a =>
      simp only [PlusCatalogue.nodePlus]
      exact optSited_bind₂ _ _ _ _ (henv a) fun x x' hx =>
        optSited_map₂ _ _ _ _ (henv m) fun y y' hy => .comp hx hy
  | mcomp a b =>
      simp only [PlusCatalogue.nodePlus]
      exact optSited_bind₂ _ _ _ _ (henv a) fun x x' hx =>
        optSited_map₂ _ _ _ _ (henv b) fun y y' hy => .comp hx hy
  | scalar _ a =>
      simp only [PlusCatalogue.nodePlus]
      exact henv a
  | placeCup p a k =>
      simp only [PlusCatalogue.nodePlus]
      exact optSited_bind₂ _ _ _ _ (henv a) fun x x' hx =>
        optSited_bind _ _ _ fun la => optSited_map _ _ _ fun c => .comp hx (.refl _)
  | rotate a k =>
      simp only [PlusCatalogue.nodePlus]
      exact optSited_bind₂ _ _ _ _ (henv a) fun x x' hx =>
        optSited_bind _ _ _ fun la => optSited_map _ _ _ fun c =>
          .comp (.refl _) (.comp (.tensor (.refl _) (.tensor hx (.refl _))) (.refl _))
  | close a k p =>
      simp only [PlusCatalogue.nodePlus]
      exact optSited_bind₂ _ _ _ _ (henv a) fun x x' hx =>
        optSited_bind _ _ _ fun la => optSited_bind _ _ _ fun c => optSited_map _ _ _ fun d => .comp hx (.refl _)
  | bend a k =>
      simp only [PlusCatalogue.nodePlus]
      exact optSited_bind₂ _ _ _ _ (henv a) fun x x' hx =>
        optSited_bind _ _ _ fun la => optSited_map _ _ _ fun c => .comp (.refl _) (.tensor (.refl _) hx)

variable (Ev : EvalData (P := P))

/-- **The sites of a record**: the expansion of a detached tree or a fixed tensor of the record and its evaluation. -/
def Record.SpecSite (r : Record) (d d' : CExpr P.R.signature) : Prop :=
  ∃ i, Record.specNode r i = true ∧
    Cat.nodePlus r.program leg K (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0)) = some d ∧
    evalNode Cat Ev K leg r (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0)) = some d'

theorem nodePlus_spec_env (r : Record) (legs : ℕ → Option (List Item × List Item))
    (env env' : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (e : ENode)
    (he : (∃ t w, e = .detached t w) ∨ (∃ t s g, e = .fixed t s g) ∨ (∃ t s g, e = .fixedMap t s g)) :
    Cat.nodePlus r.program leg K legs env i e = Cat.nodePlus r.program leg K legs env' i e := by
  rcases he with ⟨t, w, rfl⟩ | ⟨t, s, g, rfl⟩ | ⟨t, s, g, rfl⟩ <;> rfl

theorem evalNode_spec_env (r : Record) (legs : ℕ → Option (List Item × List Item))
    (env env' : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (e : ENode)
    (he : (∃ t w, e = .detached t w) ∨ (∃ t s g, e = .fixed t s g) ∨ (∃ t s g, e = .fixedMap t s g)) :
    evalNode Cat Ev K leg r legs env i e = evalNode Cat Ev K leg r legs env' i e := by
  rcases he with ⟨t, w, rfl⟩ | ⟨t, s, g, rfl⟩ | ⟨t, s, g, rfl⟩ <;> rfl

/-- **The evaluations of the nodes are related to their expansions off the sites**, node by node, when every special
node with an expansion has an evaluation and conversely. -/
theorem forall₂_optSited_plusFrom_evalFrom (r : Record)
    (hsome : ∀ i, Record.specNode r i = true →
      ((Cat.nodePlus r.program leg K (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode Cat Ev K leg r (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0))).isSome)) :
    ∀ (i : ℕ) (acc acc' : List (Option (CExpr P.R.signature))) (es : List ENode),
      (∀ k (hk : k < es.length), r.exprs.getD (i + k) (.cup 0) = es[k]) →
      List.Forall₂ (OptSited (Record.SpecSite Cat leg K Ev r)) acc acc' →
      List.Forall₂ (OptSited (Record.SpecSite Cat leg K Ev r))
        (Cat.plusFrom r.program leg K (r.exprLegs K) i acc es) (evalFrom Cat Ev K leg r (r.exprLegs K) i acc' es)
  | _, acc, acc', [], _, h => h
  | i, acc, acc', e :: rest, hes, h => by
      simp only [PlusCatalogue.plusFrom, evalFrom]
      refine forall₂_optSited_plusFrom_evalFrom r hsome (i + 1) _ _ rest
        (fun k hk => by
          have := hes (k + 1) (by simp; omega)
          rw [show i + (k + 1) = i + 1 + k by omega] at this
          simpa using this) ?_
      refine List.rel_append h (List.Forall₂.cons ?_ List.Forall₂.nil)
      have he : r.exprs.getD i (.cup 0) = e := by
        have := hes 0 (by simp)
        simpa using this
      by_cases hs : Record.specNode r i = true
      · have hsp : (∃ t w, e = .detached t w) ∨ (∃ t s g, e = .fixed t s g) ∨ (∃ t s g, e = .fixedMap t s g) := by
          unfold Record.specNode at hs
          rw [he] at hs
          cases e <;> simp at hs <;> simp
        rw [nodePlus_spec_env Cat leg K r _ _ (fun _ => none) i e hsp,
          evalNode_spec_env Cat leg K Ev r _ _ (fun _ => none) i e hsp]
        have hiff := hsome i hs
        rw [he] at hiff
        cases hp : Cat.nodePlus r.program leg K (r.exprLegs K) (fun _ => none) i e with
        | none =>
            cases hq : evalNode Cat Ev K leg r (r.exprLegs K) (fun _ => none) i e with
            | none => exact Or.inl ⟨rfl, rfl⟩
            | some d' => rw [hp, hq] at hiff; simp at hiff
        | some d =>
            cases hq : evalNode Cat Ev K leg r (r.exprLegs K) (fun _ => none) i e with
            | none => rw [hp, hq] at hiff; simp at hiff
            | some d' => exact Or.inr ⟨d, d', rfl, rfl, .site ⟨i, hs, by rw [he]; exact hp, by rw [he]; exact hq⟩⟩
      · have hd : ∀ t w, e ≠ .detached t w := by
          intro t w h; apply hs; unfold Record.specNode; rw [he, h]
        have hf : ∀ t s g, e ≠ .fixed t s g := by
          intro t s g h; apply hs; unfold Record.specNode; rw [he, h]
        have hm : ∀ t s g, e ≠ .fixedMap t s g := by
          intro t s g h; apply hs; unfold Record.specNode; rw [he, h]
        have hev : evalNode Cat Ev K leg r (r.exprLegs K) (fun j => acc'.getD j none) i e =
            Cat.nodePlus r.program leg K (r.exprLegs K) (fun j => acc'.getD j none) i e := by
          cases e <;> first | rfl | exact absurd rfl (hd _ _) | exact absurd rfl (hf _ _ _) |
            exact absurd rfl (hm _ _ _)
        rw [hev]
        exact optSited_nodePlus Cat r.program leg K (r.exprLegs K) _ _ (fun j => forall₂_optSited_getD h j) i e hd hf hm

/-- **The evaluation expression is `D⁺` with its special sites replaced** (`Sited` at `Record.SpecSite`), when every
special node with an expansion has an evaluation and conversely. -/
theorem sited_root (r : Record)
    (hsome : ∀ i, Record.specNode r i = true →
      ((Cat.nodePlus r.program leg K (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode Cat Ev K leg r (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0))).isSome)) :
    Sited (Record.SpecSite Cat leg K Ev r) (Record.plusWithG Cat leg K r).2 (Record.evalWithG Cat Ev K leg r).2 := by
  have h := forall₂_optSited_plusFrom_evalFrom Cat leg K Ev r hsome 0 [] [] r.exprs (fun k hk => by
    simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some])
    List.Forall₂.nil
  exact (forall₂_optSited_getD h r.rootNode).getD _

/-! ## From the related expressions to the matched flows -/

section Flows

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)} {Site : CExpr R₀.signature → CExpr R₀.signature → Prop}

/-- **A reading invariant along related expressions**: it passes from a composite or a tensor product of related arms
to the arms, along the public flow; at an equal subterm it gives the agreement off the sites at the same variables and
turn slots; at a site, the agreement of the two flows there. -/
structure ReadInv (I : CExpr R₀.signature → CExpr R₀.signature → ℕ → ℕ → ℕ → ℕ → H → TSel R₀.readerCount → Prop) :
    Prop where
  comp : ∀ {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
    Sited Site f f' → Sited Site g g' → I (.comp f g) (.comp f' g') vb vb' tb tb' ρ σ →
    (occReadNode carries f g || occReadLeg carries f g) = false ∧ I f f' vb vb' tb tb' ρ σ ∧
      I g g' (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f) (tb' + nTurns X' ws' letterCup' f') ρ
        (flowAt T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ f vb tb y t σ)
  tensor : ∀ {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
    Sited Site f f' → Sited Site g g' → I (.tensor f g) (.tensor f' g') vb vb' tb tb' ρ σ →
    I f f' vb vb' tb tb' (permLift (outPC T X ws g) ρ)
        (T.moveSel R₀.readerCount hreaders
          (topCL code act (inPC T X ws) (outPC T X ws) g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inPC T X ws f) (permLift (outPC T X ws g) ρ)) (σ.take (inLen ws f))) ∧
      I g g' (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f) (tb' + nTurns X' ws' letterCup' f') ρ
        (σ.drop (inLen ws f))
  refl : ∀ {c : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
    I c c vb vb' tb tb' ρ σ →
    SameOK X X' ws ws' letterCup letterCup' tabF tabF' c ∧
      (y.drop vb).take (nVars c) = (y'.drop vb').take (nVars c) ∧
      (t.drop tb).take (nTurns X ws letterCup c) = (t'.drop tb').take (nTurns X' ws' letterCup' c)
  site : ∀ {e e' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
    Site e e' → I e e' vb vb' tb tb' ρ σ →
    SiteAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF' e e'
      ((y.drop vb).take (nVars e)) ((y'.drop vb').take (nVars e'))
      ((t.drop tb).take (nTurns X ws letterCup e)) ((t'.drop tb').take (nTurns X' ws' letterCup' e')) ρ σ

/-- **Related expressions carrying a reading invariant are matched along the public flow.** -/
theorem flowMatch_of_sited {I : CExpr R₀.signature → CExpr R₀.signature → ℕ → ℕ → ℕ → ℕ → H →
      TSel R₀.readerCount → Prop}
    (hI : ReadInv (T := T) (hreaders := hreaders) (code := code) (act := act) (couponOutL := couponOutL)
      (carries := carries) (X := X) (X' := X') (ws := ws) (ws' := ws') (letterCup := letterCup)
      (letterCup' := letterCup') (tabF := tabF) (tabF' := tabF') (y := y) (y' := y') (t := t) (t' := t')
      (Site := Site) I)
    {c c' : CExpr R₀.signature} (h : Sited Site c c') :
    ∀ {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}, I c c' vb vb' tb tb' ρ σ →
      FlowMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
        vb vb' tb tb' ρ σ := by
  induction h with
  | refl c =>
      intro vb vb' tb tb' ρ σ hc
      obtain ⟨hs, hy, ht⟩ := hI.refl hc
      exact .same hs hy ht
  | comp hf hg ihf ihg =>
      intro vb vb' tb tb' ρ σ hc
      obtain ⟨hor, h1, h2⟩ := hI.comp hf hg hc
      exact .comp hor (ihf h1) (ihg h2)
  | tensor hf hg ihf ihg =>
      intro vb vb' tb tb' ρ σ hc
      obtain ⟨h1, h2⟩ := hI.tensor hf hg hc
      exact .tensor (ihf h1) (ihg h2)
  | site hs =>
      intro vb vb' tb tb' ρ σ hc
      exact .site (hI.site hs hc)

/-- **A leaf invariant along related expressions**: on top of a reading invariant, a leaf `p` of the first expression
numbered from `o` with its leaf `p'` in the second numbered from `o'`, passing to exactly the arm that holds it, lying
at the same place of an equal subterm, and in no site. -/
structure LeafInv (I : CExpr R₀.signature → CExpr R₀.signature → ℕ → ℕ → ℕ → ℕ → H → TSel R₀.readerCount → Prop)
    (J : CExpr R₀.signature → CExpr R₀.signature → ℕ → ℕ → ℕ → ℕ → H → TSel R₀.readerCount → ℕ → ℕ → ℕ → ℕ →
      Prop) : Prop where
  inv : ∀ {c c' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' p p' : ℕ},
    J c c' vb vb' tb tb' ρ σ o o' p p' → I c c' vb vb' tb tb' ρ σ
  comp : ∀ {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' p p' : ℕ},
    Sited Site f f' → Sited Site g g' → J (.comp f g) (.comp f' g') vb vb' tb tb' ρ σ o o' p p' →
    J f f' vb vb' tb tb' ρ σ o o' p p' ∨
      J g g' (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f) (tb' + nTurns X' ws' letterCup' f') ρ
        (flowAt T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ f vb tb y t σ)
        (o + leafCount f) (o' + leafCount f') p p'
  tensor : ∀ {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' p p' : ℕ},
    Sited Site f f' → Sited Site g g' → J (.tensor f g) (.tensor f' g') vb vb' tb tb' ρ σ o o' p p' →
    J f f' vb vb' tb tb' (permLift (outPC T X ws g) ρ)
        (T.moveSel R₀.readerCount hreaders
          (topCL code act (inPC T X ws) (outPC T X ws) g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inPC T X ws f) (permLift (outPC T X ws g) ρ)) (σ.take (inLen ws f))) o o' p p' ∨
      J g g' (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f) (tb' + nTurns X' ws' letterCup' f') ρ
        (σ.drop (inLen ws f)) (o + leafCount f) (o' + leafCount f') p p'
  refl : ∀ {c : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' p p' : ℕ},
    J c c vb vb' tb tb' ρ σ o o' p p' → ∃ i, i < leafCount c ∧ p = o + i ∧ p' = o' + i
  site : ∀ {e e' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' p p' : ℕ},
    Site e e' → ¬ J e e' vb vb' tb tb' ρ σ o o' p p'

/-- **A leaf carried by a leaf invariant lies off the sites** (`LeafIn`). -/
theorem leafIn_of_sited {I : CExpr R₀.signature → CExpr R₀.signature → ℕ → ℕ → ℕ → ℕ → H →
      TSel R₀.readerCount → Prop}
    {J : CExpr R₀.signature → CExpr R₀.signature → ℕ → ℕ → ℕ → ℕ → H → TSel R₀.readerCount → ℕ → ℕ → ℕ → ℕ → Prop}
    (hI : ReadInv (T := T) (hreaders := hreaders) (code := code) (act := act) (couponOutL := couponOutL)
      (carries := carries) (X := X) (X' := X') (ws := ws) (ws' := ws') (letterCup := letterCup)
      (letterCup' := letterCup') (tabF := tabF) (tabF' := tabF') (y := y) (y' := y') (t := t) (t' := t')
      (Site := Site) I)
    (hJ : LeafInv (T := T) (hreaders := hreaders) (code := code) (act := act) (couponOutL := couponOutL)
      (X := X) (X' := X') (ws := ws) (ws' := ws') (letterCup := letterCup) (letterCup' := letterCup') (tabF := tabF)
      (y := y) (t := t) (Site := Site) I J)
    {c c' : CExpr R₀.signature} (h : Sited Site c c') :
    ∀ {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' p p' : ℕ}, J c c' vb vb' tb tb' ρ σ o o' p p' →
      LeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
        vb vb' tb tb' ρ σ o o' p p' := by
  induction h with
  | refl c =>
      intro vb vb' tb tb' ρ σ o o' p p' hc
      obtain ⟨hs, hy, ht⟩ := hI.refl (hJ.inv hc)
      obtain ⟨i, hi, rfl, rfl⟩ := hJ.refl hc
      exact .same hs hy ht hi
  | @comp f g f' g' hf hg ihf ihg =>
      intro vb vb' tb tb' ρ σ o o' p p' hc
      obtain ⟨hor, h1, h2⟩ := hI.comp hf hg (hJ.inv hc)
      rcases hJ.comp hf hg hc with hl | hr
      · exact .compL hor (ihf hl) (flowMatch_of_sited hI hg h2)
      · exact .compR hor (flowMatch_of_sited hI hf h1) (ihg hr)
  | @tensor f g f' g' hf hg ihf ihg =>
      intro vb vb' tb tb' ρ σ o o' p p' hc
      obtain ⟨h1, h2⟩ := hI.tensor hf hg (hJ.inv hc)
      rcases hJ.tensor hf hg hc with hl | hr
      · exact .tensorL (ihf hl) (flowMatch_of_sited hI hg h2)
      · exact .tensorR (flowMatch_of_sited hI hf h1) (ihg hr)
  | site hs =>
      intro vb vb' tb tb' ρ σ o o' p p' hc
      exact absurd hc (hJ.site hs)

end Flows

end SymPlGH.Paper.Section14Record
