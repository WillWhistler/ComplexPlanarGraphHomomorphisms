module

public import SymPlGH.Even.Direct.OwnerFreeEnds
public import SymPlGH.Even.Direct.OwnerStartFacts
public import SymPlGH.Even.Direct.DeadShapes
public import SymPlGH.Even.Direct.RecipeAnchorsRecipe

/-!
# The free inputs of the tables of an owner reach its target or a reader

Lemma 14.34 (a strand ends at a leg of a bounded coupon that is not a
continuation, at a current argument of a transport, or it is a circle), Lemma 14.34 (every
strand has a chosen start).

A join of a coupon is a join of every recipe holding it (`joinPartner_ne_none_of_triple`). At an owner with the facts
of its starts whose occurrences read the empty word and whose strands off the rails join no two dead input ends
(`Expr.DeadOK`), the strand from a free input of a table of list `1` off the rails, other than the current argument of a
transport, has its other free end at a place of the target or at an end read by a variable (`ownerDead_of_deadOK`): of
the free ends (`Expr.free_cases`) the source ends are none, an output inside a coupon is read
(`Expr.outEnd_reader`), an input inside an occurrence does not exist, and an input inside a table is a current
argument or a dead input end.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-- **A join of a coupon is a join of every recipe holding it.** -/
theorem joinPartner_ne_none_of_triple {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} :
    ∀ (r : Recipe) {c : ℕ × ℕ × ℕ}, c ∈ recipeTriples r → ∀ {e : (ℕ × ℕ) × Bool},
      Expr.joinPartner ws listOne tsrc (.coupon c.1 c.2.1 c.2.2) e ≠ none →
      Expr.joinPartner ws listOne tsrc r e ≠ none
  | .coupon l s t, c, hc, e, h => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      exact h
  | .identity _, _, hc, _, _ => by simp [recipeTriples] at hc
  | .cup _, _, hc, _, _ => by simp [recipeTriples] at hc
  | .cap _, _, hc, _, _ => by simp [recipeTriples] at hc
  | .comp f g, c, hc, e, h => by
      simp only [Expr.joinPartner]
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (joinPartner_ne_none_of_triple f hc h)
        simp [hx]
      · cases hf : Expr.joinPartner ws listOne tsrc f e with
        | some x => simp
        | none =>
          obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (joinPartner_ne_none_of_triple g hc h)
          simp [hx]
  | .tensor f g, c, hc, e, h => by
      simp only [Expr.joinPartner]
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (joinPartner_ne_none_of_triple f hc h)
        simp [hx]
      · cases hf : Expr.joinPartner ws listOne tsrc f e with
        | some x => simp
        | none =>
          obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (joinPartner_ne_none_of_triple g hc h)
          simp [hx]

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (P : DecoProgram)
  (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)
  (ws0 : WordProgram) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL : ℕ → Bool)
  (lab : ℕ → List LabelSeg)

/-- **The strand from a free input of a table of an owner reaches its target or an end read by a variable**
(Lemma 14.34), when its occurrences read the empty word and no strand off the rails joins two dead input
ends. -/
theorem ownerDead_of_deadOK {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0
      NT.listOne transportLabel coreOf chartL lab r)
    (hocc : r.OccEmpty ws0 NT.listOne)
    (hD : Expr.DeadOK ws0 NT.listOne (letterSrcAt transportLabel coreOf) rail transportLabel r) :
    ∀ c ∈ recipeTriples r, NT.listOne c.1 = true → ∀ j < (ws0.word c.2.1).length,
      Expr.joinPartner ws0 NT.listOne (letterSrcAt transportLabel coreOf) r ((c.2.1, j), true) = none →
      rail (Expr.letterOf ws0 (c.2.1, j)) = false → ¬ (c.1 = transportLabel ∧ j + 1 = (ws0.word c.2.1).length) →
      ∃ g, Expr.joinPartner ws0 NT.listOne (letterSrcAt transportLabel coreOf) r g = none ∧
        Expr.EndLinked ws0 NT.listOne (letterSrcAt transportLabel coreOf) r ((c.2.1, j), true) g ∧
        (g ∈ Expr.tgtEnds ws0 r ∨ ∃ c' ∈ recipeTriples r, ReaderEnd NT rail ws0 transportLabel c' g.1 g.2) := by
  intro c hc hl j hj hjp hoff harg
  have hpos : (c.2.1, j) ∈ Expr.positions ws0 r :=
    List.mem_flatMap.mpr ⟨c.2.1, (recipeTriples_addresses r c hc).1, (Expr.mem_posWord ws0).mpr ⟨rfl, hj⟩⟩
  have hdead : Expr.DeadIn ws0 NT.listOne (letterSrcAt transportLabel coreOf) transportLabel r ((c.2.1, j), true) :=
    ⟨c, hc, hl, rfl, hj, rfl, Classical.byContradiction fun h => joinPartner_ne_none_of_triple r hc h hjp, harg⟩
  have hoffR : Expr.OffRails ws0 NT.listOne (letterSrcAt transportLabel coreOf) rail r ((c.2.1, j), true) :=
    Expr.offRails_of_letter F.labTyped F.typed F.cont F.railDual hoff
  obtain ⟨b, n, hseq, hbne, hbfree, -⟩ := Expr.exists_otherEnd F.nodup F.once F.cont hjp hpos
  have hEb : Expr.EndLinked ws0 NT.listOne (letterSrcAt transportLabel coreOf) r ((c.2.1, j), true) b :=
    Expr.endLinked_of_pairSeq n hseq
  have hnd := hD _ hdead hoffR b hbfree hEb hbne
  refine ⟨b, hbfree, hEb, ?_⟩
  have hposb := Expr.mem_positions_of_endLinked hEb hpos
  have hoffb := hoffR b hEb
  rcases Expr.free_cases ws0 NT.listOne (letterSrcAt transportLabel coreOf) r F.typed b hposb hbfree with
    hs | ht | ⟨c', hc', hin⟩
  · rw [F.srcEnds] at hs
    exact absurd hs List.not_mem_nil
  · exact Or.inl ht
  · rcases hin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases Expr.outEnd_reader F.nodup F.freeOut hbfree hposb hoffb ⟨c', hc', h1, h2⟩ with
        ⟨c'', hc'', hl'', h1', h2', h3'⟩ | ⟨c'', hc'', h0, h1', h2', h3', h4'⟩
      · exact Or.inr ⟨c'', hc'', Or.inl ⟨hl'', h1', h2', h3', hoffb⟩⟩
      · exact Or.inr ⟨c'', hc'', Or.inr (Or.inl ⟨h0, h1', h2', h3', h4'⟩)⟩
    · obtain ⟨⟨y1, j'⟩, b2⟩ := b
      simp only at h1 h2
      subst h1 h2
      have hj' : j' < (ws0.word c'.2.1).length := by
        obtain ⟨w, -, hxw⟩ := List.mem_flatMap.mp hposb
        obtain ⟨hw, hlt⟩ := (Expr.mem_posWord ws0).mp hxw
        simp only at hw hlt
        rw [hw]
        exact hlt
      cases hL : NT.listOne c'.1
      · rw [hocc c' hc' hL] at hj'
        exact absurd hj' (Nat.not_lt_zero _)
      · by_cases harg' : c'.1 = transportLabel ∧ j' + 1 = (ws0.word c'.2.1).length
        · exact Or.inr ⟨c', hc', Or.inr (Or.inr ⟨harg'.1, rfl, harg'.2, rfl⟩)⟩
        · exact absurd ⟨c', hc', hL, rfl, hj', rfl,
            Classical.byContradiction fun h => joinPartner_ne_none_of_triple r hc' h hbfree, harg'⟩ hnd

end SymPlGH.Record.Direct
