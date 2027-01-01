module

public import SymPlGH.Even.Direct.OwnerStartEnds
public import SymPlGH.Even.Direct.RecipeAnchorsBridge
public import SymPlGH.Even.Direct.Route.RouteTableDischarge

/-!
# The strands of an owner from its ends to their starts

Lemma 14.34 (a strand is a path through the nodes; it ends at a leg of a
bounded coupon that is not a continuation, or at a current argument of a transport), Lemma 14.34 (every strand has a
chosen start, at an end or at a cut of a circle).

A strand through an end without a partner, off the rails, meets no cut of its recipe (`Expr.not_ownerCut_of_free`), so
its cut strand is its strand (`Expr.cutLinked_of_endLinked`); it has exactly one other end without a partner, of the
other direction (`Expr.otherEnd_out`). In the compiled recipe the origins of the two ends are joined by the links off
the pairs of the cuts (`otherEnd_joined`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
  {lab : ℕ → List LabelSeg}

/-- **A strand through an end without a partner, off the rails, meets no cut**: a circle cut lies on a strand all of
whose ends have partners, and the rails are cut only at rail letters. -/
theorem not_ownerCut_of_free {r : Recipe} {e : (ℕ × ℕ) × Bool} (hfree : joinPartner ws listOne tsrc r e = none)
    (hoff : ∀ e'', EndLinked ws listOne tsrc r e e'' → rail (letterOf ws e''.1) = false) {e' : (ℕ × ℕ) × Bool}
    (hlink : EndLinked ws listOne tsrc r e e') : ¬ ownerCut ws listOne tsrc rail r e'.1 := by
  rintro ⟨-, hc | hc⟩
  · obtain ⟨-, hin, -⟩ := (mem_circleCutsOf ws listOne tsrc rail).mp hc
    exact hin e.1 (Relation.EqvGen.symm _ _ (linked_of_endLinked hlink)) e.2 hfree
  · rw [hoff e' hlink] at hc
    exact Bool.false_ne_true hc

/-- **A strand meeting no cut is its own cut strand.** -/
theorem cutLinked_of_endLinked {Cut : ℕ × ℕ → Prop} {r : Recipe} {e : (ℕ × ℕ) × Bool}
    (hc : ∀ e'', EndLinked ws listOne tsrc r e e'' → ¬ Cut e''.1) {e' : (ℕ × ℕ) × Bool}
    (h : EndLinked ws listOne tsrc r e e') : CutLinked ws listOne tsrc Cut r e e' := by
  have step : ∀ a b, EndLinked ws listOne tsrc r e a → (∃ u, endPartner ws listOne tsrc r u a = some b) →
      CutLinked ws listOne tsrc Cut r a b := by
    rintro a b ha ⟨u, hu⟩
    refine Relation.EqvGen.rel _ _ ⟨u, ?_⟩
    cases u
    · simpa [cutPartner, endPartner] using hu
    · simp only [endPartner, ↓reduceIte, Option.some.injEq] at hu
      simp [cutPartner, hc a ha, hu]
  suffices H : ∀ a b, Relation.EqvGen (fun x y => ∃ u, endPartner ws listOne tsrc r u x = some y) a b →
      EndLinked ws listOne tsrc r e a → CutLinked ws listOne tsrc Cut r a b from
    H e e' h (Relation.EqvGen.refl e)
  intro a b hab
  induction hab with
  | rel a b hab => exact fun ha => step a b ha hab
  | refl a => exact fun _ => Relation.EqvGen.refl a
  | symm a b hba ih =>
      exact fun ha => Relation.EqvGen.symm _ _ (ih (Relation.EqvGen.trans _ _ _ ha (Relation.EqvGen.symm _ _ hba)))
  | trans a b c hab _ ih₁ ih₂ =>
      exact fun ha => Relation.EqvGen.trans _ _ _ (ih₁ ha) (ih₂ (Relation.EqvGen.trans _ _ _ ha hab))

/-- **The other end of a strand from an end without a partner has the other direction** (Lemma 14.34: a strand is a path
with one start): in a recipe reading each address once, typed by labels, whose tables continue every letter once and
continue their letters. -/
theorem otherEnd_out {r : Recipe} (hnd : r.addresses.Nodup) (hT : r.TablesOnce ws listOne tsrc)
    (hTy : r.Typed ws) (hL : r.LabelTyped lab ws listOne tsrc) (hC : TablesContinue ws listOne tsrc r)
    {a : (ℕ × ℕ) × Bool} (ha : joinPartner ws listOne tsrc r a = none) (hpos : a.1 ∈ positions ws r) :
    ∃ b, b ≠ a ∧ joinPartner ws listOne tsrc r b = none ∧ EndLinked ws listOne tsrc r a b ∧
      endOut lab b = !endOut lab a ∧
      ∀ e', joinPartner ws listOne tsrc r e' = none → EndLinked ws listOne tsrc r a e' → e' = a ∨ e' = b := by
  obtain ⟨b, L, hwalk, hba, hb, huniq⟩ := exists_otherEnd hnd hT hC ha hpos
  have hflip := pairSeq_flip (endPartner_out ws listOne tsrc lab hL hTy hC) L hwalk
  refine ⟨b, hba, hb, endLinked_of_pairSeq L hwalk, ?_, huniq⟩
  simp only at hflip
  cases hb' : endOut lab b <;> cases ha' : endOut lab a <;> simp_all

end Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Walk

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (ws0 : WordProgram) (P : DecoProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (rail : Letter → Bool) (lab : ℕ → List LabelSeg)
  (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

include hws in
/-- **The two ends of a strand from an end without a partner, off the rails, have origins joined by the links off the
pairs of the cuts** (for Lemma 14.24): in a recipe reading each address once, typed by segments and by labels, a
letter per segment, its tables continuing every letter once and realizing their joins of the letters off the rails, its
coupons having as many output origins as output letters and, at their output letters off the rails, turn slots, text
variables or the input letters they continue as origins, its cuts the cuts of its circles at distinct letters of each
cap, and its caps with read letters reading two slots per letter, the other end without a partner of the strand has the
other direction and its origins are joined to those of the end. -/
theorem otherEnd_joined {r : Recipe} (hnd : r.addresses.Nodup)
    (hlen : ∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length)
    (hW : WordsOK NT ws ra cutsAt segs P X carries r)
    (hcl : ∀ c ∈ recipeTriples r, ∀ vb tb, (outOrigins X ws letterCup tabOrig
      (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).length = (ws.word (ra c.2.2)).length)
    (hTO : r.TablesOnce ws0 listOne tsrc) (hTC : Expr.TablesContinue ws0 listOne tsrc r) (hTy : r.Typed ws0)
    (hlab : r.LabelTyped lab ws0 listOne tsrc) (hraild : ∀ a, rail (dualLetter a) = rail a)
    (htabJ : ∀ free, TablesJoin NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 listOne tsrc
      (fun y => rail (Expr.letterOf ws0 y) = false) r)
    (hout : ∀ c ∈ recipeTriples r, ∀ x : ℕ × ℕ, x.1 = c.2.2 → x.2 < (ws0.word x.1).length →
      rail (Expr.letterOf ws0 x) = false → ∀ k < letLen ws ra segs x, ∀ vb tb,
        CouponOutOK NT ws ra segs X letterCup tabOrig ws0 listOne tsrc c x k vb tb)
    (hcut : ∀ w ∈ Expr.capAddrs r, ∀ c ∈ cutsAt w, (w, c.1) ∈ Expr.circleCutsOf ws0 listOne tsrc rail r)
    (hcapT : ∀ x ∈ Expr.capLetters ws0 rail r,
      nTurns X ws letterCup (.cap (ra x.1, false)) = (ws.word (ra x.1)).length + (ws.word (ra x.1)).length)
    {e₀ : (ℕ × ℕ) × Bool} (hfree : Expr.joinPartner ws0 listOne tsrc r e₀ = none)
    (hpos : e₀.1 ∈ Expr.positions ws0 r) (hoff : rail (Expr.letterOf ws0 e₀.1) = false) :
    ∃ e₁, e₁ ≠ e₀ ∧ Expr.joinPartner ws0 listOne tsrc r e₁ = none ∧ Expr.EndLinked ws0 listOne tsrc r e₀ e₁ ∧
      Expr.endOut lab e₁ = !Expr.endOut lab e₀ ∧ rail (Expr.letterOf ws0 e₁.1) = false ∧
      (∀ e'', Expr.EndLinked ws0 listOne tsrc r e₀ e'' → ∀ k < letLen ws ra segs e''.1,
        endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 e'' k ≠ .occOut) ∧
      EndsJoined NT ws ra cutsAt segs X letterCup tabOrig r
        (strandStepsF X ws letterCup carries tabOrig tabSteps
          ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) (recipeC NT ws ra cutsAt r) 0 0)
        e₀ e₁ := by
  have hoffAll := Expr.offRails_of_letter hlab hTy hTC hraild hoff
  obtain ⟨e₁, hne, hfree₁, hlink, hout₁, -⟩ := Expr.otherEnd_out hnd hTO hTy hlab hTC hfree hpos
  have hcf : ∀ e'', Expr.EndLinked ws0 listOne tsrc r e₀ e'' → ¬ Expr.ownerCut ws0 listOne tsrc rail r e''.1 :=
    fun e'' h => Expr.not_ownerCut_of_free hfree hoffAll h
  have hCL := Expr.cutLinked_of_endLinked hcf hlink
  have hT : ∀ w ∈ Expr.capAddrs r, cutsAt w ≠ [] →
      nTurns X ws letterCup (.cap (ra w, false)) = (ws.word (ra w)).length + (ws.word (ra w)).length := by
    intro w hw hne'
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne'
    exact hcapT _ ((Expr.mem_circleCutsOf ws0 listOne tsrc rail).mp (hcut w hw c hc)).1
  have hCF := capsFree_passCuts NT ws ra cutsAt segs cw cv X letterCup carries P hws r 0 0 0 []
    ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) hW hT fun j hj _ _ => hj
  -- the letters of the strand of `e₀` are off the rails
  have hnr : ∀ y, Expr.Linked ws0 listOne tsrc r e₀.1 y → rail (Expr.letterOf ws0 y) = false := fun y hy =>
    hoffAll (y, false) (Expr.eqvGen_ends ws0 listOne tsrc hnd hy e₀.2 false)
  have hS : ∀ y z, Expr.Linked ws0 listOne tsrc r e₀.1 y → Expr.Linked ws0 listOne tsrc r y z →
      Expr.Linked ws0 listOne tsrc r e₀.1 z := fun _ _ hy hyz => .trans _ _ _ hy hyz
  have hTJ : TablesJoin NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps
      ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) ws0 listOne tsrc
      (Expr.Linked ws0 listOne tsrc r e₀.1) r := fun c' hc' vb tb e e' h he =>
    htabJ _ c' hc' vb tb e e' h (hnr _ he)
  have hocc : ∀ c' ∈ recipeTriples r, ∀ y : ℕ × ℕ, y.1 = c'.2.2 → Expr.Linked ws0 listOne tsrc r e₀.1 y →
      ∀ k < letLen ws ra segs y, ∀ vb tb, CouponOutOK NT ws ra segs X letterCup tabOrig ws0 listOne tsrc c' y k vb tb :=
    fun c' hc' y hy hSy => by
      obtain ⟨b, -, hyb⟩ := List.mem_flatMap.mp (Expr.positions_of_linked ws0 listOne tsrc hSy hpos)
      obtain ⟨hb1, hb2⟩ := (Expr.mem_posWord ws0).mp hyb
      exact hout c' hc' y hy (by rw [hb1]; exact hb2) (hnr y hSy)
  have hcap : ∀ y, Expr.Linked ws0 listOne tsrc r e₀.1 y → y.1 ∈ Expr.capAddrs r →
      ¬ Expr.ownerCut ws0 listOne tsrc rail r y → y.2 ∉ (cutsAt y.1).map Prod.fst ∧
        nTurns X ws letterCup (.cap (ra y.1, false)) = (ws.word (ra y.1)).length + (ws.word (ra y.1)).length := by
    intro y hSy hya hnc
    refine ⟨fun hm => ?_, ?_⟩
    · obtain ⟨c', hc', he⟩ := List.mem_map.mp hm
      have := hcut y.1 hya c' hc'
      rw [he] at this
      exact hnc ⟨hya, Or.inl this⟩
    · have hyp := Expr.positions_of_linked ws0 listOne tsrc hSy hpos
      obtain ⟨b, -, hyb⟩ := List.mem_flatMap.mp hyp
      obtain ⟨hb1, hb2⟩ := (Expr.mem_posWord ws0).mp hyb
      exact hcapT y ((Expr.mem_capLetters ws0 rail).mpr ⟨hya, by rw [hb1]; exact hb2, hnr y hSy⟩)
  refine ⟨e₁, hne, hfree₁, hlink, hout₁, hoffAll e₁ hlink, fun e'' h k hk => ?_, ?_⟩
  · exact endOrig_ne_occOut NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries listOne tsrc hws
      (Expr.Linked ws0 listOne tsrc r e₀.1) r hnd hlen hW hcl hS hocc 0 0 e'' k
      (Expr.mem_positions_of_endLinked h hpos) (Expr.linked_of_endLinked h) hk
  exact endOrig_cutLinked NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps
    ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) ws0 P listOne tsrc hws
    (Expr.ownerCut ws0 listOne tsrc rail r) (Expr.Linked ws0 listOne tsrc r e₀.1) hnd hlen hW hcl hS hocc hTJ hcap
    hCF hpos (Relation.EqvGen.refl e₀.1) hCL

end Walk

end SymPlGH.Record.Direct
