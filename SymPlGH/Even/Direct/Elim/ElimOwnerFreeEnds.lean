module

public import SymPlGH.Even.Direct.Elim.ElimOwnerRouteAnchors
public import SymPlGH.Even.Direct.TerminalFlip
public import SymPlGH.Even.Direct.RecipeAnchorsBridge
public import SymPlGH.Even.Direct.DeadFed

/-!
# The free entering ends of an owner are starts

Lemma 14.23 (a strand ends at a leg of a bounded coupon other than a continuation, or at the current argument of a
transport, unless it is a circle), Lemmas 14.34 and 14.37 (the closure `Lambda_N` of the current `N`).

An end without a partner through a join, off the source and the target of a recipe, lies inside a coupon
(`Expr.insideEnd_of_free`). Let the outputs without a partner of the tables of list `1` be new currents of transports
or rails, their inputs without a partner current arguments of transports, inputs of closures (tables continuing no
letter, of one dualized input letter) or rails, and let the occurrences read the empty word. Then a free end at which
a strand off the rails enters its letter, off the target, is a start (`Expr.anchorEnd_of_freeEnd`): the output of an
occurrence, the new current or the current argument of a transport. The input of a closure is no such end: the strand
from it leaves at a place of the target, where the anchored inputs exclude it, or at the input of another closure,
which carries the letter of the strand undualized (`Expr.labLetter_of_linked`), hence with the same direction, while the
two ends of a strand have opposite directions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **Two coupons of a recipe reading each address once with one source are one.** -/
alias recipeTriples_eq_of_src := SymPlGH.Record.Direct.Expr.triple_eq_of_src

/-- **An end without a partner through a join, off the source and the target, lies inside a coupon**: the letters of
the identities, the cups and the caps have both ends on the boundary, and a middle word joins the ends facing it. -/
theorem insideEnd_of_free : ∀ (r : Recipe), r.addresses.Nodup → r.Typed ws → ∀ e : (ℕ × ℕ) × Bool,
    e.1 ∈ positions ws r → joinPartner ws listOne tsrc r e = none → e ∉ srcEnds ws r → e ∉ tgtEnds ws r →
    ∃ c ∈ recipeTriples r, InsideEnd c e
  | .coupon l s t, _, _, ⟨x, b⟩, hpos, _, hs, ht => by
      refine ⟨(l, s, t), by simp [recipeTriples], ?_⟩
      simp only [positions, addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at hpos
      rcases hpos with hp | hp
      · cases b
        · exact (hs (List.mem_map.mpr ⟨x, hp, rfl⟩)).elim
        · exact Or.inr ⟨((mem_posWord ws).mp hp).1, rfl⟩
      · cases b
        · exact Or.inl ⟨((mem_posWord ws).mp hp).1, rfl⟩
        · exact (ht (List.mem_map.mpr ⟨(x, false), List.mem_map.mpr ⟨x, hp, rfl⟩, rfl⟩)).elim
  | .identity w, _, _, ⟨x, b⟩, hpos, _, hs, ht => by
      simp only [positions, addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hpos
      cases b
      · exact (hs (List.mem_map.mpr ⟨x, hpos, rfl⟩)).elim
      · exact (ht (List.mem_map.mpr ⟨(x, false), List.mem_map.mpr ⟨x, hpos, rfl⟩, rfl⟩)).elim
  | .cup w, _, _, ⟨x, b⟩, hpos, _, _, ht => by
      simp only [positions, addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hpos
      exfalso
      apply ht
      cases b
      · exact List.mem_map.mpr ⟨(x, true), List.mem_append_right _ (List.mem_reverse.mpr
          (List.mem_map.mpr ⟨x, hpos, rfl⟩)), rfl⟩
      · exact List.mem_map.mpr ⟨(x, false), List.mem_append_left _ (List.mem_map.mpr ⟨x, hpos, rfl⟩), rfl⟩
  | .cap w, _, _, ⟨x, b⟩, hpos, _, hs, _ => by
      simp only [positions, addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hpos
      exfalso
      apply hs
      cases b
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨x, hpos, rfl⟩)
      · exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨x, hpos, rfl⟩))
  | .comp f g, hnd, hTy, e, hpos, hfree, hs, ht => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      have hlen : (tgtEnds ws f).length = (srcEnds ws g).length := by
        have h := congrArg List.length hTy.2.2
        rw [tgt_eq ws f, src_eq ws g, List.length_map, List.length_map] at h
        simpa [tgtEnds, srcEnds] using h
      rw [joinPartner_comp] at hfree
      cases hjf : joinPartner ws listOne tsrc f e with
      | some _ => rw [hjf] at hfree; simp at hfree
      | none =>
        rw [hjf, Option.orElse_none] at hfree
        cases hjg : joinPartner ws listOne tsrc g e with
        | some _ => rw [hjg] at hfree; simp at hfree
        | none =>
          rw [hjg, Option.orElse_none] at hfree
          have hpos' : e.1 ∈ positions ws f ∨ e.1 ∈ positions ws g := by
            simpa [positions, addresses, List.flatMap_append] using hpos
          rcases hpos' with hp | hp
          · have hnt : e ∉ tgtEnds ws f := by
              intro htf
              simp only [htf, ↓reduceIte] at hfree
              have hlt : (tgtEnds ws f).idxOf e < (srcEnds ws g).length := by
                rw [← hlen]
                exact List.idxOf_lt_length_of_mem htf
              rw [List.getElem?_eq_getElem hlt] at hfree
              exact Option.some_ne_none _ hfree
            obtain ⟨c, hc, hin⟩ := insideEnd_of_free f hf hTy.1 e hp hjf hs hnt
            exact ⟨c, List.mem_append_left _ hc, hin⟩
          · have hns : e ∉ srcEnds ws g := by
              intro hsg
              have hntf : e ∉ tgtEnds ws f := fun htf =>
                disjoint_positions_append ws hnd (mem_positions_of_tgtEnds ws htf) hp
              simp only [hntf, hsg, ↓reduceIte] at hfree
              have hlt : (srcEnds ws g).idxOf e < (tgtEnds ws f).length := by
                rw [hlen]
                exact List.idxOf_lt_length_of_mem hsg
              rw [List.getElem?_eq_getElem hlt] at hfree
              exact Option.some_ne_none _ hfree
            obtain ⟨c, hc, hin⟩ := insideEnd_of_free g hg hTy.2.1 e hp hjg hns ht
            exact ⟨c, List.mem_append_right _ hc, hin⟩
  | .tensor f g, hnd, hTy, e, hpos, hfree, hs, ht => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rw [joinPartner_tensor] at hfree
      cases hjf : joinPartner ws listOne tsrc f e with
      | some _ => rw [hjf] at hfree; simp at hfree
      | none =>
        rw [hjf, Option.orElse_none] at hfree
        have hpos' : e.1 ∈ positions ws f ∨ e.1 ∈ positions ws g := by
          simpa [positions, addresses, List.flatMap_append] using hpos
        have hs' : e ∉ srcEnds ws f ∧ e ∉ srcEnds ws g := by
          simpa [srcEnds, srcPos, not_or] using hs
        have ht' : e ∉ tgtEnds ws f ∧ e ∉ tgtEnds ws g := by
          simpa [tgtEnds, tgtPos, not_or] using ht
        rcases hpos' with hp | hp
        · obtain ⟨c, hc, hin⟩ := insideEnd_of_free f hf hTy.1 e hp hjf hs'.1 ht'.1
          exact ⟨c, List.mem_append_left _ hc, hin⟩
        · obtain ⟨c, hc, hin⟩ := insideEnd_of_free g hg hTy.2 e hp hfree hs'.2 ht'.2
          exact ⟨c, List.mem_append_right _ hc, hin⟩

variable {rail : Letter → Bool} {tl : ℕ} {lab : ℕ → List LabelSeg}

/-- **A free end at which a strand off the rails enters its letter, off the target, is a start**
(Lemmas 14.23, 14.34 and 14.37): the output of an occurrence, the new current or the current
argument of a transport, when the outputs
without a partner of the tables of list `1` are new currents or rails (`hout`), their inputs without a partner are
current arguments, inputs of closures or rails (`hin`), the occurrences read the empty word (`hocc`), the strands from
the places of the target at which they leave are anchored (`hIA`) and the strands meeting no place start at their
preferred end (`hOS`). -/
theorem anchorEnd_of_freeEnd {r : Recipe} (hnd : r.addresses.Nodup) (hT : r.TablesOnce ws listOne tsrc)
    (hTy : r.Typed ws) (hL : r.LabelTyped lab ws listOne tsrc) (hC : TablesContinue ws listOne tsrc r)
    (hrailD : ∀ a, rail (dualLetter a) = rail a) (hsrc : srcEnds ws r = [])
    (hocc : ∀ c ∈ recipeTriples r, listOne c.1 = false → ws.word c.2.1 = [])
    (hout : ∀ c ∈ recipeTriples r, listOne c.1 = true → ∀ j < (ws.word c.2.2).length,
      joinPartner ws listOne tsrc (.coupon c.1 c.2.1 c.2.2) ((c.2.2, j), false) = none →
      (c.1 = tl ∧ j = 0) ∨ rail (letterOf ws (c.2.2, j)) = true)
    (hin : ∀ c ∈ recipeTriples r, listOne c.1 = true → ∀ i < (ws.word c.2.1).length,
      joinPartner ws listOne tsrc (.coupon c.1 c.2.1 c.2.2) ((c.2.1, i), true) = none →
      (c.1 = tl ∧ i + 1 = (ws.word c.2.1).length) ∨
        (c.1 ≠ tl ∧ (∀ n m j, tsrc c.1 n m j = none) ∧ ∃ N, ws.word c.2.1 = [(N, true)]) ∨
        rail (letterOf ws (c.2.1, i)) = true)
    (htl : ∀ c ∈ recipeTriples r, c.1 = tl →
      listOne c.1 = true ∧ ∀ n m j, tsrc c.1 n m j = if j = 0 then none else some (j - 1))
    (hIA : InputsAnchored ws listOne tsrc rail tl lab r) (hOS : OutStarts ws listOne tsrc lab r)
    {s : (ℕ × ℕ) × Bool} (hs : FreeEnd ws listOne tsrc lab r s) (hoff : rail (letterOf ws s.1) = false) :
    AnchorEnd ws listOne tl r s := by
  obtain ⟨hpos, hfree, hnt, hent⟩ := hs
  have hns : s ∉ srcEnds ws r := by rw [hsrc]; simp
  obtain ⟨c, hc, hinside⟩ := insideEnd_of_free r hnd hTy s hpos hfree hns hnt
  have hjc : joinPartner ws listOne tsrc (.coupon c.1 c.2.1 c.2.2) s = none := by
    rw [← joinPartner_insideEnd ws listOne tsrc r hnd c hc s hinside]
    exact hfree
  have hlt : s.1.2 < (ws.word s.1.1).length := by
    obtain ⟨a, -, hxa⟩ := List.mem_flatMap.mp hpos
    obtain ⟨h1, h2⟩ := (mem_posWord ws).mp hxa
    rw [h1]
    exact h2
  obtain ⟨⟨y1, i⟩, b⟩ := s
  rcases hinside with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- an output end inside its coupon
    simp only at h1 h2 hlt
    subst h1 h2
    cases hl : listOne c.1
    · exact Or.inl ⟨c, hc, hl, rfl, hlt, rfl⟩
    · rcases hout c hc hl i hlt hjc with ⟨h0, hi0⟩ | hr
      · subst hi0
        exact Or.inr (Or.inl ⟨c, hc, h0, rfl, rfl, hlt, rfl⟩)
      · exact (Bool.false_ne_true (hoff.symm.trans hr)).elim
  · -- an input end inside its coupon
    simp only at h1 h2 hlt
    subst h1 h2
    cases hl : listOne c.1
    · rw [hocc c hc hl] at hlt
      exact absurd hlt (Nat.not_lt_zero _)
    rcases hin c hc hl i hlt hjc with ⟨h0, hlast⟩ | ⟨hne, hnone, N, hN⟩ | hr
    · exact Or.inr (Or.inr ⟨c, hc, h0, rfl, hlast, rfl⟩)
    · exfalso
      -- the input of a closure: its letter is `Nᵛ` at its only place
      have hi0 : i = 0 := by rw [hN] at hlt; simpa using hlt
      subst hi0
      have hletS : letterOf ws (c.2.1, 0) = (N, true) := by simp [letterOf, hN]
      -- no other coupon reads the source of the closure
      have hnotArg : ∀ c' ∈ recipeTriples r, c'.2.1 = c.2.1 → c'.1 ≠ tl ∧ ∀ n m, tsrc c'.1 n m 1 = none := by
        intro c' hc' he
        obtain rfl := recipeTriples_eq_of_src r hnd c' hc' c hc he
        exact ⟨hne, fun n m => hnone n m 1⟩
      have hnArgS : ¬ ArgEnd ws listOne tsrc r ((c.2.1, 0), true) := by
        rintro ⟨c', hc', -, hsh, he, -, -⟩
        have := (hnotArg c' hc' he.symm).2 0 0
        rw [hsh 0 0 1] at this
        simp at this
      have hnOutS : ¬ OutEnd r ((c.2.1, 0), true) := by
        rintro ⟨c', -, -, h⟩
        simp at h
      -- the other end of the strand leaves its letter
      obtain ⟨e₁, hne₁, hfree₁, hlink₁, hout₁, -⟩ := otherEnd_out hnd hT hTy hL hC hfree hpos
      have hout₁' : endOut lab e₁ = true := by rw [hout₁, hent]; rfl
      have hoffL := offRails_of_letter (rail := rail) hL hTy hC hrailD (e := ((c.2.1, 0), true)) hoff
      have hpos₁ : e₁.1 ∈ positions ws r := mem_positions_of_endLinked hlink₁ hpos
      by_cases ht₁ : e₁ ∈ tgtEnds ws r
      · -- a strand leaving at a place of the target is anchored: the input of the closure would be a start
        have hnocut : ∀ e'', EndLinked ws listOne tsrc r e₁ e'' → ¬ ownerCut ws listOne tsrc rail r e''.1 :=
          fun e'' h => not_ownerCut_of_free hfree hoffL (Relation.EqvGen.trans _ _ _ hlink₁ h)
        have hCF : CutFree ws listOne tsrc (ownerCut ws listOne tsrc rail r) r ((c.2.1, 0), true) :=
          Or.inl (by simpa [cutPartner] using hfree)
        have hCL : CutLinked ws listOne tsrc (ownerCut ws listOne tsrc rail r) r e₁ ((c.2.1, 0), true) :=
          cutLinked_of_endLinked hnocut (Relation.EqvGen.symm _ _ hlink₁)
        rcases hIA e₁ (Or.inr ⟨ht₁, hout₁'⟩) (hoffL e₁ hlink₁) _ hCF hCL hne₁.symm with
          (⟨c', -, -, -, -, h⟩ | ⟨c', -, -, -, -, -, h⟩ | ⟨c', hc', h0, he, -, -⟩) | ⟨h, -⟩
        · simp at h
        · simp at h
        · exact (hnotArg c' hc' he.symm).1 h0
        · exact hnt h
      · -- a strand meeting no place starts at its preferred end
        have hns₁ : e₁ ∉ srcEnds ws r := by rw [hsrc]; simp
        have hpref := hOS.1 _ e₁ hne₁.symm hfree hfree₁ hpos hlink₁ hns hnt hns₁ ht₁ hent
        have hnOut₁ : ¬ OutEnd r e₁ := by
          rcases hpref with ⟨h, -⟩ | ⟨hiff, -⟩
          · exact absurd h hnOutS
          · exact fun h => hnOutS (hiff.mpr h)
        have hnArg₁ : ¬ ArgEnd ws listOne tsrc r e₁ := by
          rcases hpref with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨hiff, -⟩⟩
          · exact absurd h hnOutS
          · exact absurd h hnArgS
          · exact fun h => hnArgS (hiff.mpr h)
        -- the other end is the input of a closure too
        obtain ⟨c₁, hc₁, hin₁⟩ := insideEnd_of_free r hnd hTy e₁ hpos₁ hfree₁ hns₁ ht₁
        have hjc₁ : joinPartner ws listOne tsrc (.coupon c₁.1 c₁.2.1 c₁.2.2) e₁ = none := by
          rw [← joinPartner_insideEnd ws listOne tsrc r hnd c₁ hc₁ e₁ hin₁]
          exact hfree₁
        have hlt₁ : e₁.1.2 < (ws.word e₁.1.1).length := by
          obtain ⟨a, -, hxa⟩ := List.mem_flatMap.mp hpos₁
          obtain ⟨h1, h2⟩ := (mem_posWord ws).mp hxa
          rw [h1]
          exact h2
        obtain ⟨⟨z1, k⟩, b₁⟩ := e₁
        rcases hin₁ with ⟨g1, g2⟩ | ⟨g1, g2⟩
        · simp only at g1 g2
          exact hnOut₁ ⟨c₁, hc₁, g1, g2⟩
        simp only at g1 g2 hlt₁
        subst g1 g2
        cases hl₁ : listOne c₁.1
        · rw [hocc c₁ hc₁ hl₁] at hlt₁
          exact absurd hlt₁ (Nat.not_lt_zero _)
        rcases hin c₁ hc₁ hl₁ k hlt₁ hjc₁ with ⟨h0, hlast⟩ | ⟨-, -, N₁, hN₁⟩ | hr
        · exact hnArg₁ ⟨c₁, hc₁, hl₁, (htl c₁ hc₁ h0).2, rfl, hlast, rfl⟩
        · have hk0 : k = 0 := by rw [hN₁] at hlt₁; simpa using hlt₁
          subst hk0
          have hletE : letterOf ws (c₁.2.1, 0) = (N₁, true) := by simp [letterOf, hN₁]
          obtain ⟨φ, hlabφ, hletφ⟩ := labLetter_of_linked ws listOne tsrc lab hL hTy hC (linked_of_endLinked hlink₁)
          rw [hletS, hletE] at hletφ
          cases φ
          · simp only [LabelSeg.flip, Bool.false_eq_true, ↓reduceIte] at hlabφ
            simp only [endOut] at hent hout₁'
            rw [hlabφ] at hent
            rw [hent] at hout₁'
            exact Bool.false_ne_true hout₁'
          · simp [letterFlip, dualLetter] at hletφ
        · exact Bool.false_ne_true ((hoffL _ hlink₁).symm.trans hr)
    · exact (Bool.false_ne_true (hoff.symm.trans hr)).elim

end Expr

end SymPlGH.Record.Direct
