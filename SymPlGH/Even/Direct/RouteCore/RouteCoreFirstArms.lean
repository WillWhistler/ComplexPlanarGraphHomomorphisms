module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreOutLines

/-!
# The first arms of the composites entered by the walk of an island core

Lemma 14.37 (the enlarged recursion; a local map and a word subdivision are a
local coupon followed by a node), read in the labelled frame of Section 14.

A composite met by the walk of an island core (`CoreOutAtL`) off the leaves is a local coupon or a word subdivision
followed by a node of the enlarged form, so its first arm is a table entry off the leaf labels (`coreOutAtL_first`).
Hence the first arm of every composite entered by the walk from the enlarged root is a table entry off the leaf labels
(`coreReached_first`, the premise `hfirst` of `coreReached_outAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

section Walk

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram} {P : Fin n → Prop}
  {closeL localL stripL leafL : ℕ → Bool} {Zs : List Word}

/-- **The first arm of a composite met by the walk of a core off the leaves is a table entry off the leaf labels.** -/
theorem coreOutAtL_first (hdisjL : ∀ l, leafL l = true → localL l = false ∧ stripL l = false) {f g : CExpr S}
    (hi : isLeafC leafL (.comp f g) = false) (h : CoreOutAtL X ws P closeL localL stripL leafL Zs (.comp f g)) :
    ∃ l s t, f = .table l s t ∧ leafL l = false := by
  obtain ⟨-, h⟩ := h
  rcases h with ⟨hc, -, -⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, he, -⟩ | ⟨_, he, -⟩ | ⟨_, _, _, he, -⟩
  · cases hc with
    | @node l s t _ hl _ =>
        refine ⟨l, s, t, rfl, ?_⟩
        cases hL : leafL l
        · rfl
        · rw [(hdisjL l hL).1] at hl
          exact absurd hl Bool.false_ne_true
    | @strip l s t _ _ _ hl _ =>
        refine ⟨l, s, t, rfl, ?_⟩
        cases hL : leafL l
        · rfl
        · rw [(hdisjL l hL).2] at hl
          exact absurd hl Bool.false_ne_true
    | decLeaf hl => simp [isLeafC, decoderExpr, hl] at hi
  all_goals cases he

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {carries : Fin S.coupons → Bool}

/-- **The first arm of every composite entered by the walk of an island core is a table entry off the leaf labels**
(Lemma 14.37), from the enlarged root with an expansion, whose leaves read words of `Zs` and which has the outer
words of its word subdivisions (`coreOutAtL_reached`, `coreOutAtL_first`). -/
theorem coreReached_first (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hdisjL : ∀ l, leafL l = true → localL l = false ∧ stripL l = false)
    (hstrip : StripOuterLetters X Wk.ws P stripL) {v : CoreVisit.Of Wk} {cl U : CExpr S}
    (hU : EnlargedC localL stripL leafL U) (hUE : ∃ E ps, CExpr.expandVars X Wk.ws U = some (E, ps))
    (hL : LeafNodesAt leafL Zs Wk.ws U) (hp : ProbeWords Wk.ws (isLocalC closeL localL) (isStripC stripL) U) :
    ∀ w f g, CoreReached Wk leafL carries (CoreVisit.armCR Wk v cl U) w → w.row.node = .comp f g →
      isLeafC leafL (.comp f g) = false → ∃ l s t, f = .table l s t ∧ leafL l = false := by
  intro w f g hw hn hi
  have h := coreOutAtL_reached (Zs := Zs) hdisj hdisjL hstrip hU hUE hL hp hw
  rw [hn] at h
  exact coreOutAtL_first hdisjL hi h

end Walk

end SymPlGH.Record.Direct
