module

public import SymPlGH.Even.Direct.FreeEnds
public import SymPlGH.Even.Direct.Route.RouteOwnerTables

/-!
# The free legs of the route lie in a bounded window of a coupon

Lemmas 14.23 and 14.34. At a shaped
state an input of a table of list `1` of an owner read by no output of the table is the current argument of a
transport, the input at the first place of the closure of a chart, or lies on the rails (`input_none_of_shaped`): a
transport reads every input but its last, an enlarged leaf every input between its two strand letters, and the other
tables read strand letters. With the outputs (`routeOwnerTables_joinPartner_none`), the occurrences at the words of the
signature (`CouponFacts.occ`) and the ends of a typed recipe without a partner (`free_classify`), every free leg of an
owner at the route is an end of a letter at a place below a fixed bound of a word of a coupon of its recipe, or the
current argument of a transport (`legWindow`, `legStart_window`). The statement classifies the free ends; it counts no
strand, so the circles, which have no free end, play no part in it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **An input of a coupon of list `1` read by an output has a partner.** -/
theorem joinPartner_coupon_of_read {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {l s t : ℕ} (hl : listOne l = true) {i j : ℕ} (hi : i < (ws.word s).length) (hj : j < (ws.word t).length)
    (hsrc : tsrc l (ws.word s).length (ws.word t).length j = some i)
    (hnone : Expr.joinPartner ws listOne tsrc (.coupon l s t) ((s, i), true) = none) : False := by
  have hne : ¬ (s = t ∧ true = false ∧ i < (ws.word t).length) := fun h => Bool.noConfusion h.2.1
  simp only [Expr.joinPartner, hl, ↓reduceIte, hne, true_and, hi] at hnone
  have hf := Option.map_eq_none_iff.mp hnone
  exact List.find?_eq_none.mp hf j (List.mem_range.mpr hj) (by simp [hsrc])

section Words

variable {L : ExactFieldPresentation} [StarRing L.K] (T : ReplayTable L.K) (types : ℕ → List (Word × Word))
  {tr : Letter → ℕ → ℕ} {rail : Letter → Bool} {stripShape : Bool → Word → Word → Prop} {cur : ℕ → Prop}
  {m : MacroState}

/-- **The units and the splits of the enlarged COPY read strand letters** (Lemma 14.37). -/
theorem coreSource_rail (hrailS : ∀ s b, rail (T.L.strand s, b) = true) {k : CoreKind} {u w : Word}
    (hk : coreShapeAt T types T.islandLabel k (u, w)) (hcu : (∃ b, k = .cu b) ∨ ∃ b, k = .dp b) :
    ∀ a ∈ u, rail a = true := by
  rcases hcu with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · simp only [coreShapeAt, Prod.mk.injEq] at hk
    rw [hk.1]
    intro a ha
    simp only [IslandShape.source, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hrailS s _
  · simp only [coreShapeAt, Prod.mk.injEq] at hk
    rw [hk.1]
    intro a ha
    simp only [IslandShape.source, enlargedLegWord, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact hrailS s _

/-- **An input of a table of list `1` of an owner of a shaped state read by no output** (Lemmas 14.34 and 14.37) is
the current argument of a transport, the input at the first place of the closure of a chart, or lies on the rails. -/
theorem input_none_of_shaped
    (hshaped : m.ListOneShaped T T.transportLabel tr rail stripShape (coreShapeOf T types T.islandLabel) cur)
    (hstrip : ∀ s u v, ¬ stripShape s u v) (hnd : ((coreList T T.islandLabel).map Prod.fst).Nodup)
    (hrailS : ∀ s b, rail (T.L.strand s, b) = true) {listOne : ℕ → Bool}
    {v : MacroVertex} (hv : v ∈ m.1.2.2) {r : Expr} (hr : v.1 = .inr r) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ recipeTriples r) (hL : c.1 ∈ routeCoreListOne T T.transportLabel T.islandLabel)
    (hl : listOne c.1 = true) {i : ℕ} (hi : i < (m.1.1.word c.2.1).length)
    (hnone : Expr.joinPartner m.1.1 listOne (letterSrcAt T.transportLabel (routeCoreOf T T.islandLabel))
      (.coupon c.1 c.2.1 c.2.2) ((c.2.1, i), true) = none) :
    (c.1 = T.transportLabel ∧ i + 1 = (m.1.1.word c.2.1).length) ∨ i = 0 ∨
      rail (Expr.letterOf m.1.1 (c.2.1, i)) = true := by
  by_cases htl : c.1 = T.transportLabel
  · refine Or.inl ⟨htl, ?_⟩
    by_contra hne
    obtain ⟨X, M, -, -, hs, ht⟩ := (hshaped v hv r hr c hc).1 htl
    have hlt : i + 1 < (m.1.1.word c.2.2).length := by
      have h1 : (m.1.1.word c.2.2).length = (m.1.1.word c.2.1).length := by
        rw [hs, ht]
        simp
      omega
    refine joinPartner_coupon_of_read hl hi hlt ?_ hnone
    simp only [letterSrcAt, htl, ↓reduceIte, tableSrcAt, Nat.add_one_ne_zero, Nat.add_sub_cancel]
  · rcases listOne_owner_cases T types hshaped hstrip hnd hv hr hc hL with h | ⟨-, hs0, -⟩ | ⟨k, hrc, hk⟩
    · exact absurd h htl
    · rw [hs0] at hi
      exact absurd hi (Nat.not_lt_zero _)
    · have hmem := letterOf_mem hi
      cases k with
      | cu b => exact Or.inr (Or.inr (coreSource_rail T types hrailS hk (Or.inl ⟨b, rfl⟩) _ hmem))
      | dp b => exact Or.inr (Or.inr (coreSource_rail T types hrailS hk (Or.inr ⟨b, rfl⟩) _ hmem))
      | sl b => exact Or.inr (Or.inr ((stripSource_of_shaped T types hshaped hnd hrailS hv hr hc hrc).2 i hi))
      | cl b ch =>
          obtain ⟨⟨N, hN⟩, -⟩ := hk
          simp only [Prod.mk.injEq] at hN
          rw [hN.1] at hi
          simp only [IslandShape.source, List.length_cons, List.length_nil] at hi
          exact Or.inr (Or.inl (by omega))
      | dl b =>
          obtain ⟨Z, -, hZ⟩ := hk
          simp only [Prod.mk.injEq] at hZ
          rcases Nat.eq_zero_or_pos i with h0 | hpos
          · exact Or.inr (Or.inl h0)
          · have hi' := hi
            rw [hZ.1] at hi'
            simp only [IslandShape.source, List.length_append, List.length_cons, List.length_nil] at hi'
            by_cases hlast : i = Z.length + 1
            · refine Or.inr (Or.inr ?_)
              have hlt : (m.1.1.word c.2.1).getD i (0, false) = (T.L.strand b, false) := by
                rw [hZ.1, hlast]
                simp only [IslandShape.source, List.singleton_append, List.getD_cons_succ]
                rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
                rfl
              unfold Expr.letterOf
              rw [hlt]
              exact hrailS b false
            · exfalso
              have hjt : i - 1 < (m.1.1.word c.2.2).length := by
                rw [hZ.2]
                simp only [IslandShape.target]
                omega
              refine joinPartner_coupon_of_read hl hi hjt ?_ hnone
              rw [letterSrcAt_of_ne_sl (fun s' h => by rw [hrc] at h; cases h)]
              simp only [tableSrcAt, htl, ↓reduceIte, hrc]
              congr 1
              omega

end Words

namespace CutGraph

/-- **The longest word of a coupon of a signature.** -/
def sigWindow {n : ℕ} (S : CouponSignature n) : ℕ :=
  Finset.univ.sup fun k : Fin S.coupons => max (S.input k).length (S.output k).length

/-- The inputs of a coupon are at most the signature window. -/
theorem input_le_sigWindow {n : ℕ} (S : CouponSignature n) (k : Fin S.coupons) :
    (S.input k).length ≤ sigWindow S :=
  (le_max_left _ _).trans (Finset.le_sup (f := fun k : Fin S.coupons => max (S.input k).length (S.output k).length)
    (Finset.mem_univ k))

/-- The outputs of a coupon are at most the signature window. -/
theorem output_le_sigWindow {n : ℕ} (S : CouponSignature n) (k : Fin S.coupons) :
    (S.output k).length ≤ sigWindow S :=
  (le_max_right _ _).trans (Finset.le_sup (f := fun k : Fin S.coupons => max (S.input k).length (S.output k).length)
    (Finset.mem_univ k))

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

local notation "TT" => routeTable X (routeTyping X)
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- **The window of the free legs of the route** (Section 14): the longest word of a coupon of the signature of the
route, and at least one place. -/
def legWindow : ℕ :=
  max 1 (sigWindow ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).signature)

/-- **Every free end off the rails of an owner of the route lies in the window of a coupon** (Lemmas 14.23 and 14.34):
at the respelled terminal state, an end of a letter of an owner recipe off the rails, without a partner through a join
and no end of the target, is an end of a letter at a place below `legWindow` of a word of a coupon of the recipe, or the
current argument of a transport. -/
theorem freeLeg_window {p : MacroState} (hT : TerminalState TT p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    {vi : ℕ} (hvi : vi < (respellState p).1.2.2.length) {r : Expr} (hr : (vertexAt (respellState p) vi).1 = .inr r)
    {x : ℕ × ℕ} {b : Bool} (hx : x ∈ Expr.positions (respellState p).1.1 r)
    (hrail : routeRail X (Expr.letterOf (respellState p).1.1 x) = false)
    (hjoin : Expr.joinPartner (respellState p).1.1 LO TS r (x, b) = none)
    (htgt : (x, b) ∉ Expr.tgtEnds (respellState p).1.1 r) :
    ∃ c ∈ recipeTriples r, ((x.1 = c.2.1 ∨ x.1 = c.2.2) ∧ x.2 < legWindow X) ∨
      (c.1 = (TT).transportLabel ∧ x.1 = c.2.1 ∧ x.2 + 1 = ((respellState p).1.1.word c.2.1).length ∧ b = true) := by
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hF := hB.segs
  have hv := vertexAt_mem (respellState p) hvi
  have hwords := hF.words _ hv r hr
  have hnd := owner_nodup hF hv hr
  have hsrc : Expr.srcEnds (respellState p).1.1 r = [] := by
    have h1 := congrArg List.length hwords.2.1
    unfold Expr.srcEnds
    rw [← List.length_eq_zero_iff, Expr.length_srcPos, Expr.srcLen_eq_length]
    simpa using h1
  rcases Expr.free_classify r hwords.1 hnd (x, b) hx hjoin with hS | hT' | ⟨c, hc, ⟨hpos, hjc⟩⟩
  · rw [hsrc] at hS
    exact absurd hS List.not_mem_nil
  · exact absurd hT' htgt
  · refine ⟨c, hc, ?_⟩
    have hrail_ne : ∀ {w : ℕ}, x.1 = w → routeRail X (Expr.letterOf (respellState p).1.1 (w, x.2)) = true → False := by
      rintro w rfl h
      rw [Prod.mk.eta, hrail] at h
      exact absurd h (by decide)
    by_cases hl1 : LO c.1 = true
    · have hL := of_decide_eq_true hl1
      rcases hpos with ⟨h1, h2, hb⟩ | ⟨h1, h2, hb⟩
      · simp only at h1 h2 hb
        have hxb : (x, b) = ((c.2.2, x.2), false) := by rw [← h1, ← hb]
        have hnone : Expr.joinPartner (respellState p).1.1 LO TS (.coupon c.1 c.2.1 c.2.2) ((c.2.2, x.2), false) =
            none := hxb ▸ hjc
        rcases routeOwnerTables_joinPartner_none X hT typed _ hv r hr c hc hl1 x.2 (h1 ▸ h2) hnone with
          ⟨-, h0⟩ | hrl
        · exact Or.inl ⟨Or.inr h1, by unfold legWindow; omega⟩
        · exact (hrail_ne h1 hrl).elim
      · simp only at h1 h2 hb
        have hxb : (x, b) = ((c.2.1, x.2), true) := by rw [← h1, ← hb]
        have hnone : Expr.joinPartner (respellState p).1.1 LO TS (.coupon c.1 c.2.1 c.2.2) ((c.2.1, x.2), true) =
            none := hxb ▸ hjc
        have typed' := MacroState.routeTyped_respell TT (routeTyping X) hT.wellFormed typed
        rcases input_none_of_shaped TT (routeTypes TT (routeKeyData X (routeTyping X)).couponType
            (routeKeyData X (routeTyping X)).extraTypes) typed'.2.2.2 (fun _ _ _ h => h)
            (routeCoreNodup X (routeTyping X)) (routeRail_strandLetter X) hv hr hc hL hl1 (h1 ▸ h2) hnone with
          ⟨htl, hlast⟩ | h0 | hrl
        · exact Or.inr ⟨htl, h1, hlast, hb⟩
        · exact Or.inl ⟨Or.inl h1, by unfold legWindow; omega⟩
        · exact (hrail_ne h1 hrl).elim
    · have hl0 : LO c.1 = false := by simpa using hl1
      obtain ⟨k, -, hin, hout, -⟩ := hB.coupons.occ _ hv r hr c hc hl0
      have hwin : ∀ w, (w = c.2.1 ∨ w = c.2.2) → ((respellState p).1.1.word w).length ≤ legWindow X := by
        rintro w (rfl | rfl)
        · have := congrArg List.length hin
          rw [List.length_map] at this
          rw [← this]
          exact (input_le_sigWindow _ k).trans (le_max_right _ _)
        · have := congrArg List.length hout
          rw [List.length_map] at this
          rw [← this]
          exact (output_le_sigWindow _ k).trans (le_max_right _ _)
      rcases hpos with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
      · exact Or.inl ⟨Or.inr h1, lt_of_lt_of_le (h1 ▸ h2) (hwin _ (Or.inr rfl))⟩
      · exact Or.inl ⟨Or.inl h1, lt_of_lt_of_le (h1 ▸ h2) (hwin _ (Or.inl rfl))⟩

end Route

end CutGraph

end SymPlGH.Record.Direct
