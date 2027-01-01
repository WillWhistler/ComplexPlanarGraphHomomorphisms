module

public import SymPlGH.Even.Direct.Cut.CutGraphBaseTurns

/-!
# Every oracle value of an owner reads its items

Lemmas 14.22, 14.23 and 14.34.

By induction on the recipe of an owner, the oracle values of its word nodes (`passTurns`) read the items of their word
nodes (`passReads`) off the values, key by key (`turnsRead`), when the members arriving at the recipe are the values of
its source ends brought back by the multipliers (`FlowIn`), the letters and the values of its words are those of the
values (`WordVals`), and its strips and transports have their shapes (`TableVals`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Turns

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G) (w : CEnd → CutValG G) (v : MacroVertex)
  (mem : ℕ × Bool × Bool × ℕ → AccTerm) (cw cv : ℕ → List AccTerm) (val : (ℕ × ℕ) × Bool → AccTerm)
  (leaf' fr' : ℕ → G) (addrs : List ℕ) (trips : List (ℕ × ℕ × ℕ))

/-- **The oracle value of a table reads its items** (Lemma 14.22): a transport its first target letter, a strip its far
word and then the dual of the far word, a leaf every target letter at its four slots, another table its literal
readers. -/
theorem turnsRead_coupon (hW : WordVals Dd p w val leaf' fr' addrs)
    (hT : TableVals NT Dd transportLabel coreOf p mem leaf' fr' trips) {l s t offW offV : ℕ} {ms : List AccTerm}
    (hC : CreatorsAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem cw cv (.coupon l s t) offW offV)
    (hF : FlowLaws NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem p.1.1 val (.coupon l s t) offV)
    (ha : ∀ a ∈ (Expr.coupon l s t).addresses, a ∈ addrs) (hc : (l, s, t) ∈ trips) :
    List.Forall₂ (TurnRead Dd p leaf w leaf' fr')
      (passTurns NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv
        (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p v) rail
        (.coupon l s t) offW offV ms)
      (passReads X NT Dd hpos transportLabel coreOf rail p (.coupon l s t) offW) := by
  simp only [passTurns, passReads]
  by_cases hL : NT.listOne l = true
  swap
  · simp only [hL, Bool.false_eq_true, ↓reduceIte]
    exact .nil
  simp only [hL, ↓reduceIte]
  have hta : t ∈ addrs := ha t (by simp [Expr.addresses])
  -- the members of the creator are those of the target segments, at the word node of the table
  have hcw : cw (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)) =
      (Dd.segsAt p (Dd.raOf p t)).map mem := by
    have hn := one_le_wordCount_tableExpr (NT := NT) (ws := Dd.words p) (l := l) (s := Dd.raOf p s)
      (t := Dd.raOf p t)
    have hw : wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (.coupon l s t)) =
        inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) +
          wordCount (tableExpr NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)) :=
      wordCount_couponExpr_listOne hL
    have e := hC.1 (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)) (by omega) (by omega)
    simpa [cwAt, hL] using e
  -- the members of the target segments are the values of the target ends
  have hmt : ∀ k (hk : k < (Dd.segsAt p (Dd.raOf p t)).length),
      (mem (Dd.segsAt p (Dd.raOf p t))[k]).eval leaf' fr' = (w (.own (t, k) true)).2.2 := by
    intro k hk
    have := hF.2 k hk _ leaf' fr'
    rw [List.getD_eq_getElem _ _ hk] at this
    rw [this, hW.vals t hta k hk true]
  by_cases htl : l = transportLabel
  · -- a transport reads its first target letter
    rw [routeTabVOf_transport hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf _ p v htl]
    simp only [htl, ↓reduceIte, Option.map_some, Option.toList_some]
    obtain ⟨ν, rest, hνr⟩ : ∃ ν rest, Dd.segsAt p (Dd.raOf p t) = ν :: rest := by
      cases h : Dd.segsAt p (Dd.raOf p t) with
      | nil => exact absurd h (hT.transports _ hc hL htl)
      | cons ν rest => exact ⟨ν, rest, rfl⟩
    refine .cons ⟨rfl, fun dv => ?_⟩ .nil
    have h0 : 0 < (Dd.segsAt p (Dd.raOf p t)).length := by rw [hνr]; simp
    have hd := slots_segSel_word (R := R) (Dd.prog p) dv leaf w (AccTerm.eval leaf' fr') t true (l := [ν])
      (ms := [mem ν]) rfl (fun j h => by
        have hj : j = 0 := by simpa using h
        subst hj
        have := hW.letters t hta 0 h0 true
        simpa [hνr] using this)
      (fun j h => by
        have hj : j = 0 := by simpa using h
        subst hj
        have := hmt 0 h0
        simpa [hνr] using this)
    rw [htl] at hcw
    rw [hcw, hνr]
    simpa [wordItems] using hd
  · simp only [htl, ↓reduceIte]
    rcases hk : coreOf l with _ | k
    · -- a table read by its literal readers
      simp only [routeTabVOf, htl, ↓reduceIte, hk]
      cases X.table l (portWordAt (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p s, false))
          (portWordAt (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p t, false)) with
      | none => exact .nil
      | some e =>
          refine .cons ⟨rfl, fun dv => ?_⟩ .nil
          simp only [DecoSel.slots, DecoSel.map, readSlot, List.flatMap_map]; exact List.map_eq_flatMap
    · cases k with
      | sl b =>
          -- a strip reads its far word, then the dual of the far word
          obtain ⟨hlen2, hmir⟩ := hT.strips _ hc hL htl ⟨b, hk⟩
          dsimp only at hlen2 hmir
          set n := ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2 with hn
          simp only [routeTabVOf, htl, ↓reduceIte, hk, stripLetterVal, Option.map_some, Option.toList_some]
          refine .cons ⟨rfl, fun dv => ?_⟩ .nil
          rw [← hn, hcw, slots_map_cat]
          have hnl : n ≤ (Dd.segsAt p (Dd.raOf p t)).length := by omega
          have hlt : ((Dd.segsAt p (Dd.raOf p t)).take n).length = n := by simp; omega
          have h1 := slots_segSel_word (R := R) (Dd.prog p) dv leaf w (AccTerm.eval leaf' fr') t true
            (l := (Dd.segsAt p (Dd.raOf p t)).take n) (ms := ((Dd.segsAt p (Dd.raOf p t)).map mem).take n)
            (by simp)
            (fun j h => by
              rw [hlt] at h
              rw [List.getElem_take]
              exact hW.letters t hta j (by omega) true)
            (fun j h => by
              simp only [List.length_take, List.length_map] at h
              rw [List.getElem_take, List.getElem_map]
              exact hmt j (by omega))
          have h2 := slots_segSel_dualWord (R := R) (Dd.prog p) dv leaf w (AccTerm.eval leaf' fr') t true
            (l := (Dd.segsAt p (Dd.raOf p t)).take n)
            (ms := ((Dd.segsAt p (Dd.raOf p t)).map mem).drop (n + (Dd.segsAt p (Dd.raOf p s)).length))
            (by simp; omega)
            (fun j h => by
              rw [hlt] at h
              rw [List.getElem_take]
              exact hW.letters t hta j (by omega) true)
            (fun k h => by
              simp only [List.length_drop, List.length_map] at h
              rw [List.getElem_drop, List.getElem_map, hlt]
              have hm := hmir k (by omega)
              rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hm
              rw [hm]
              exact hmt _ (by omega))
          rw [hlt] at h1 h2
          rw [h1, h2, List.flatMap_append]
      | dl b =>
          -- a leaf reads every target letter at its four slots
          simp only [routeTabVOf, htl, ↓reduceIte, hk, Option.map_some, Option.toList_some]
          refine .cons ⟨rfl, fun dv => ?_⟩ .nil
          rw [hcw]
          have hd := slots_leafTableVal (R := R) (Dd.prog p) dv leaf w (AccTerm.eval leaf' fr') t true 0
            (Dd.segsAt p (Dd.raOf p t)) ((Dd.segsAt p (Dd.raOf p t)).map mem) (by simp)
            (fun j h => by rw [Nat.zero_add]; exact hW.letters t hta j h true)
            (fun j h => by
              rw [Nat.zero_add, List.getElem_map]
              exact hmt j (by simpa using h))
          rw [hd, leafItems, List.range'_eq_map_range, List.flatMap_map]
          simp
      | cl b ch =>
          simp only [routeTabVOf, htl, ↓reduceIte, hk]
          cases X.table l (portWordAt (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p s, false))
              (portWordAt (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p t, false)) with
          | none => exact .nil
          | some e =>
              refine .cons ⟨rfl, fun dv => ?_⟩ .nil
              simp only [DecoSel.slots, DecoSel.map, readSlot, List.flatMap_map]; exact List.map_eq_flatMap
      | cu b =>
          simp only [routeTabVOf, htl, ↓reduceIte, hk]
          cases X.table l (portWordAt (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p s, false))
              (portWordAt (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p t, false)) with
          | none => exact .nil
          | some e =>
              refine .cons ⟨rfl, fun dv => ?_⟩ .nil
              simp only [DecoSel.slots, DecoSel.map, readSlot, List.flatMap_map]; exact List.map_eq_flatMap
      | dp b =>
          simp only [routeTabVOf, htl, ↓reduceIte, hk]
          cases X.table l (portWordAt (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p s, false))
              (portWordAt (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p t, false)) with
          | none => exact .nil
          | some e =>
              refine .cons ⟨rfl, fun dv => ?_⟩ .nil
              simp only [DecoSel.slots, DecoSel.map, readSlot, List.flatMap_map]; exact List.map_eq_flatMap

/-- **The oracle values of a recipe read the items of its word nodes** (Lemmas 14.22, 14.23 and 14.34), key by key:
the members arriving at every arm are the values of its source ends brought back by the multipliers. -/
theorem turnsRead (hW : WordVals Dd p w val leaf' fr' addrs)
    (hT : TableVals NT Dd transportLabel coreOf p mem leaf' fr' trips) :
    ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), r.Typed p.1.1 →
      (∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length) →
      CreatorsAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem cw cv r offW offV →
      FlowLaws NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem p.1.1 val r offV →
      FlowIn NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p.1.1 val r offV ms →
      (∀ a ∈ r.addresses, a ∈ addrs) → (∀ c ∈ recipeTriples r, c ∈ trips) →
      List.Forall₂ (TurnRead Dd p leaf w leaf' fr')
        (passTurns NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv
          (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p v) rail
          r offW offV ms)
        (passReads X NT Dd hpos transportLabel coreOf rail p r offW)
  | .coupon l s t, _, _, _, _, _, hC, hF, _, ha, hc =>
      turnsRead_coupon X NT Dd hpos transportLabel coreOf rail p leaf w v mem cw cv val leaf' fr' addrs trips hW hT
        hC hF ha (hc _ (by simp [recipeTriples]))
  | .identity _, _, _, _, _, _, _, _, _, _, _ => by simp only [passTurns, passReads]; exact .nil
  | .cup a, offW, offV, ms, _, hlen, hC, hF, _, ha, _ => by
      have haa : a ∈ addrs := ha a (by simp [Expr.addresses])
      have hcw : cw offW = (Dd.segsAt p (Dd.raOf p a)).map mem := by
        have e := hC.1 offW le_rfl (by simp [recipeC, translateRecipeCut, wordCount])
        simpa [cwAt] using e
      simp only [passTurns, passReads]
      refine .cons ⟨rfl, fun dv => ?_⟩ .nil
      rw [hcw, slots_segSel_append (R := R) (Dd.prog p) dv _ _ _ _ _ (by simp)]
      have h1 := slots_segSel_word (R := R) (Dd.prog p) dv leaf w (AccTerm.eval leaf' fr') a true
        (l := Dd.segsAt p (Dd.raOf p a)) (ms := (Dd.segsAt p (Dd.raOf p a)).map mem) (by simp)
        (fun j h => hW.letters a haa j h true)
        (fun j h => by
          simp only [List.length_map] at h
          rw [List.getElem_map]
          have := (hF j h).1 _ leaf' fr'
          rw [List.getD_eq_getElem _ _ h] at this
          rw [this, hW.vals a haa j h true])
      have h2 := slots_segSel_dualWord (R := R) (Dd.prog p) dv leaf w (AccTerm.eval leaf' fr') a false
        (l := Dd.segsAt p (Dd.raOf p a)) (ms := ((Dd.segsAt p (Dd.raOf p a)).map mem).reverse) (by simp)
        (fun j h => hW.letters a haa j h false)
        (fun k h => by
          simp only [List.length_reverse, List.length_map] at h
          rw [List.getElem_reverse, List.getElem_map]
          simp only [List.length_map]
          have hk : (Dd.segsAt p (Dd.raOf p a)).length - 1 - k < (Dd.segsAt p (Dd.raOf p a)).length := by omega
          have := (hF _ hk).2 _ leaf' fr'
          rw [List.getD_eq_getElem _ _ hk] at this
          rw [this, hW.vals a haa _ hk false])
      rw [h1, h2, List.flatMap_append]
  | .cap a, offW, offV, ms, _, hlen, _, _, hin, ha, _ => by
      have haa : a ∈ addrs := ha a (by simp [Expr.addresses])
      have hn : (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length := hlen a (by simp [Expr.addresses])
      simp only [passTurns, passReads]
      by_cases hrw : railWord rail (portWordAt (Dd.words p) (Dd.raOf p a, false)) = true
      · simp only [hrw, ↓reduceIte]
        exact .nil
      simp only [hrw, Bool.false_eq_true, ↓reduceIte]
      refine .cons ⟨rfl, fun dv => ?_⟩ .nil
      obtain ⟨hml, hmv⟩ := hin
      have hml' : ms.length = 2 * (Dd.segsAt p (Dd.raOf p a)).length := by
        simp [Expr.srcPos, Expr.length_posWord] at hml
        omega
      -- the members arriving at the cap are the values of its source ends
      have hsrc : ∀ k (hk : k < ms.length), (ms[k]).eval leaf' fr' =
          (val ((Expr.srcEnds p.1.1 (.cap a)).getD k ((0, 0), false))).eval leaf' fr' := by
        intro k hk
        have := hmv k (by simp [Expr.srcPos, Expr.length_posWord]; omega) _ leaf' fr'
        rw [List.getD_eq_getElem _ _ hk] at this
        rw [this]
        simp [srcMult, AccTerm.eval]
      rw [← List.take_append_drop (Dd.segsAt p (Dd.raOf p a)).length ms,
        slots_segSel_append (R := R) (Dd.prog p) dv _ _ _ _ _ (by simp [dualSegs]; omega)]
      have h1 := slots_segSel_dualWord (R := R) (Dd.prog p) dv leaf w (AccTerm.eval leaf' fr') a true
        (l := Dd.segsAt p (Dd.raOf p a)) (ms := ms.take (Dd.segsAt p (Dd.raOf p a)).length) (by simp; omega)
        (fun j h => hW.letters a haa j h true)
        (fun k h => by
          simp only [List.length_take] at h
          rw [List.getElem_take, hsrc k (by omega), srcEnds_cap_getD p.1.1 (by omega)]
          simp only [show k < (p.1.1.word a).length by omega, ↓reduceIte, hn]
          exact hW.vals a haa _ (by omega) true)
      have h2 := slots_segSel_word (R := R) (Dd.prog p) dv leaf w (AccTerm.eval leaf' fr') a false
        (l := Dd.segsAt p (Dd.raOf p a)) (ms := ms.drop (Dd.segsAt p (Dd.raOf p a)).length) (by simp; omega)
        (fun j h => hW.letters a haa j h false)
        (fun j h => by
          simp only [List.length_drop] at h
          rw [List.getElem_drop, hsrc _ (by omega), srcEnds_cap_getD p.1.1 (by omega)]
          rw [hn]
          simp only [show ¬ ((p.1.1.word a).length + j < (p.1.1.word a).length) by omega,
            ↓reduceIte, Nat.add_sub_cancel_left]
          exact hW.vals a haa j (by omega) false)
      rw [h1, h2, List.flatMap_append]
  | .comp f g, offW, offV, ms, hTy, hlen, hC, hF, hin, ha, hc => by
      obtain ⟨hinf, hing⟩ := flowIn_comp NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) mem cw cv p.1.1 val
        hTy hlen hC hF hin
      obtain ⟨hTf, hTg, -⟩ := hTy
      obtain ⟨hFf, hFg, -⟩ := hF
      obtain ⟨hCf, hCg⟩ := creatorsAt_comp hC
      simp only [passTurns, passReads]
      exact List.rel_append
        (turnsRead hW hT f offW offV ms hTf (fun a h => hlen a (List.mem_append_left _ h)) hCf hFf hinf
          (fun a h => ha a (List.mem_append_left _ h)) (fun c h => hc c (List.mem_append_left _ h)))
        (turnsRead hW hT g _ _ _ hTg (fun a h => hlen a (List.mem_append_right _ h)) hCg hFg hing
          (fun a h => ha a (List.mem_append_right _ h)) (fun c h => hc c (List.mem_append_right _ h)))
  | .tensor f g, offW, offV, ms, hTy, hlen, hC, hF, hin, ha, hc => by
      obtain ⟨hinf, hing⟩ := flowIn_tensor NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p.1.1 val
        hlen hin
      obtain ⟨hTf, hTg⟩ := hTy
      obtain ⟨hFf, hFg⟩ := hF
      obtain ⟨hCf, hCg⟩ := creatorsAt_tensor hC
      simp only [passTurns, passReads]
      exact List.rel_append
        (turnsRead hW hT f offW offV _ hTf (fun a h => hlen a (List.mem_append_left _ h)) hCf hFf hinf
          (fun a h => ha a (List.mem_append_left _ h)) (fun c h => hc c (List.mem_append_left _ h)))
        (turnsRead hW hT g _ _ _ hTg (fun a h => hlen a (List.mem_append_right _ h)) hCg hFg hing
          (fun a h => ha a (List.mem_append_right _ h)) (fun c h => hc c (List.mem_append_right _ h)))

end Turns

end CutGraph

end SymPlGH.Record.Direct
