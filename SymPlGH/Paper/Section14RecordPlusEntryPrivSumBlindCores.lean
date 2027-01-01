module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootIslandPorts
public import SymPlGH.Evaluation.Odd.Record.StrandSumBlind

/-!
# The island cores and the leaves outside them are blind to the summed letters (Section 14.10)

With no coupon carrying positions and every table counted among the strips, an expression is blind to the summed
letters (`CExpr.SumBlindC`) when its readers, its reader layers and its caps reading slots read letters off the summed
ones and the leg of every decoder read beside the identity of its leg is summed.

* The enlarged recursion of a tree is blind to the summed letters (`sumBlindC_islandBody`) when its decoders read from
  words off the summed letters, their legs are summed, the cap of the dual strand reads no slot, and its written
  words are off the summed letters: the reader layer of a decoder on its output but the last letter reads, by the
  typing of the enlarged leaf, the written word of its leaf.
* An expression whose leaves outside its island cores and whose island cores are blind to the summed letters, with
  no closure coupon outside the cores and every occurrence outside the cores read by one reader layer, is blind to
  them (`sumBlindC_of_leavesOut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature} {ws : WordProgram}

/-! ## The words of an expansion -/

/-- **A composite expands to the composite of the expansions of its arms**, the source of the second the target of the
first. -/
theorem expandVars_comp_words {f g : CExpr R.signature} {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.comp f g) = some (E, ps)) :
    ∃ (Ef : Σ u v, OExpr R.signature u v) (pf : List ℕ) (Eg : Σ u v, OExpr R.signature u v) (pg : List ℕ),
      CExpr.expandVars X ws f = some (Ef, pf) ∧ CExpr.expandVars X ws g = some (Eg, pg) ∧ Eg.1 = Ef.2.1 ∧
        E.1 = Ef.1 ∧ E.2.1 = Eg.2.1 := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u v0 e pf v w e' pg hf hg
    split_ifs at h with hv
    simp only [Option.some.injEq] at h
    cases h
    exact ⟨⟨u, v0, e⟩, pf, ⟨v, w, e'⟩, pg, hf, hg, hv, rfl, rfl⟩
  · cases h

/-- **A tensor product expands to the tensor product of the expansions of its arms.** -/
theorem expandVars_tensor_words {f g : CExpr R.signature} {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.tensor f g) = some (E, ps)) :
    ∃ (Ef : Σ u v, OExpr R.signature u v) (pf : List ℕ) (Eg : Σ u v, OExpr R.signature u v) (pg : List ℕ),
      CExpr.expandVars X ws f = some (Ef, pf) ∧ CExpr.expandVars X ws g = some (Eg, pg) ∧
        E.1 = Ef.1 ++ Eg.1 ∧ E.2.1 = Ef.2.1 ++ Eg.2.1 := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u v e pf u' v' e' pg hf hg
    simp only [Option.some.injEq] at h
    cases h
    exact ⟨⟨u, v, e⟩, pf, ⟨u', v', e'⟩, pg, hf, hg, rfl, rfl⟩
  · cases h

theorem expandVars_identity_words {p : ℕ × Bool} {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.identity p) = some (E, ps)) :
    E.1 = (portWordAt ws p).map X.letterOf ∧ E.2.1 = (portWordAt ws p).map X.letterOf := by
  simp only [CExpr.expandVars, Option.some.injEq] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem expandVars_select_words {ls : List (Fin R.letters)} {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.select ls) = some (E, ps)) : E.1 = ls ∧ E.2.1 = ls := by
  simp only [CExpr.expandVars, Option.some.injEq] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem expandVars_occ_words {k : Fin R.signature.coupons} {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.occ k) = some (E, ps)) :
    E.1 = R.signature.input k ∧ E.2.1 = R.signature.output k := by
  simp only [CExpr.expandVars, Option.some.injEq] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem expandVars_cap_words {q : ℕ × Bool} {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.cap q) = some (E, ps)) :
    E.1 = (WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf := by
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e, -, rfl, -⟩ := h
  rfl

/-! ## The enlarged recursion of a tree -/

variable {carries : Fin R.signature.coupons → Bool} {sm : Fin R.letters → Bool}

/-- A table is blind to the summed letters when every table counts as a strip. -/
theorem sumBlindC_table_allStrips (l : ℕ) (s t : ℕ × Bool) :
    CExpr.SumBlindC X ws carries (fun _ => true) sm (.table l s t) :=
  fun h => absurd h (by simp)

/-- **The enlarged recursion of a tree is blind to the summed letters**, every table counting as a
strip, at every expansion: its decoders read from words off the summed letters (`hdec`) and pass their legs on summed
letters (`hleg`), the cap of the dual strand reads no slot (`hcap`), the strand is as long as the dual strand and the
empty word together (`hlen`), and its written words are off the summed letters. -/
theorem sumBlindC_islandBody (good₀ : Fin R.letters → Prop) (hgood : ∀ a, good₀ a → sm a = false)
    (I : IslandPorts R.signature)
    (hdec : ∀ l d, I.dec l = some d → ∀ a ∈ R.signature.input d, sm a = false)
    (hleg : ∀ a ∈ (portWordAt ws (I.a, false)).map X.letterOf, sm a = true)
    (hcap : ∀ e, X.cap (portWordAt ws I.aV) = some e → readSlots e = [])
    (hlen : (portWordAt ws (I.a, false)).length = (portWordAt ws I.aV).length + (portWordAt ws I.empty).length) :
    ∀ (g : GTree) (k : ℕ) (e : CExpr R.signature), islandTgtWords X ws good₀ I g k → islandBody I g k = some e →
      ∀ (E : Σ u v, OExpr R.signature u v) (ps : List ℕ), CExpr.expandVars X ws e = some (E, ps) →
        CExpr.SumBlindC X ws carries (fun _ => true) sm e
  | .unit, _, _, _, h, _, _, _ => by simp [islandBody] at h
  | .prod a b, k, e, hw, h, E, ps, hE => by
      unfold islandBody at h
      cases ha : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => rw [ha, hb] at h; simp at h
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact sumBlindC_islandBody good₀ hgood I hdec hleg hcap hlen b _ _ hw.2 hb E ps hE
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha, hb] at h
              cases h
              exact sumBlindC_islandBody good₀ hgood I hdec hleg hcap hlen a _ _ hw.1 ha E ps hE
          | some eb =>
              rw [ha, hb] at h
              cases h
              obtain ⟨-, -, Et, pt, -, hEt, -, -, -⟩ := expandVars_comp_words hE
              obtain ⟨Ea, pa, Eb, pb, hEa, hEb, -, -⟩ := expandVars_tensor_words hEt
              exact ⟨sumBlindC_table_allStrips _ _ _,
                ⟨sumBlindC_islandBody good₀ hgood I hdec hleg hcap hlen a _ _ hw.1 ha Ea pa hEa,
                  sumBlindC_islandBody good₀ hgood I hdec hleg hcap hlen b _ _ hw.2 hb Eb pb hEb⟩,
                fun _ _ _ h => by cases h⟩
  | .strip Y c, k, e, hw, h, E, ps, hE => by
      unfold islandBody at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, -, Et, pt, -, hEt, -, -, -⟩ := expandVars_comp_words hE
      obtain ⟨-, -, Et2, pt2, -, hEt2, -, -⟩ := expandVars_tensor_words hEt
      obtain ⟨Ec, pc, -, -, hEc, -, -, -⟩ := expandVars_tensor_words hEt2
      exact ⟨sumBlindC_table_allStrips _ _ _,
        ⟨trivial, ⟨sumBlindC_islandBody good₀ hgood I hdec hleg hcap hlen c _ _ hw.2.2 he' Ec pc hEc, trivial⟩⟩,
        fun _ _ _ h => by cases h⟩
  | .dec l Z, k, e, hw, h, E, ps, hE => by
      unfold islandBody at h
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
      -- the words of the enlarged leaf
      obtain ⟨E1, p1, -, -, hE1, -, -, -, -⟩ := expandVars_comp_words hE
      obtain ⟨-, -, E2, p2, -, hE2, -, -⟩ := expandVars_tensor_words hE1
      obtain ⟨EM, pM, -, -, hEM, -, -, -⟩ := expandVars_tensor_words hE2
      obtain ⟨EL, pL, ER, pR, hEL, hER, hLR, -, -⟩ := expandVars_comp_words hEM
      obtain ⟨ED, pD, EaV, paV, hED, hEaV, -, hLt⟩ := expandVars_tensor_words hEL
      obtain ⟨Ek, pk, EC, pC, hEk, hEC, hRs, -⟩ := expandVars_tensor_words hER
      obtain ⟨Ecap, pcap, Ee, pe, hEcap, hEe, hCs, -⟩ := expandVars_tensor_words hEC
      obtain ⟨-, -, EO, pO, -, hEO, -, -, hDt⟩ := expandVars_comp_words hED
      obtain ⟨-, -, ET, pT, -, hET, -, -, hOt⟩ := expandVars_comp_words hEO
      obtain ⟨Esel, psel, Ea, pa, hEsel, hEa, -, hTt⟩ := expandVars_tensor_words hET
      have hw1 := (expandVars_identity_words hEaV).2
      have hw2 := (expandVars_identity_words hEk).1
      have hw3 := expandVars_cap_words hEcap
      have hw4 := (expandVars_identity_words hEe).1
      have hw5 := (expandVars_select_words hEsel).2
      have hw6 := (expandVars_identity_words hEa).2
      -- the reader layer of the decoder reads the written word of the leaf
      have hsel : ((R.signature.output d).dropLast) =
          (portWordAt ws (I.wp k)).map X.letterOf := by
        have h0 := hLR
        rw [hRs, hw2, hCs, hw3, hw4, hLt, hDt, hOt, hTt, hw5, hw6, hw1] at h0
        have heq : (R.signature.output d).dropLast ++ ((portWordAt ws (I.a, false)).map X.letterOf ++
            (portWordAt ws I.aV).map X.letterOf) =
            (portWordAt ws (I.wp k)).map X.letterOf ++
              ((WordNode.dualWord (portWordAt ws I.aV) ++ portWordAt ws I.aV).map X.letterOf ++
                (portWordAt ws I.empty).map X.letterOf) := by
          rw [← List.append_assoc]
          exact h0.symm
        refine (List.append_inj' heq ?_).1
        simp only [List.length_append, List.length_map, SymPlGH.Record.Direct.length_dualWord, hlen]
        omega
      have hdl : ∀ a ∈ (R.signature.output d).dropLast, sm a = false := by
        intro a ha
        rw [hsel] at ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        exact hgood _ (hw x hx)
      refine ⟨⟨trivial, ⟨⟨⟨⟨hdec l d hd, ⟨trivial, ⟨hdl, trivial⟩, ?_⟩, fun _ _ _ h => by cases h⟩, trivial⟩,
        ⟨trivial, ⟨fun e' he' hne => absurd (hcap e' he') hne, trivial⟩⟩, fun _ _ _ h => by cases h⟩, trivial⟩⟩,
        sumBlindC_table_allStrips _ _ _, fun _ _ _ h => by cases h⟩
      intro k' ls w _ hg
      cases hg
      exact hleg

/-! ## The leaves outside the island cores -/

/-- **An expression is blind to the summed letters**, with no coupon carrying positions and every
table counting as a strip, at every expansion, when its leaves outside its island cores are (`hLf`) and are no
closure coupons (`hLt`), its island cores are at every expansion (`hCore`), and every occurrence outside the cores is
read at its output by one reader layer (`CExpr.OccReadOI`). -/
theorem sumBlindC_of_leavesOut (closeL : ℕ → Bool) (Lf Core : CExpr R.signature → Prop)
    (hLf : ∀ s, Lf s → CExpr.SumBlindC X ws (fun _ => false) (fun _ => true) sm s)
    (hLt : ∀ s l a b, Lf s → s = .table l a b → closeL l = false)
    (hCore : ∀ s, Core s → ∀ (E : Σ u v, OExpr R.signature u v) (ps : List ℕ), CExpr.expandVars X ws s = some (E, ps) →
      CExpr.SumBlindC X ws (fun _ => false) (fun _ => true) sm s) :
    ∀ c : CExpr R.signature, LeavesOut (isIslandC closeL) Lf Core c →
      CExpr.OccReadOI (fun _ => false) (isIslandC closeL) c →
      ∀ (E : Σ u v, OExpr R.signature u v) (ps : List ℕ), CExpr.expandVars X ws c = some (E, ps) →
        CExpr.SumBlindC X ws (fun _ => false) (fun _ => true) sm c
  | .comp f g, hL, hO, E, ps, hE => by
      rcases hL with ⟨-, hC⟩ | ⟨hf, hg⟩
      · exact hCore _ hC E ps hE
      have hi : isIslandC closeL (.comp f g) = false := by
        cases f with
        | table l a b => exact hLt _ l a b hf rfl
        | _ => rfl
      obtain ⟨Ef, pf, Eg, pg, hEf, hEg, -, -, -⟩ := expandVars_comp_words hE
      rcases hO with ⟨hi', -⟩ | hn | ⟨hof, hog⟩
      · rw [hi] at hi'
        exact absurd hi' Bool.false_ne_true
      · obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode hn
        exact ⟨trivial, hLf _ hg, fun _ _ _ _ h => by cases h⟩
      · refine ⟨sumBlindC_of_leavesOut closeL Lf Core hLf hLt hCore f hf hof Ef pf hEf,
          sumBlindC_of_leavesOut closeL Lf Core hLf hLt hCore g hg hog Eg pg hEg, fun k _ _ hk _ => ?_⟩
        subst hk
        exact absurd hof Bool.false_ne_true
  | .tensor f g, hL, hO, E, ps, hE => by
      obtain ⟨Ef, pf, Eg, pg, hEf, hEg, -, -⟩ := expandVars_tensor_words hE
      exact ⟨sumBlindC_of_leavesOut closeL Lf Core hLf hLt hCore f hL.1 hO.1 Ef pf hEf,
        sumBlindC_of_leavesOut closeL Lf Core hLf hLt hCore g hL.2 hO.2 Eg pg hEg⟩
  | .occ _, hL, _, _, _, _ => hLf _ hL
  | .read _, hL, _, _, _, _ => hLf _ hL
  | .select _, hL, _, _, _, _ => hLf _ hL
  | .identity _, hL, _, _, _, _ => hLf _ hL
  | .table _ _ _, hL, _, _, _, _ => hLf _ hL
  | .cup _, hL, _, _, _, _ => hLf _ hL
  | .cap _, hL, _, _, _, _ => hLf _ hL

end SymPlGH.Paper.Section14Record
