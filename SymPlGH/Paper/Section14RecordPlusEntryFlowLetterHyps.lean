module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterChains

/-!
# The facts of the leaves at a compatible reading, and the flow along chains of letters (Section 14.10,
Lemma 14.46; Lemma 14.37)

At a reading compatible at a right lift (`FlowHypsL`) of an expression typed by letters, whose tables have their
values and pass their letters, and whose caps read their slots, the leaves have their facts (`lettersOK_of_hyps`).
Hence a family of chains of letters from the readers of the text variables to the turn coordinates gives the flow of
the turn slots (`flowTurns_of_chains`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Leaves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {occVal : ℕ → Fin d}

theorem diag_all {n tb : ℕ} {t : List (Fin d)}
    (h : ∀ i < n, slotVal t (tb + i) = slotVal t (tb + (n + n - 1 - i))) :
    ∀ i < n + n, slotVal t (tb + i) = slotVal t (tb + (n + n - 1 - i)) := by
  intro i hi
  by_cases h1 : i < n
  · exact h i h1
  · have := h (n + n - 1 - i) (by omega)
    rw [show n + n - 1 - (n + n - 1 - i) = i by omega] at this
    exact this.symm

theorem leafFacts_read (ρ : H) (a : Fin R₀.letters) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.read a) vb tb y
      t σ) :
    LeafFacts T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ (.read a) vb tb y t σ := by
  have V := flowValL_read (tabOrig := fun _ _ _ => []) (tabSteps := fun _ _ _ => []) ρ a vb tb y t σ h
  refine ⟨V.2.1 0 (by simp [outLettersC]) (by simp [outFlowL, FOrig.plain]), ?_⟩
  have hn : nVars (CExpr.read (S := R₀.signature) a) = 1 := rfl
  have hvb : vb < y.length := by have := h.2.1; rw [hn] at this; omega
  have hY : (y.drop vb).take (nVars (CExpr.read (S := R₀.signature) a)) = [y[vb]] := by
    rw [hn, List.drop_eq_getElem_cons hvb]
    rfl
  have hsv : slotVal y vb = (y[vb]).val := by simp [slotVal, List.getElem?_eq_getElem hvb]
  have hc := h.2.2.2.2.2
  rw [hY] at hc
  simp only [LiftedLetters.StrandCompatibleCL, List.head?_cons] at hc
  rw [hsv, ← hc, ← posOf_eq_pos]

theorem leafFacts_select (ρ : H) (ls : List (Fin R₀.letters)) (vb tb : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount)
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.select ls) vb
      tb y t σ) :
    LeafFacts T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ (.select ls) vb tb y t
      σ := by
  have V := flowValL_select (tabOrig := fun _ _ _ => []) (tabSteps := fun _ _ _ => []) ρ ls vb tb y t σ h
  intro j hj
  have e : (outFlowL T code act inProgram outP X ws letterCup (fun _ _ _ => []) ρ (.select ls) vb tb y).getD j FOrig.dflt =
      FOrig.plain (.var (vb + j)) := by
    simp [outFlowL, List.getD_eq_getElem?_getD, hj]
  have := V.2.1 j hj (by rw [e]; simp [FOrig.plain])
  rw [e] at this
  exact this

theorem leafFacts_cup (ρ : H) (q : ℕ × Bool) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.cup q) vb tb y
      t σ) :
    LeafFacts T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ (.cup q) vb tb y t σ := by
  have V := flowValL_cup (tabOrig := fun _ _ _ => []) (tabSteps := fun _ _ _ => []) ρ q vb tb y t σ h
  have D : ∀ i < (portWordAt ws q).length, slotVal t (tb + i) =
      slotVal t (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i)) := by
    intro i hi
    exact V.2.2 (FOrig.plain (.turn (tb + i)),
      FOrig.plain (.turn (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i))))
      (by simp only [stepsFlowL, turnDiagPairs, List.mem_map, List.mem_range]; exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
  intro i hi
  have e : (outFlowL T code act inProgram outP X ws letterCup (fun _ _ _ => []) ρ (.cup q) vb tb y).getD i FOrig.dflt =
      FOrig.plain (.turn (tb + i)) := by
    simp [outFlowL, List.getD_eq_getElem?_getD, hi]
  have hi' : i < (outLettersC X ws (.cup (S := R₀.signature) q)).length := by
    simpa [outLettersC, length_dualWord] using hi
  have := V.2.1 i hi' (by rw [e]; simp [FOrig.plain])
  rw [e] at this
  exact ⟨this, diag_all D i hi⟩

theorem leafFacts_cap (ρ : H) (q : ℕ × Bool) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (hcap : portWordAt ws q ≠ [] → turnCoords X letterCup ws (.cap q) ≠ [])
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.cap q) vb tb y
      t σ) :
    LeafFacts T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ (.cap q) vb tb y t σ := by
  intro i hi
  have hne : portWordAt ws q ≠ [] := by
    intro e; rw [e] at hi; simp at hi
  have h0 := hcap hne
  have V := flowValL_cap (tabOrig := fun _ _ _ => []) (tabSteps := fun _ _ _ => []) ρ q vb tb y t σ h
  have D : ∀ i < (portWordAt ws q).length, slotVal t (tb + i) =
      slotVal t (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i)) := by
    intro i hi
    exact V.2.2 (FOrig.plain (.turn (tb + i)),
      FOrig.plain (.turn (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i))))
      (by
        simp only [stepsFlowL, h0, ↓reduceIte, turnDiagPairs, List.map_append, List.mem_append, List.mem_map,
          List.mem_range]
        exact Or.inr ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
  have S := V.2.2 (FOrig.plain (.turn (tb + i)), FOrig.plain (.inp i))
    (by
      simp only [stepsFlowL, h0, ↓reduceIte, turnDiagPairs, List.map_append, List.mem_append, List.mem_map,
        List.mem_range]
      exact Or.inl ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
  exact ⟨S.symm, diag_all D i hi⟩

theorem leafFacts_table (ρ : H) (l : ℕ) (s t₀ : ℕ × Bool)
    (hP : TablePassL X ws letterCup tabC tabF passes tabTurns l s t₀) (vb tb : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount)
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.table l s t₀)
      vb tb y t σ) :
    LeafFacts T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ (.table l s t₀) vb tb y t
      σ := by
  have hτ : ((t.drop tb).take (nTurns X ws letterCup (.table l s t₀))).length =
      nTurns X ws letterCup (.table l s t₀) := by
    have := h.2.2.2.2.1; simp; omega
  obtain ⟨h1, h2⟩ := hP ρ _ σ h.1 hτ h.2.2.2.2.2
  refine ⟨h1, fun p hp => ?_⟩
  obtain ⟨a, b, e⟩ := h2 p hp
  exact ⟨a, by rw [show flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.table l s t₀) vb tb y t σ
    = tabF l s t₀ ρ ((t.drop tb).take (nTurns X ws letterCup (.table l s t₀))) σ from rfl, e, slotVal_loc t tb _ b]⟩

theorem flowHypsL_comp_split (ρ : H) (f g : CExpr R₀.signature)
    (hor : (occReadNode carries f g || occReadLeg carries f g) = false) (vb tb : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount)
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.comp f g) vb
      tb y t σ) :
    T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ f vb tb y t σ ∧
      (TSel.letters (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f vb tb y t σ) =
        inLettersC X ws g →
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y t
        (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f vb tb y t σ)) := by
  obtain ⟨hor1, hor2⟩ := Bool.or_eq_false_iff.mp hor
  have hnv := nVars_comp f g
  have hnt := nTurns_comp X ws letterCup f g
  have et : ((t.drop tb).take (nTurns X ws letterCup (.comp f g))).take
      (nTurns X ws letterCup f) = (t.drop tb).take (nTurns X ws letterCup f) := by rw [hnt, take_loc]
  have et2 : ((t.drop tb).take (nTurns X ws letterCup (.comp f g))).drop
      (nTurns X ws letterCup f) = (t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) := by
    rw [hnt, drop_loc]
  obtain ⟨hl, hlen, hr, ho, hTl, hc⟩ := h
  obtain ⟨⟨hlf, hrf, hof⟩, ⟨hlg, hrg, hog⟩⟩ :=
    flowHyps_split_vars (occVal := occVal) f g (.comp f g) rfl vb y hlen hr ho
  simp only [LiftedLetters.StrandCompatibleCL, hor1, hor2, Bool.or_self, Bool.false_eq_true, ite_false] at hc
  rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, et, et2] at hc
  rw [hnt] at hTl
  exact ⟨⟨hl, hlf, hrf, hof, by omega, hc.1⟩, fun hlet => ⟨hlet, by omega, hrg, hog, by omega, hc.2⟩⟩

theorem flowHypsL_tensor_split (ρ : H) (f g : CExpr R₀.signature) (vb tb : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount)
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.tensor f g) vb
      tb y t σ) :
    T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal (permLift (outP g) ρ) f
        vb tb y t
        (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))) ∧
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y t (σ.drop (inLen ws f)) := by
  have hnv := nVars_tensor f g
  have hnt := nTurns_tensor X ws letterCup f g
  have hn : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
  have et : ((t.drop tb).take (nTurns X ws letterCup (.tensor f g))).take
      (nTurns X ws letterCup f) = (t.drop tb).take (nTurns X ws letterCup f) := by rw [hnt, take_loc]
  have et2 : ((t.drop tb).take (nTurns X ws letterCup (.tensor f g))).drop
      (nTurns X ws letterCup f) = (t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) := by
    rw [hnt, drop_loc]
  obtain ⟨hl, hlen, hr, ho, hTl, hc⟩ := h
  obtain ⟨⟨hlf, hrf, hof⟩, ⟨hlg, hrg, hog⟩⟩ :=
    flowHyps_split_vars (occVal := occVal) f g (.tensor f g) rfl vb y hlen hr ho
  simp only [LiftedLetters.StrandCompatibleCL] at hc
  rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, et, et2] at hc
  rw [hnt] at hTl
  have hlt : TSel.letters σ = inLettersC X ws f ++ inLettersC X ws g := hl
  refine ⟨⟨?_, hlf, hrf, hof, by omega, hc.1⟩, ⟨?_, by omega, hrg, hog, by omega, hc.2⟩⟩
  · rw [T.letters_moveSel R₀.readerCount hreaders, TSel.letters_take, hlt, ← hn, List.take_left' rfl]
  · rw [TSel.letters_drop, hlt, ← hn, List.drop_left' rfl]

/-- A reader layer reading variables in range carries their slots on any input no longer than the layer. -/
theorem select_pos (ρ : H) (ls : List (Fin R₀.letters)) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (hσ : σ.length ≤ ls.length) (hy : vb + ls.length ≤ y.length)
    (hr : ∀ j (hj : j < ls.length), slotVal y (vb + j) < R₀.readerCount ls[j]) :
    (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.select ls) vb tb y t σ).length =
        ls.length ∧
      ∀ j < ls.length,
        (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.select ls) vb tb y t σ).pos j =
          slotVal y (vb + j) := by
  have nsel : nVars (CExpr.select (S := R₀.signature) ls) = ls.length := by simp [nVars, CExpr.varKinds]
  obtain ⟨tw, htw⟩ := readsSel_isSome (readers := R₀.readerCount) ls ((y.drop vb).take ls.length)
    (by simp; omega) fun j hj => by rw [slotVal_loc y vb _ hj]; exact hr j hj
  have hF : flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.select ls) vb tb y t σ = tw := by
    unfold flowAt
    simp only [LiftedLetters.flowCL]
    rw [nsel, htw]
    simp only [Option.map_some, Option.getD_some]
    rw [List.drop_eq_nil_of_le hσ, List.append_nil]
  have htl : tw.letters = ls := letters_of_readsSel _ _ tw htw
  refine ⟨by rw [hF]; simpa [TSel.letters] using congrArg List.length htl, fun j hj => ?_⟩
  rw [hF, pos_of_readsSel _ _ tw htw j hj, slotPos_eq_slotVal, slotVal_loc y vb _ hj]

end Leaves

section Main

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {occVal : ℕ → Fin d}

theorem length_moveSel (h : RT.Perms) (l : H) (tw : TSel R₀.readerCount) :
    (T.moveSel R₀.readerCount hreaders h l tw).length = tw.length := by
  have := congrArg List.length (T.letters_moveSel R₀.readerCount hreaders h l tw)
  simpa [TSel.letters] using this

theorem take_letters_eq {σ : TSel R₀.readerCount} {u : List (Fin R₀.letters)} {n : ℕ} (h : TSel.letters σ = u)
    (hn : u.length = n) : TSel.letters (σ.take n) = u := by
  have hl : σ.length = n := by
    have := congrArg List.length h
    simp only [TSel.letters, List.length_map] at this
    omega
  rw [List.take_of_length_le (le_of_eq hl), h]

/-- **Away from the reader layers of the local tensors no composite is read at an occurrence.** -/
theorem occRead_false_of_selAfterOcc {f g : CExpr R₀.signature} (hx : selAfterOcc f g = false) :
    (occReadNode carries f g || occReadLeg carries f g) = false := by
  cases h1 : occReadNode carries f g
  · cases h2 : occReadLeg carries f g
    · rfl
    · obtain ⟨k, ls, w, rfl, rfl, -⟩ := eq_of_occReadLeg h2
      simp [selAfterOcc] at hx
  · obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode h1
    simp [selAfterOcc] at hx

/-- **At a reading compatible at a right lift the free selections copy their slots.** -/
theorem selsOK_of_hyps (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (y t : List (Fin d)) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (vb tb : ℕ) (σ : TSel R₀.readerCount), LetTyped X ws c →
      TablesValL X ws letterCup tabC tabF tabOrig tabSteps c →
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c vb tb y t σ →
      SelsOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb y t σ
  | .occ _, _, _, _, _, _, _, _ => trivial
  | .read _, _, _, _, _, _, _, _ => trivial
  | .identity _, _, _, _, _, _, _, _ => trivial
  | .cup _, _, _, _, _, _, _, _ => trivial
  | .cap _, _, _, _, _, _, _, _ => trivial
  | .table _ _ _, _, _, _, _, _, _, _ => trivial
  | .select ls, ρ, vb, tb, σ, _, _, h => by
      intro j hj
      have V := flowValL_select (tabOrig := fun _ _ _ => []) (tabSteps := fun _ _ _ => []) ρ ls vb tb y t σ h
      have hp : (FOrig.plain (PosSrc.var (vb + j)), FOrig.plain (PosSrc.inp j)) ∈
          stepsFlowL T code act inProgram outP X ws letterCup carries (fun _ _ _ => []) (fun _ _ _ => []) ρ (.select ls)
            vb tb y := by
        simp only [stepsFlowL, List.mem_map, List.mem_range]
        exact ⟨j, hj, rfl⟩
      have e := V.2.2 _ hp
      have e' : slotVal y (vb + j) = R₀.posOf σ j := e
      rw [posOf_eq_pos] at e'
      exact e'.symm
  | .comp f g, ρ, vb, tb, σ, htyp, hV, h => by
      obtain ⟨htf, htg, hfg⟩ := htyp
      cases hx : selAfterOcc f g with
      | true =>
          refine ⟨?_, fun h' => absurd (hx.symm.trans h') (by simp)⟩
          unfold selAfterOcc at hx
          split at hx <;> first | trivial | exact absurd hx (by simp)
      | false =>
          obtain ⟨hf, hg⟩ := flowHypsL_comp_split ρ f g (occRead_false_of_selAfterOcc hx) vb tb y t σ h
          have V := flowValL_of_hyps couponLettersL y t f ρ vb tb σ htf hV.1 hf
          exact ⟨selsOK_of_hyps couponLettersL y t f ρ vb tb σ htf hV.1 hf,
            fun _ => selsOK_of_hyps couponLettersL y t g ρ _ _ _ htg hV.2 (hg (V.1.trans hfg))⟩
  | .tensor f g, ρ, vb, tb, σ, htyp, hV, h => by
      obtain ⟨hf, hg⟩ := flowHypsL_tensor_split ρ f g vb tb y t σ h
      exact ⟨selsOK_of_hyps couponLettersL y t f _ vb tb _ htyp.1 hV.1 hf,
        selsOK_of_hyps couponLettersL y t g ρ _ _ _ htyp.2 hV.2 hg⟩

/-- **At a reading compatible at a right lift the leaves have their facts.** -/
theorem lettersOK_of_hyps (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (y t : List (Fin d)) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (vb tb o : ℕ) (σ : TSel R₀.readerCount), LetTyped X ws c →
      TablesValL X ws letterCup tabC tabF tabOrig tabSteps c →
      TablesPassL X ws letterCup tabC tabF passes tabTurns c → CapsReadC X ws letterCup c →
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c vb tb y t σ →
      LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c vb tb o y t σ
  | .occ _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .identity _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .read a, ρ, vb, tb, _, σ, _, _, _, _, h => leafFacts_read ρ a vb tb y t σ h
  | .select ls, ρ, vb, tb, _, σ, _, _, _, _, h => leafFacts_select ρ ls vb tb y t σ h
  | .cup q, ρ, vb, tb, _, σ, _, _, _, _, h => leafFacts_cup ρ q vb tb y t σ h
  | .cap q, ρ, vb, tb, _, σ, _, _, _, hC, h => leafFacts_cap ρ q vb tb y t σ hC h
  | .table l s t₀, ρ, vb, tb, _, σ, _, _, hP, _, h => leafFacts_table ρ l s t₀ hP vb tb y t σ h
  | .comp f g, ρ, vb, tb, o, σ, htyp, hV, hP, hC, h => by
      obtain ⟨htf, htg, hfg⟩ := htyp
      by_cases hor : occReadNode carries f g = true
      · obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode hor
        have nsel : nVars (CExpr.select (S := R₀.signature) ls) = ls.length := by simp [nVars, CExpr.varKinds]
        have nocc : nVars (CExpr.occ (S := R₀.signature) k) = 1 := rfl
        have hk : ∀ j (hj : j < ls.length),
            (CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k) (.select ls)))[1 + j]? = some (some ls[j]) := by
          intro j hj
          rw [show CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k) (.select ls)) =
            CExpr.varKinds (CExpr.occ (S := R₀.signature) k) ++ CExpr.varKinds (CExpr.select (S := R₀.signature) ls)
              from rfl, ← nocc, varKinds_append_right]
          simp [CExpr.varKinds, hj]
        have hl := h.2.1
        rw [nVars_comp, nocc, nsel] at hl
        have hlet : TSel.letters (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.occ k) vb tb y t
            σ) = ls := (couponLettersL ρ k _ σ h.1).trans hfg
        have hlen : (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.occ k) vb tb y t σ).length =
            ls.length := by
          have := congrArg List.length hlet
          simpa [TSel.letters] using this
        obtain ⟨-, hpos⟩ := select_pos (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
          (outP := outP) (X := X) (ws := ws) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF) ρ ls
          (vb + nVars (CExpr.occ (S := R₀.signature) k)) (tb + nTurns X ws letterCup (.occ k)) y t _ (le_of_eq hlen)
          (by rw [nocc]; omega) (fun j hj => by
            rw [nocc]
            have := h.2.2.1 (1 + j) _ (hk j hj)
            rwa [← Nat.add_assoc] at this)
        exact ⟨take_letters_eq hlet (length_inLettersC X ws _), trivial, hpos⟩
      · have hor' : occReadNode carries f g = false := by simpa using hor
        by_cases hleg : occReadLeg carries f g = true
        · obtain ⟨k, ls, w, rfl, rfl, -⟩ := eq_of_occReadLeg hleg
          have nsel : nVars (CExpr.select (S := R₀.signature) ls) = ls.length := by simp [nVars, CExpr.varKinds]
          have nocc : nVars (CExpr.occ (S := R₀.signature) k) = 1 := rfl
          have nleg : nVars (CExpr.tensor (S := R₀.signature) (.select ls) (.identity w)) = ls.length := by
            rw [nVars_tensor, nsel]; rfl
          have hk : ∀ j (hj : j < ls.length), (CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k)
              (.tensor (.select ls) (.identity w))))[1 + j]? = some (some ls[j]) := by
            intro j hj
            rw [show CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k) (.tensor (.select ls) (.identity w))) =
              CExpr.varKinds (CExpr.occ (S := R₀.signature) k) ++
                CExpr.varKinds (CExpr.tensor (S := R₀.signature) (.select ls) (.identity w)) from rfl,
              ← nocc, varKinds_append_right]
            simp [CExpr.varKinds, hj]
          have hl := h.2.1
          rw [nVars_comp, nocc, nleg] at hl
          have hlet : TSel.letters (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.occ k) vb tb
              y t σ) = ls ++ (portWordAt ws w).map X.letterOf := (couponLettersL ρ k _ σ h.1).trans hfg
          have hsl : inLen ws (CExpr.select (S := R₀.signature) ls) = ls.length := rfl
          obtain ⟨hσl, hσp⟩ := select_pos (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
            (outP := outP) (X := X) (ws := ws) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF)
            (permLift (outP (.identity w)) ρ) ls (vb + nVars (CExpr.occ (S := R₀.signature) k))
            (tb + nTurns X ws letterCup (.occ k)) y t
            (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP (.identity w)
              ((y.drop (vb + nVars (CExpr.occ (S := R₀.signature) k) + nVars (CExpr.select (S := R₀.signature) ls))).take
                (nVars (CExpr.identity (S := R₀.signature) w))) ρ)
              (permLift (inProgram (.select ls)) (permLift (outP (.identity w)) ρ))
              ((flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.occ k) vb tb y t σ).take
                (inLen ws (CExpr.select (S := R₀.signature) ls))))
            (by rw [length_moveSel (T := T) (hreaders := hreaders), List.length_take]; exact Nat.min_le_left _ _)
            (by rw [nocc]; omega) (fun j hj => by
              rw [nocc]
              have := h.2.2.1 (1 + j) _ (hk j hj)
              rwa [← Nat.add_assoc] at this)
          exact ⟨take_letters_eq hlet (length_inLettersC X ws _), trivial, by rw [hσl]; simp [runTgt], hσp, trivial⟩
        · have hleg' : occReadLeg carries f g = false := by simpa using hleg
          have hor2 : (occReadNode carries f g || occReadLeg carries f g) = false := by rw [hor', hleg']; rfl
          obtain ⟨hf, hg⟩ := flowHypsL_comp_split ρ f g hor2 vb tb y t σ h
          have V := flowValL_of_hyps couponLettersL y t f ρ vb tb σ htf hV.1 hf
          have hlet := V.1.trans hfg
          refine ⟨take_letters_eq hlet (length_inLettersC X ws g),
            lettersOK_of_hyps couponLettersL y t f ρ vb tb o σ htf hV.1 hP.1 hC.1 hf,
            lettersOK_of_hyps couponLettersL y t g ρ _ _ _ _ htg hV.2 hP.2 hC.2 (hg hlet)⟩
  | .tensor f g, ρ, vb, tb, o, σ, htyp, hV, hP, hC, h => by
      obtain ⟨hf, hg⟩ := flowHypsL_tensor_split ρ f g vb tb y t σ h
      have V := flowValL_of_hyps couponLettersL y t f _ vb tb _ htyp.1 hV.1 hf
      refine ⟨?_, lettersOK_of_hyps couponLettersL y t f _ vb tb o _ htyp.1 hV.1 hP.1 hC.1 hf,
        lettersOK_of_hyps couponLettersL y t g ρ _ _ _ _ htyp.2 hV.2 hP.2 hC.2 hg⟩
      have := congrArg List.length V.1
      simp only [TSel.letters, List.length_map] at this
      rw [this, length_runTgt_out X ws f o]

/-- **The flow of the turn slots along a family of chains of letters** (Lemmas 14.46 and
14.47): for a closed compressed expression typed by letters, whose tables have their values, pass the letters
they continue and carry their turn slots, and whose caps read their slots, and a family of chains of letters from the
readers of text variables to the letters carrying the turn coordinates, the turn tuple `flowTurnsC Ch y` is compatible
at the right lift `ρ` with every text tuple `y` in range of `Z_*`. -/
theorem flowTurns_of_chains (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c) (hC : CapsReadC X ws letterCup c)
    (hin : inLettersC X ws c = []) (ρ : H) (Ch : ℕ → ℕ × List (FlowStep × Bool))
    (hCh : ChainsOK X ws letterCup passes tabTurns c Ch) :
    FlowTurns T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
      (flowTurnsC T code act inProgram outP X ws letterCup ρ c Ch) ρ c := by
  intro y hy ⟨t, ht, hc⟩
  have ht' : t.length = nTurns X ws letterCup c := ht
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rcases t with _ | ⟨a, _⟩
    · have e : flowTurnsC T code act inProgram outP X ws letterCup ρ c Ch y = [] := by simp [flowTurnsC]
      rw [e]; exact hc
    · exact a.elim0
  let occVal : ℕ → Fin d := fun i => y.getD i ⟨0, hd⟩
  have hyl : (y.drop 0).take (nVars c) = y := by rw [List.drop_zero, ← hy.1, List.take_length]
  have htl : (t.drop 0).take (nTurns X ws letterCup c) = t := by
    rw [List.drop_zero, ← ht', List.take_length]
  have hH : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c 0 0 y t
      [] := by
    refine ⟨by rw [hin]; rfl, by rw [hy.1]; omega, fun i a hi => ?_, fun i hi => ?_, by
      rw [ht']; exact le_of_eq (Nat.zero_add _), ?_⟩
    · have := hy.2 i a hi
      simpa [slotVal] using this
    · have hil : i < y.length := by
        rw [hy.1]
        exact (List.getElem?_eq_some_iff.mp hi).1
      simp only [Nat.zero_add, occVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
    · rw [hyl, htl]
      exact hc
  have hL := lettersOK_of_hyps (passes := passes) (tabTurns := tabTurns) couponLettersL y t c ρ 0 0 0 [] htyp hV hP hC hH
  have hS := selsOK_of_hyps couponLettersL y t c ρ 0 0 [] htyp hV hH
  rw [eq_flowTurnsC_of_lettersOK ρ c Ch hCh y t ht' hL hS]
  exact hc

end Main

end SymPlGH.Paper.Section14Record
