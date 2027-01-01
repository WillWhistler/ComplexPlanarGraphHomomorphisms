module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootLive

/-!
# The positions witnessed along chains when some caps are unread (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

The expansion of the cap of a rail word is the genuine cap, unread: it has no turn slots. Its letters
are summed letters, so the masked positions at them are nothing, and every fact of `WitFacts` holds there
(`witFacts_cap_summed`). Hence the masked positions at the letters exist when every cap with letters reads its slots
or has only summed letters (`CapsReadSm`, `exists_witFactsSm`, `witFacts_rootSm`). Along a family of chains of the
turn coordinates whose starts are read unsummed (`StartsUnsummed`) the turn tuple of a witnessed reading is the turn
tuple of the chains (`flowTurnsC_eq_of_posWitSm`), and the oracle names the forced turn slots when it reads the flow of
the chains (`turnsForced_of_posWitSm`, the field `hlive` of the root data of an entry).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Defs

variable {L : ExactFieldPresentation} {R : RecordDatum L} (sm : Fin R.letters → Bool)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- **The caps whose words have letters read their slots or have summed letters only.** -/
def CapsReadSm : CExpr R.signature → Prop
  | .cap q => portWordAt ws q ≠ [] →
      turnCoords X letterCup ws (.cap q) ≠ [] ∨ ∀ a ∈ portWordAt ws q, sm (X.letterOf a) = true
  | .comp f g => CapsReadSm f ∧ CapsReadSm g
  | .tensor f g => CapsReadSm f ∧ CapsReadSm g
  | _ => True

/-- **Caps reading their slots read them or have summed letters only.** -/
theorem capsReadSm_of_capsReadC : ∀ c : CExpr R.signature, CapsReadC X ws letterCup c → CapsReadSm sm X ws letterCup c
  | .cap _, h => fun hne => Or.inl (h hne)
  | .comp f g, h => ⟨capsReadSm_of_capsReadC f h.1, capsReadSm_of_capsReadC g h.2⟩
  | .tensor f g, h => ⟨capsReadSm_of_capsReadC f h.1, capsReadSm_of_capsReadC g h.2⟩
  | .occ _, _ | .read _, _ | .select _, _ | .identity _, _ | .cup _, _ | .table _ _ _, _ => trivial

/-- **The starts of a family of chains are read unsummed**: the letters of the reader of the start variable of the
chain of every turn coordinate are read unsummed. -/
def StartsUnsummed (c : CExpr R.signature) (Ch : ℕ → ℕ × List (FlowStep × Bool)) : Prop :=
  ∀ k < nTurns X ws letterCup c, ∀ x, (x, (Ch k).1) ∈ varLetters c 0 0 → TgtUnsummed sm X ws c 0 x

end Defs

section Witness

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {sm : Fin R₀.letters → Bool}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {occVal : ℕ → Fin d}

/-- The input letters of a cap on summed letters are summed. -/
theorem sm_inLetters_cap (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a)) (q : ℕ × Bool)
    (hsum : ∀ a ∈ portWordAt ws q, sm (X.letterOf a) = true) :
    ∀ b ∈ inLettersC X ws (CExpr.cap (S := R₀.signature) q), sm b = true := by
  intro b hb
  simp only [inLettersC, List.map_append, List.mem_append] at hb
  rcases hb with hb | hb
  · simp only [WordNode.dualWord, List.map_map, List.mem_map, List.mem_reverse] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    show sm (X.letterOf (dualLetter a)) = true
    rw [hsmD]
    exact hsum a ha
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact hsum a ha

/-- The letters of the source of a cap are at its leaf. -/
theorem fst_runSrc_cap (q : ℕ × Bool) (o : ℕ) {k : ℕ}
    (hk : k < (portWordAt ws q).length + (portWordAt ws q).length) :
    ((runSrc ws (CExpr.cap (S := R₀.signature) q) o).getD k letDflt).1.1 = o := by
  rw [show (runSrc ws (.cap (S := R₀.signature) q) o).getD k letDflt = _ from getD_capSrc o _ hk]
  split_ifs <;> rfl

/-- **An unread cap on summed letters has the facts of the masked positions**: nothing at its
letters. -/
theorem witFacts_cap_summed (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a)) {ρ : H}
    {vb tb o : ℕ} {y t : List (Fin d)} {σ σ' : TSel R₀.readerCount} (q : ℕ × Bool)
    (hsum : ∀ a ∈ portWordAt ws q, sm (X.letterOf a) = true) (V : ℕ × ℕ → Option ℕ)
    (hV : ∀ x : ℕ × ℕ, x.1 = o → V x = none) :
    WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ (.cap q) vb tb o y t σ σ' V := by
  have hc : IsLeafC (CExpr.cap (S := R₀.signature) q) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun i Tl Sr hi => ?_, fun o' l s t' hm => ?_, fun o' a hm => ?_,
    fun x i hm => ?_, fun x k m hm hv => ?_⟩
  · simp [outLettersC] at hk
  · rw [srcMoves_leaf hc]
    have hk2 : k < (portWordAt ws q).length + (portWordAt ws q).length := by
      simpa [inLettersC, length_dualWord] using hk
    rw [hV _ (fst_runSrc_cap q o hk2)]
    unfold maskS
    rw [if_pos (sm_inLetters_cap hsmD q hsum _ (List.getElem_mem hk))]
  · simp [compPairs] at hi
  · simp [leavesFrom] at hm
  · simp [leavesFrom] at hm
  · simp [varLetters] at hm
  · simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
    obtain ⟨i, hi, rfl, rfl⟩ := hm
    have hi' : i < (portWordAt ws q).length + (portWordAt ws q).length := by simpa [runSrc, lettersAt] using hi
    rw [hV _ (fst_runSrc_cap q o hi')] at hv
    cases hv

/-- **A witnessed reading has masked positions at the letters** (as `exists_witFacts`) when every cap with letters
reads its slots or has summed letters only. -/
theorem exists_witFactsSm (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    (y t : List (Fin d)) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (vb tb o : ℕ) (σ σ' : TSel R₀.readerCount),
    LetTyped X ws c → TablesPassL X ws letterCup tabC tabF passes tabTurns c → CapsReadSm sm X ws letterCup c →
    CrossMask sm X ws passes c →
    WitHyps T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c vb tb y t σ σ' →
    ∃ v : ℕ × ℕ → Option ℕ, ∀ V : ℕ × ℕ → Option ℕ, (∀ x, o ≤ x.1 → x.1 < o + leafCount c → V x = v x) →
      WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ c vb tb o y t σ σ' V
  | .comp f g, ρ, vb, tb, o, σ, σ', htyp, hP, hC, hX, h => by
      obtain ⟨μ, -, hf, hg⟩ := witHyps_comp ρ f g vb tb y t σ σ' h
      obtain ⟨vf, Hf⟩ := exists_witFactsSm hsmD y t f ρ vb tb o σ μ htyp.1 hP.1 hC.1 hX.1 hf
      obtain ⟨vg, Hg⟩ := exists_witFactsSm hsmD y t g ρ _ _ (o + leafCount f) μ σ' htyp.2.1 hP.2 hC.2 hX.2
        (hg htyp.2.2)
      refine ⟨fun x => if x.1 < o + leafCount f then vf x else vg x, fun V hV => ?_⟩
      have lc : leafCount (CExpr.comp f g) = leafCount f + leafCount g := rfl
      refine witFacts_comp ρ f g vb tb o y t σ μ σ' V htyp.2.2 (Hf V fun x h1 h2 => ?_) (Hg V fun x h1 h2 => ?_)
      · rw [hV x h1 (by rw [lc]; omega)]
        exact if_pos h2
      · rw [hV x (by omega) (by rw [lc]; omega)]
        exact if_neg (by omega)
  | .tensor f g, ρ, vb, tb, o, σ, σ', htyp, hP, hC, hX, h => by
      obtain ⟨hl, hf, hg⟩ := witHyps_tensor ρ f g vb tb y t σ σ' h
      obtain ⟨vf, Hf⟩ := exists_witFactsSm hsmD y t f _ vb tb o _ _ htyp.1 hP.1 hC.1 hX.1 hf
      obtain ⟨vg, Hg⟩ := exists_witFactsSm hsmD y t g ρ _ _ (o + leafCount f) _ _ htyp.2 hP.2 hC.2 hX.2 hg
      refine ⟨fun x => if x.1 < o + leafCount f then vf x else vg x, fun V hV => ?_⟩
      have lc : leafCount (CExpr.tensor f g) = leafCount f + leafCount g := rfl
      refine witFacts_tensor ρ f g vb tb o y t σ σ' V hl (Hf V fun x h1 h2 => ?_) (Hg V fun x h1 h2 => ?_)
      · rw [hV x h1 (by rw [lc]; omega)]
        exact if_pos h2
      · rw [hV x (by omega) (by rw [lc]; omega)]
        exact if_neg (by omega)
  | .occ k₀, ρ, vb, tb, o, σ, σ', _, _, _, hX, h => by
      have hc : IsLeafC (CExpr.occ (S := R₀.signature) k₀) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      obtain ⟨-, hA⟩ := witHyps_leaf hc h
      obtain ⟨v, E⟩ := eqs_shift (sm := sm) (CExpr.occ (S := R₀.signature) k₀) o _ σ σ' rfl rfl rfl
      exact ⟨v, fun V hV => witFacts_of_eqs hc trivial trivial hA hX V (E V hV).1 (E V hV).2⟩
  | .read a, ρ, vb, tb, o, σ, σ', _, _, _, hX, h => by
      have hc : IsLeafC (CExpr.read (S := R₀.signature) a) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      obtain ⟨hF, hA⟩ := witHyps_leaf hc h
      obtain ⟨v, E⟩ := eqs_shift (sm := sm) (CExpr.read (S := R₀.signature) a) o 1 σ σ' rfl rfl rfl
      exact ⟨v, fun V hV => witFacts_of_eqs hc (leafFacts_read ρ a vb tb y t σ hF) trivial hA hX V (E V hV).1
        (E V hV).2⟩
  | .select ls, ρ, vb, tb, o, σ, σ', _, _, _, hX, h => by
      have hc : IsLeafC (CExpr.select (S := R₀.signature) ls) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      obtain ⟨hF, hA⟩ := witHyps_leaf hc h
      obtain ⟨v, E⟩ := eqs_shift (sm := sm) (CExpr.select (S := R₀.signature) ls) o ls.length σ σ' rfl rfl rfl
      exact ⟨v, fun V hV => witFacts_of_eqs hc (leafFacts_select ρ ls vb tb y t σ hF)
        (selIn_of_hyps ρ ls vb tb y t σ hF) hA hX V (E V hV).1 (E V hV).2⟩
  | .table l s t', ρ, vb, tb, o, σ, σ', _, hP, _, hX, h => by
      have hc : IsLeafC (CExpr.table (S := R₀.signature) l s t') := ⟨fun _ _ h => (by cases h), fun _ _ h => (by
          cases h)⟩
      obtain ⟨hF, hA⟩ := witHyps_leaf hc h
      obtain ⟨v, E⟩ := eqs_shift (sm := sm) (CExpr.table (S := R₀.signature) l s t') o (portWordAt ws s).length σ σ'
        rfl (by simp [runTgt, outLettersC]) (by simp [inLettersC])
      exact ⟨v, fun V hV => witFacts_of_eqs hc (leafFacts_table ρ l s t' hP vb tb y t σ hF) trivial hA hX V
        (E V hV).1 (E V hV).2⟩
  | .identity q, ρ, vb, tb, o, σ, σ', _, _, _, hX, h => by
      have hc : IsLeafC (CExpr.identity (S := R₀.signature) q) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      obtain ⟨-, hA⟩ := witHyps_leaf hc h
      obtain ⟨v, E⟩ := eqs_identity ρ q vb tb o y t σ σ' (hA rfl)
      exact ⟨v, fun V hV => witFacts_of_eqs hc trivial trivial hA hX V (E V hV).1 (E V hV).2⟩
  | .cup q, ρ, vb, tb, o, σ, σ', _, _, _, hX, h => by
      have hc : IsLeafC (CExpr.cup (S := R₀.signature) q) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      obtain ⟨hF, hA⟩ := witHyps_leaf hc h
      have hLF := leafFacts_cup (passes := passes) (tabTurns := tabTurns) ρ q vb tb y t σ hF
      obtain ⟨v, E⟩ := eqs_cup hsmD ρ q vb tb o y t σ σ' hLF (hA rfl)
      exact ⟨v, fun V hV => witFacts_of_eqs hc hLF trivial hA hX V (E V hV).1 (E V hV).2⟩
  | .cap q, ρ, vb, tb, o, σ, σ', _, _, hC, hX, h => by
      have hc : IsLeafC (CExpr.cap (S := R₀.signature) q) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      obtain ⟨hF, hA⟩ := witHyps_leaf hc h
      by_cases hr : portWordAt ws q ≠ [] → turnCoords X letterCup ws (.cap q) ≠ []
      · have hLF := leafFacts_cap (passes := passes) (tabTurns := tabTurns) ρ q vb tb y t σ hr hF
        obtain ⟨v, E⟩ := eqs_cap (σ' := σ') hsmD ρ q vb tb o y t σ hLF
        exact ⟨v, fun V hV => witFacts_of_eqs hc hLF trivial hA hX V (E V hV).1 (E V hV).2⟩
      · have hne : portWordAt ws q ≠ [] := fun e => hr fun h' => absurd e h'
        have hsum := (hC hne).resolve_left fun h0 => hr fun _ => h0
        refine ⟨fun _ => none, fun V hV => witFacts_cap_summed hsmD q hsum V fun x hx => ?_⟩
        exact hV x (le_of_eq hx.symm) (by show x.1 < o + 1; omega)


/-- **A closed witnessed expression has masked positions at its letters** (as `witFacts_root`) when every cap with
letters reads its slots or has summed letters only. -/
theorem witFacts_rootSm (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c)
    (hC : CapsReadSm sm X ws letterCup c) (hX : CrossMask sm X ws passes c) (hin : inLettersC X ws c = []) (ρ : H)
    (y t : List (Fin d)) (hy : ReadsRange c y) (ht : t.length = nTurns X ws letterCup c)
    (hw : PosWit T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [] []) :
    ∃ v : ℕ × ℕ → Option ℕ, WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ c 0 0 0 y t [] [] v := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun hd => by
    subst hd
    exact (code 1).elim0
  have hyl : (y.drop 0).take (nVars c) = y := by rw [List.drop_zero, ← hy.1, List.take_length]
  have htl : (t.drop 0).take (nTurns X ws letterCup c) = t := by rw [List.drop_zero, ← ht, List.take_length]
  have hH : WitHyps T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
      (fun i => y.getD i ⟨0, hd⟩) ρ c 0 0 y t [] [] := by
    refine ⟨by rw [hin]; rfl, by rw [hy.1]; omega, fun i a hi => ?_, fun i hi => ?_, by
      rw [ht]; exact le_of_eq (Nat.zero_add _), ?_⟩
    · have := hy.2 i a hi
      simpa [slotVal] using this
    · have hil : i < y.length := by
        rw [hy.1]
        exact (List.getElem?_eq_some_iff.mp hi).1
      simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
    · rw [hyl, htl]
      exact hw
  obtain ⟨v, H⟩ := exists_witFactsSm hsmD y t c ρ 0 0 0 [] [] htyp hP hC hX hH
  exact ⟨v, H v fun _ _ _ => rfl⟩

/-- **The turn tuple of a witnessed reading along chains** (as `flowTurnsC_eq_of_posWit`): when every cap with letters
reads its slots or has summed letters only, along a family of chains of the turn coordinates whose starts are read
unsummed, the turn tuple is the turn tuple of the chains. -/
theorem flowTurnsC_eq_of_posWitSm (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c)
    (hC : CapsReadSm sm X ws letterCup c) (hX : CrossMask sm X ws passes c) (hin : inLettersC X ws c = []) (ρ : H)
    (Ch : ℕ → ℕ × List (FlowStep × Bool)) (hCh : ChainsOK X ws letterCup passes tabTurns c Ch)
    (hvar : StartsUnsummed sm X ws letterCup c Ch)
    (y t : List (Fin d)) (hy : ReadsRange c y) (ht : t.length = nTurns X ws letterCup c)
    (hw : PosWit T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [] []) :
    flowTurnsC T code act inProgram outP X ws letterCup ρ c Ch y = t := by
  obtain ⟨v, H⟩ := witFacts_rootSm hsmD c htyp hP hC hX hin ρ y t hy ht hw
  exact flowTurnsC_eq_of_vals ρ c Ch hCh y t ht v (witFacts_step H)
    (fun k hk x h0 => H.2.2.2.2.2.1 x _ h0 (hvar k hk x h0)) H.2.2.2.2.2.2

end Witness

section Live

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {laws : RT.Laws} {sm : Fin R₀.letters → Bool}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {rail : Letter → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d} {hr : ∀ a, R₀.readerCount a ≤ d}
  {carries : Fin R₀.signature.coupons → Bool} {isStrip : ℕ → Bool} {inProgram outP : CExpr R₀.signature → H}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **The oracle names the forced turn slots when it reads the flow of the chains, through witnessed positions, with
unread caps on summed letters** (Lemmas 14.46 and 14.47; the field `hlive` of the root
data): as `turnsForced_of_posWit`, every cap with letters reading its slots or having summed letters only, and the
starts of the chains read unsummed. -/
theorem turnsForced_of_posWitSm
    (I : T.LiftedStrandInputs laws sm hreaders couponOutL mat A act X ws letterCup letterCap rail code hr carries
      isStrip inProgram outP tabC tabF)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    (hact1 : ∀ t, act t 1 = 1)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcupT : ∀ w, readSlots (readCup X.letterOf letterCup w) =
      (readsSlots ((w ++ WordNode.dualWord w).map X.letterOf)).map
        (· + (1 + Expr.arity (wordCup X.letterOf letterCup w))))
    (hcapS : ∀ a, readSlots (letterCap a) = [])
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htabV : ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws (.table l s t) = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
      (τ : List (Fin d)) (tu : TSel R₀.readerCount),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
      Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 → ¬ tabC l s t ρ τ tu →
      T.unitL laws mat A R₀.readerCount hreaders ρ E.2.2 ℓ * T.selAtL laws E.1 (leftLift T.σ E.1 ρ) tu.pos = 0)
    (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    {c : CExpr R₀.signature} {e : OExpr R₀.signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    (hwc : ∀ p ∈ wordCoords ws X (turnCoords X letterCup ws) c, p < Expr.arity e)
    (htyp : LetTyped X ws c) (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c)
    (hC : CapsReadSm sm X ws letterCup c) (hX : CrossMask sm X ws passes c) (hin : inLettersC X ws c = [])
    (Ch : ℕ → ℕ × List (FlowStep × Bool)) (hCh : ChainsOK X ws letterCup passes tabTurns c Ch)
    (hvar : StartsUnsummed sm X ws letterCup c Ch) (y : List (Fin d))
    (hrT : ∀ a, RT.readerCount a ≤ d) (AO : SelAlg RT) (O : ℕ → AO.Sel)
    (hO : oracleTurns hrT AO O c 0 = flowTurnsC T code act inProgram outP X ws letterCup 1 c Ch y) :
    ∀ ℓ : Expr.Labels RT.Perms R₀.readerCount e,
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount 1 e ℓ →
      Agrees code hr e ℓ ps y →
      Expr.readRoot RT.comul RT.root RT.reading
        (Expr.liftTerm (RT.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution RT A) R₀.readerCount
          (T.liftedReader R₀.readerCount hreaders) 1 e ℓ) ≠ 0 →
      Agrees code hr e ℓ (wordCoords ws X (turnCoords X letterCup ws) c) (oracleTurns hrT AO O c 0) := by
  intro ℓ hc hy hne
  obtain ⟨t, hw⟩ := exists_agrees_of_lt code hr e ℓ _ hwc
  have ht : t.length = nTurns X ws letterCup c := (List.Forall₂.length_eq hw).symm
  have hpw := posWit_of_liftRecord I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP htabV h 1 ℓ y t hc hy hw hne
  have hf := flowTurnsC_eq_of_posWitSm hsmD c htyp hP hC hX hin 1 Ch hCh hvar y t
    (readsRange_of_agrees code hr X ws h ℓ y hy) ht hpw
  rw [hO, hf]
  exact hw

end Live

end SymPlGH.Paper.Section14Record
