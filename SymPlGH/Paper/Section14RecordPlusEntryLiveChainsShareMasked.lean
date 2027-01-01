module

public import SymPlGH.Paper.Section14RecordPlusEntryLiveChainsShare

/-!
# Compatible turn tuples along chains with share steps, off the summed letters (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

A reading compatible at a right lift (`FlowHypsL`) of an expression typed by letters whose tables have their values
witnesses its carried positions at its interfaces (`posWit_of_flowHyps`): every leaf other than an occurrence outputs
its carried positions, and at an occurrence read by a reader layer (alone, or beside the identity of its leg) the
positions between the occurrence and the layer are the slots the layer reads. So, for a closed compressed expression
whose tables pass the letters they continue and carry their turn slots, whose caps read their slots or have summed
letters only, and whose crossings pass unsummed letters, every turn tuple compatible at a right lift with a text tuple
in range is the turn tuple of a family of chains with share steps whose starts are read unsummed
(`eq_flowTurnsS_of_compatibleSm`), and at most one turn tuple is compatible (`anchoredCL_of_chainsSm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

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
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {occVal : ℕ → Fin d}

/-- A reader layer reading its slots outputs them on any input no longer than the layer. -/
theorem flowCL_select_of_readsSel (ρ : H) (ls : List (Fin R₀.letters)) (ys ts : List (Fin d))
    (tw σ : TSel R₀.readerCount) (htw : readsSel (readers := R₀.readerCount) ls ys = some tw)
    (hσ : σ.length ≤ ls.length) :
    T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.select ls) ys ts σ = tw := by
  simp only [LiftedLetters.flowCL]
  rw [htw]
  simp only [Option.map_some, Option.getD_some]
  rw [List.drop_eq_nil_of_le hσ, List.append_nil]

/-- **A reading compatible at a right lift witnesses its carried positions at its interfaces**: the input positions
`σ` and the carried positions at the output. -/
theorem posWit_of_flowHyps (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (y t : List (Fin d)) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (vb tb : ℕ) (σ : TSel R₀.readerCount), LetTyped X ws c →
      TablesValL X ws letterCup tabC tabF tabOrig tabSteps c →
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c vb tb y t σ →
      PosWit T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c
        ((y.drop vb).take (nVars c)) ((t.drop tb).take (nTurns X ws letterCup c)) σ
        (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb y t σ)
  | .occ _, _, _, _, _, _, _, h => ⟨h.2.2.2.2.2, fun h' => by simp [isOccC] at h'⟩
  | .read _, _, _, _, _, _, _, h => ⟨h.2.2.2.2.2, fun _ => agreeS_refl _ _⟩
  | .select _, _, _, _, _, _, _, h => ⟨h.2.2.2.2.2, fun _ => agreeS_refl _ _⟩
  | .identity _, _, _, _, _, _, _, h => ⟨h.2.2.2.2.2, fun _ => agreeS_refl _ _⟩
  | .cup _, _, _, _, _, _, _, h => ⟨h.2.2.2.2.2, fun _ => agreeS_refl _ _⟩
  | .cap _, _, _, _, _, _, _, h => ⟨h.2.2.2.2.2, fun _ => agreeS_refl _ _⟩
  | .table _ _ _, _, _, _, _, _, _, h => ⟨h.2.2.2.2.2, fun _ => agreeS_refl _ _⟩
  | .comp f g, ρ, vb, tb, σ, htyp, hV, h => by
      obtain ⟨htf, htg, hfg⟩ := htyp
      have hnv := nVars_comp f g
      have hnt := nTurns_comp X ws letterCup f g
      have et : ((t.drop tb).take (nTurns X ws letterCup (.comp f g))).take
          (nTurns X ws letterCup f) = (t.drop tb).take (nTurns X ws letterCup f) := by rw [hnt, take_loc]
      have et2 : ((t.drop tb).take (nTurns X ws letterCup (.comp f g))).drop
          (nTurns X ws letterCup f) = (t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) := by
        rw [hnt, drop_loc]
      simp only [PosWit]
      rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, et, et2, flowAt_comp]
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
        obtain ⟨tw, htw⟩ := readsSel_isSome (readers := R₀.readerCount) ls
          ((y.drop (vb + nVars (CExpr.occ (S := R₀.signature) k))).take ls.length)
          (by simp; omega) fun j hj => by
            rw [slotVal_loc y _ _ hj, nocc]
            have := h.2.2.1 (1 + j) _ (hk j hj)
            rwa [← Nat.add_assoc] at this
        have htl : tw.letters = ls := letters_of_readsSel _ _ tw htw
        have htwl : tw.length = ls.length := by simpa [TSel.letters] using congrArg List.length htl
        have hys : (y.drop (vb + nVars (CExpr.occ (S := R₀.signature) k))).take
            (nVars (CExpr.select (S := R₀.signature) ls)) =
            (y.drop (vb + nVars (CExpr.occ (S := R₀.signature) k))).take ls.length := by rw [nsel]
        have hF : flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.select ls)
            (vb + nVars (CExpr.occ (S := R₀.signature) k)) (tb + nTurns X ws letterCup (.occ k)) y t
            (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.occ k) vb tb y t σ) = tw := by
          unfold flowAt
          rw [hys]
          exact flowCL_select_of_readsSel ρ ls _ _ tw _ htw (le_of_eq hlen)
        refine ⟨tw, htl.trans hfg.symm, ⟨trivial, fun h' => by simp [isOccC] at h'⟩, ?_, fun _ => ?_⟩
        · show match readsSel (readers := R₀.readerCount) ls _ with
            | some tw' => RecordDatum.Agree ls tw.pos tw'.pos
            | none => False
          rw [hys, htw]
          exact fun _ _ => rfl
        · rw [hF]
          have e : T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.select ls)
              ((y.drop (vb + nVars (CExpr.occ (S := R₀.signature) k))).take
                (nVars (CExpr.select (S := R₀.signature) ls)))
              ((t.drop (tb + nTurns X ws letterCup (.occ k))).take (nTurns X ws letterCup (.select ls))) tw = tw := by
            rw [hys]
            exact flowCL_select_of_readsSel ρ ls _ _ tw tw htw (le_of_eq htwl)
          rw [e]
          exact agreeS_refl _ _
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
          obtain ⟨tw, htw⟩ := readsSel_isSome (readers := R₀.readerCount) ls
            ((y.drop (vb + nVars (CExpr.occ (S := R₀.signature) k))).take ls.length)
            (by simp; omega) fun j hj => by
              rw [slotVal_loc y _ _ hj, nocc]
              have := h.2.2.1 (1 + j) _ (hk j hj)
              rwa [← Nat.add_assoc] at this
          have htl : tw.letters = ls := letters_of_readsSel _ _ tw htw
          have htwl : tw.length = ls.length := by simpa [TSel.letters] using congrArg List.length htl
          have hsl : inLen ws (CExpr.select (S := R₀.signature) ls) = ls.length := rfl
          set u := flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.occ k) vb tb y t σ with hu
          have hysel : ((y.drop (vb + nVars (CExpr.occ (S := R₀.signature) k))).take
              (nVars (CExpr.tensor (S := R₀.signature) (.select ls) (.identity w)))).take
                (nVars (CExpr.select (S := R₀.signature) ls)) =
              (y.drop (vb + nVars (CExpr.occ (S := R₀.signature) k))).take ls.length := by
            rw [nleg, nsel, List.take_take, Nat.min_self]
          have hsel : ∀ (ts : List (Fin d)) (σ₁ : TSel R₀.readerCount), σ₁.length ≤ ls.length →
              T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (permLift (outP (.identity w)) ρ)
                (.select ls) (((y.drop (vb + nVars (CExpr.occ (S := R₀.signature) k))).take
                  (nVars (CExpr.tensor (S := R₀.signature) (.select ls) (.identity w)))).take
                    (nVars (CExpr.select (S := R₀.signature) ls))) ts σ₁ = tw := by
            intro ts σ₁ h₁
            rw [hysel]
            exact flowCL_select_of_readsSel _ ls _ _ tw σ₁ htw h₁
          have hmv : ∀ (z : List (Fin d)) (l : H) (σ₁ : TSel R₀.readerCount),
              T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP (.identity w) z ρ) l σ₁ = σ₁ :=
            fun z l σ₁ => LiftedLetters.moveSel_one T R₀.readerCount hreaders l σ₁
          have hσ' : T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
              (.tensor (.select ls) (.identity w))
              ((y.drop (vb + nVars (CExpr.occ (S := R₀.signature) k))).take
                (nVars (CExpr.tensor (S := R₀.signature) (.select ls) (.identity w))))
              ((t.drop (tb + nTurns X ws letterCup (.occ k))).take
                (nTurns X ws letterCup (.tensor (.select ls) (.identity w)))) u = tw ++ u.drop ls.length := by
            simp only [LiftedLetters.flowCL]
            rw [hysel, htw, hsl, hmv]
            simp
          have hμl : TSel.letters (tw ++ u.drop ls.length) = outLettersC X ws (.occ k) := by
            have e1 : TSel.letters (tw ++ u.drop ls.length) = TSel.letters tw ++ TSel.letters (u.drop ls.length) := by
              simp [TSel.letters]
            rw [hfg]
            refine Eq.trans ?_ hlet
            rw [e1, htl, TSel.letters_drop, hlet, List.drop_left' rfl]
          have htk : (tw ++ u.drop ls.length).take ls.length = tw := by
            rw [List.take_append_of_le_length (le_of_eq htwl.symm), List.take_of_length_le (le_of_eq htwl)]
          have hdk : (tw ++ u.drop ls.length).drop ls.length = u.drop ls.length := by
            rw [List.drop_append_of_le_length (le_of_eq htwl.symm), List.drop_of_length_le (le_of_eq htwl),
              List.nil_append]
          have ho : (outLettersC X ws (CExpr.select (S := R₀.signature) ls)).length = ls.length := rfl
          refine ⟨tw ++ u.drop ls.length, hμl, ⟨trivial, fun h' => by simp [isOccC] at h'⟩, ?_⟩
          unfold flowAt
          rw [hσ']
          simp only [PosWit]
          refine ⟨⟨?_, fun _ => ?_⟩, ⟨trivial, fun _ => ?_⟩⟩
          · show match readsSel (readers := R₀.readerCount) ls _ with
              | some tw' => RecordDatum.Agree ls _ tw'.pos
              | none => False
            rw [hysel, htw, hmv, hsl, htk]
            exact fun _ _ => rfl
          · rw [ho, htk, hmv, hsl, htk, hsel _ _ (le_of_eq htwl)]
            exact agreeS_refl _ _
          · rw [ho, hdk, hsl, hdk]
            exact agreeS_refl _ _
        · have hleg' : occReadLeg carries f g = false := by simpa using hleg
          have hor2 : (occReadNode carries f g || occReadLeg carries f g) = false := by rw [hor', hleg']; rfl
          obtain ⟨hf, hg⟩ := flowHypsL_comp_split ρ f g hor2 vb tb y t σ h
          have V := flowValL_of_hyps couponLettersL y t f ρ vb tb σ htf hV.1 hf
          have hlet := V.1.trans hfg
          exact ⟨_, V.1, posWit_of_flowHyps couponLettersL y t f ρ vb tb σ htf hV.1 hf,
            posWit_of_flowHyps couponLettersL y t g ρ _ _ _ htg hV.2 (hg hlet)⟩
  | .tensor f g, ρ, vb, tb, σ, htyp, hV, h => by
      have hnv := nVars_tensor f g
      have hnt := nTurns_tensor X ws letterCup f g
      have et : ((t.drop tb).take (nTurns X ws letterCup (.tensor f g))).take
          (nTurns X ws letterCup f) = (t.drop tb).take (nTurns X ws letterCup f) := by rw [hnt, take_loc]
      have et2 : ((t.drop tb).take (nTurns X ws letterCup (.tensor f g))).drop
          (nTurns X ws letterCup f) = (t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) := by
        rw [hnt, drop_loc]
      obtain ⟨hf, hg⟩ := flowHypsL_tensor_split ρ f g vb tb y t σ h
      have V := flowValL_of_hyps couponLettersL y t f _ vb tb _ htyp.1 hV.1 hf
      have hlf : (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF (permLift (outP g) ρ) f vb tb y t
          (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f)))).length = (outLettersC X ws f).length := by
        have := congrArg List.length V.1
        simpa [TSel.letters] using this
      simp only [PosWit]
      rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, et, et2, flowAt_tensor, ← hlf, List.take_left' rfl,
        List.drop_left' rfl]
      exact ⟨posWit_of_flowHyps couponLettersL y t f _ vb tb _ htyp.1 hV.1 hf,
        posWit_of_flowHyps couponLettersL y t g ρ _ _ _ htyp.2 hV.2 hg⟩

end Witness

section Unique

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
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **Every compatible turn tuple is the turn tuple of the chains with share steps, off the summed letters**: for a
closed compressed expression typed by letters, whose tables have their values, pass the letters they continue and
carry their turn slots, whose caps read their slots or have summed letters only and whose crossings pass unsummed
letters, at a text tuple in range and a turn tuple of the right length compatible with it at the right lift `ρ`, the
turn tuple is `flowTurnsS Ch y` for every family `Ch` of chains with share steps of the turn coordinates whose starts
are read unsummed. -/
theorem eq_flowTurnsS_of_compatibleSm (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c) (hC : CapsReadSm sm X ws letterCup c)
    (hX : CrossMask sm X ws passes c) (hin : inLettersC X ws c = []) (hout : outLettersC X ws c = []) (ρ : H)
    (Ch : ℕ → ℕ × List (Option FlowStep × Bool)) (hCh : ChainsOKS sm X ws letterCup passes tabTurns c Ch)
    (hvar : StartsUnsummedS sm X ws letterCup c Ch) (y t : List (Fin d)) (hy : ReadsRange c y)
    (ht : t.length = (wordCoords ws X (turnCoords X letterCup ws) c).length)
    (hc : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t []) :
    flowTurnsS T code act inProgram outP X ws letterCup ρ c Ch y = t := by
  have ht' : t.length = nTurns X ws letterCup c := ht
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rcases t with _ | ⟨a, _⟩
    · simp [flowTurnsS]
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
  have hW := posWit_of_flowHyps (sm := sm) couponLettersL y t c ρ 0 0 [] htyp hV hH
  have V := flowValL_of_hyps couponLettersL y t c ρ 0 0 [] htyp hV hH
  have hnil : flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 y t [] = [] := by
    have := congrArg List.length (V.1.trans hout)
    simpa [TSel.letters] using this
  rw [hyl, htl, hnil] at hW
  exact flowTurnsS_eq_of_posWitSm hsmD c htyp hP hC hX hin ρ Ch hCh hvar y t hy ht' hW

/-- **The turn slots are anchored along chains with share steps, off the summed letters** (Lemma
14.46): as `anchoredCL_of_chains`, under caps reading their slots or having summed letters only and crossings passing
unsummed letters, with a family of chains with share steps of the turn coordinates whose starts are read unsummed. -/
theorem anchoredCL_of_chainsSm (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c) (hC : CapsReadSm sm X ws letterCup c)
    (hX : CrossMask sm X ws passes c) (hin : inLettersC X ws c = []) (hout : outLettersC X ws c = []) (ρ : H)
    (Ch : ℕ → ℕ × List (Option FlowStep × Bool)) (hCh : ChainsOKS sm X ws letterCup passes tabTurns c Ch)
    (hvar : StartsUnsummedS sm X ws letterCup c Ch) :
    T.AnchoredCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF (fun _ _ _ => []) ρ c := by
  intro y t t' ht ht' hy hc hc' _
  rw [← eq_flowTurnsS_of_compatibleSm couponLettersL hsmD c htyp hV hP hC hX hin hout ρ Ch hCh hvar y t hy ht hc,
    ← eq_flowTurnsS_of_compatibleSm couponLettersL hsmD c htyp hV hP hC hX hin hout ρ Ch hCh hvar y t' hy ht' hc']

end Unique

end SymPlGH.Paper.Section14Record
