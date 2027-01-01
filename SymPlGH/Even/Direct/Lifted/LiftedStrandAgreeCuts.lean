module

public import SymPlGH.Even.Direct.Lifted.LiftedStrandCompatCuts
public import SymPlGH.Even.Direct.StrandAgreeCuts
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandAgree

/-!
# Two readings at a lift agree along the strands off the cut pairs of the circles

Lemma 14.34, read in the labelled frame. As
`LiftedLetters.agree_flowL`, off given pairs of caps: two readings at one right lift compatible off the pairs with the
same occurrence values agree along the links off the pairs (`LiftedLetters.agree_flowFL`), the diagonal links of the
pairs dropped (`strandStepsF`), and the agreement propagates along their paths (`LiftedLetters.agreeNodeL_eqvGenF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter Word dualLetter portWordAt PosSrc
  inLettersC outLettersC LetTyped outOrigins strandSteps strandStepsF turnDiagPairs turnDiagPairsF TabSrcOK TableShape
  TablesShape StrandLinkF
  AgreeNode agree_iff_of_eq agree_shiftTurn getD_map_occOut getD_append_occOut posOf_append_of loc_take loc_drop
  take_loc drop_loc slotVal_loc flowHyps_split_vars varKinds_append_right length_inLettersC mem_of_getD_ne
  inp_lt_shape length_outOrigins_shape)

namespace LiftedLetters

/-! ## Agreement at two readings at a lift -/

section AgreeL

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (occVal : ℕ → Fin d) (free : List ℕ)

/-- **The hypotheses of a reading at a right lift** of a compressed expression whose variables start at `vb` and whose
turn slots start at `tb`: its input carries the letters of its input, its occurrence variables hold the values of
`occVal`, its reader values are in range, and the reading is compatible at the lift. -/
def FlowHypsFL (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount) : Prop :=
  TSel.letters σ = inLettersC X ws c ∧ vb + nVars c ≤ y.length ∧
    (∀ i a, (CExpr.varKinds c)[i]? = some (some a) → slotVal y (vb + i) < R₀.readerCount a) ∧
    (∀ i, (CExpr.varKinds c)[i]? = some none → y[vb + i]? = some (occVal (vb + i))) ∧
    tb + nTurns X ws letterCup c ≤ t.length ∧
    T.StrandCompatibleCFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free ρ c tb
      ((y.drop vb).take (nVars c)) ((t.drop tb).take (nTurns X ws letterCup c)) σ

/-- **Two readings at a right lift agree along the strands**: both carry the letters of the output, the positions at
the output agree where their origins agree (and conversely, off the outputs of the occurrences), and the two origins of
every link agree together. -/
def FlowAgreeFL (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (y' t' : List (Fin d)) (σ' : TSel R₀.readerCount) : Prop :=
  TSel.letters (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c ((y.drop vb).take (nVars c))
      ((t.drop tb).take (nTurns X ws letterCup c)) σ) = outLettersC X ws c ∧
    TSel.letters (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c
      ((y'.drop vb).take (nVars c)) ((t'.drop tb).take (nTurns X ws letterCup c)) σ') = outLettersC X ws c ∧
    (∀ k < (outLettersC X ws c).length,
      PosSrc.Agree y t σ y' t' σ' ((outOrigins X ws letterCup tabOrig c vb tb).getD k .occOut) →
      R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c ((y.drop vb).take (nVars c))
          ((t.drop tb).take (nTurns X ws letterCup c)) σ) k =
        R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c
          ((y'.drop vb).take (nVars c)) ((t'.drop tb).take (nTurns X ws letterCup c)) σ') k) ∧
    (∀ k < (outLettersC X ws c).length, (outOrigins X ws letterCup tabOrig c vb tb).getD k .occOut ≠ .occOut →
      R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c ((y.drop vb).take (nVars c))
          ((t.drop tb).take (nTurns X ws letterCup c)) σ) k =
        R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c
          ((y'.drop vb).take (nVars c)) ((t'.drop tb).take (nTurns X ws letterCup c)) σ') k →
      PosSrc.Agree y t σ y' t' σ' ((outOrigins X ws letterCup tabOrig c vb tb).getD k .occOut)) ∧
    ∀ p ∈ strandStepsF X ws letterCup carries tabOrig tabSteps free c vb tb,
      (PosSrc.Agree y t σ y' t' σ' p.1 ↔ PosSrc.Agree y t σ y' t' σ' p.2)

variable {T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig tabSteps occVal free}

/-- Two readings at a lift agree along the strands of an identity. -/
theorem flowAgreeFL_identity (ρ : H) (q : ℕ × Bool) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (y' t' : List (Fin d)) (σ' : TSel R₀.readerCount)
    (h : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
      (.identity q) vb tb y t σ)
    (h' : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
      (.identity q) vb tb y' t' σ') :
    T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ
      (.identity q) vb tb y t σ y' t' σ' := by
  have ho : ∀ k < (outLettersC X ws (.identity (S := R₀.signature) q)).length,
      (outOrigins X ws letterCup tabOrig (.identity q) vb tb).getD k .occOut = .inp k := by
    intro k hk
    simp only [outLettersC, List.length_map] at hk
    simp [outOrigins, List.getD_eq_getElem?_getD, hk]
  refine ⟨h.1, h'.1, fun k hk ha => ?_, fun k hk _ he => ?_, fun p hp => by simp [strandStepsF] at hp⟩
  · rw [ho k hk] at ha
    exact ha.2
  · rw [ho k hk]
    exact ⟨by simp, he⟩

/-- Two readings at a lift agree along the strands of an occurrence. -/
theorem flowAgreeFL_occ (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (ρ : H) (k : Fin R₀.signature.coupons) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (y' t' : List (Fin d)) (σ' : TSel R₀.readerCount)
    (h : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ (.occ k)
      vb tb y t σ)
    (h' : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ (.occ k)
      vb tb y' t' σ') :
    T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ (.occ k)
      vb tb y t σ y' t' σ' := by
  have ho : ∀ j, (outOrigins X ws letterCup tabOrig (.occ (S := R₀.signature) k) vb tb).getD j .occOut = .occOut := by
    intro j
    simp only [outOrigins, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  refine ⟨couponLettersL ρ k _ σ h.1, couponLettersL ρ k _ σ' h'.1, fun j _ ha => ?_,
    fun j _ hne => absurd (ho j) hne, fun p hp => by simp [strandStepsF] at hp⟩
  rw [ho j] at ha
  exact absurd rfl ha.1

/-- Two readings at a lift agree along the strands of a selection. -/
theorem flowAgreeFL_select (ρ : H) (ls : List (Fin R₀.letters)) (vb tb : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount) (y' t' : List (Fin d)) (σ' : TSel R₀.readerCount)
    (h : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
      (.select ls) vb tb y t σ)
    (h' : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
      (.select ls) vb tb y' t' σ') :
    T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ
      (.select ls) vb tb y t σ y' t' σ' := by
  have nv : nVars (CExpr.select (S := R₀.signature) ls) = ls.length := by simp [nVars, CExpr.varKinds]
  -- the reader layer at a reading
  have read : ∀ (yy tt : List (Fin d)) (ss : TSel R₀.readerCount),
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ (.select ls)
        vb tb yy tt ss →
      ∃ tw : TSel R₀.readerCount, T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.select ls)
          ((yy.drop vb).take (nVars (CExpr.select (S := R₀.signature) ls)))
          ((tt.drop tb).take (nTurns X ws letterCup (.select ls))) ss = tw ∧ tw.letters = ls ∧
        (∀ j < ls.length, R₀.posOf tw j = slotVal yy (vb + j)) ∧
          ∀ j < ls.length, R₀.posOf ss j = slotVal yy (vb + j) := by
    intro yy tt ss hh
    have hlen : ss.length = ls.length := by
      have := congrArg List.length hh.1
      simpa [inLettersC] using this
    have hc := hh.2.2.2.2.2
    simp only [StrandCompatibleCFL] at hc
    cases hrl : readsSel (readers := R₀.readerCount) ls
        ((yy.drop vb).take (nVars (CExpr.select (S := R₀.signature) ls))) with
    | none => simp only [hrl] at hc
    | some tw =>
        simp only [hrl] at hc
        have hp : ∀ j < ls.length, tw.pos j = slotVal yy (vb + j) := fun j hj => by
          rw [pos_of_readsSel _ _ tw hrl j hj, slotPos_eq_slotVal, slotVal_loc yy vb _ (by rw [nv]; exact hj)]
        refine ⟨tw, ?_, letters_of_readsSel _ _ tw hrl, fun j hj => hp j hj, fun j hj => ?_⟩
        · simp only [flowCL, hrl, Option.map_some, Option.getD_some]
          rw [List.drop_eq_nil_of_le (le_of_eq hlen), List.append_nil]
        · rw [posOf_eq_pos, hc j hj, hp j hj]
  obtain ⟨tw, hF, hl, hpos, hσ⟩ := read y t σ h
  obtain ⟨tw', hF', hl', hpos', hσ'⟩ := read y' t' σ' h'
  have ho : ∀ j < ls.length, (outOrigins X ws letterCup tabOrig (.select ls) vb tb).getD j .occOut = .var (vb + j) := by
    intro j hj
    simp [outOrigins, List.getD_eq_getElem?_getD, hj]
  refine ⟨by rw [hF, hl]; rfl, by rw [hF', hl']; rfl, fun j hj ha => ?_, fun j hj _ he => ?_, fun p hp => ?_⟩
  · simp only [outLettersC] at hj
    rw [ho j hj] at ha
    rw [hF, hF', hpos j hj, hpos' j hj]
    exact ha.2
  · simp only [outLettersC] at hj
    rw [ho j hj]
    rw [hF, hF', hpos j hj, hpos' j hj] at he
    exact ⟨by simp, he⟩
  · simp only [strandStepsF, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    exact agree_iff_of_eq (by simp) (by simp) (hσ j hj).symm (hσ' j hj).symm

/-- Two readings at a lift agree along the strands of a read. -/
theorem flowAgreeFL_read (ρ : H) (a : Fin R₀.letters) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (y' t' : List (Fin d)) (σ' : TSel R₀.readerCount)
    (h : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ (.read a)
      vb tb y t σ)
    (h' : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ (.read a)
      vb tb y' t' σ') :
    T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ (.read a)
      vb tb y t σ y' t' σ' := by
  have read : ∀ (yy tt : List (Fin d)) (ss : TSel R₀.readerCount),
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ (.read a) vb
        tb yy tt ss →
      TSel.letters (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.read a)
          ((yy.drop vb).take (nVars (CExpr.read (S := R₀.signature) a)))
          ((tt.drop tb).take (nTurns X ws letterCup (.read a))) ss) = [a] ∧
        R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.read a)
          ((yy.drop vb).take (nVars (CExpr.read (S := R₀.signature) a)))
          ((tt.drop tb).take (nTurns X ws letterCup (.read a))) ss) 0 = slotVal yy vb ∧
        R₀.posOf ss 0 = slotVal yy vb := by
    intro yy tt ss hh
    have hn : nVars (CExpr.read (S := R₀.signature) a) = 1 := rfl
    have hvb : vb < yy.length := by have := hh.2.1; rw [hn] at this; omega
    have hY : (yy.drop vb).take (nVars (CExpr.read (S := R₀.signature) a)) = [yy[vb]] := by
      rw [hn, List.drop_eq_getElem_cons hvb]
      rfl
    have hsv : slotVal yy vb = (yy[vb]).val := by simp [slotVal, List.getElem?_eq_getElem hvb]
    have hlt : (yy[vb]).val < R₀.readerCount a := by
      have := hh.2.2.1 0 a rfl
      rw [Nat.add_zero, hsv] at this
      exact this
    have hc := hh.2.2.2.2.2
    rw [hY] at hc
    simp only [StrandCompatibleCFL, List.head?_cons] at hc
    have hF : T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.read a)
        ((yy.drop vb).take (nVars (CExpr.read (S := R₀.signature) a)))
        ((tt.drop tb).take (nTurns X ws letterCup (.read a))) ss = [⟨a, ⟨(yy[vb]).val, hlt⟩⟩] := by
      rw [hY]
      simp only [flowCL, readsSel, hlt, ↓reduceDIte, Option.map_some, Option.getD_some]
    refine ⟨by rw [hF]; rfl, by rw [hF, hsv]; rfl, by rw [posOf_eq_pos, hc, hsv]⟩
  obtain ⟨hl, hF, hσ⟩ := read y t σ h
  obtain ⟨hl', hF', hσ'⟩ := read y' t' σ' h'
  refine ⟨hl, hl', fun k hk ha => ?_, fun k hk _ he => ?_, fun p hp => ?_⟩
  · simp only [outLettersC, List.length_singleton, Nat.lt_one_iff] at hk
    subst hk
    rw [hF, hF']
    exact ha.2
  · simp only [outLettersC, List.length_singleton, Nat.lt_one_iff] at hk
    subst hk
    rw [hF, hF'] at he
    exact ⟨by simp [outOrigins], he⟩
  · simp only [strandStepsF, List.mem_singleton] at hp
    subst hp
    exact agree_iff_of_eq (by simp) (by simp) hσ.symm hσ'.symm

/-- Two readings at a lift agree along the strands of a cup. -/
theorem flowAgreeFL_cup (ρ : H) (q : ℕ × Bool) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (y' t' : List (Fin d)) (σ' : TSel R₀.readerCount)
    (h : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ (.cup q)
      vb tb y t σ)
    (h' : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ (.cup q)
      vb tb y' t' σ') :
    T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ (.cup q)
      vb tb y t σ y' t' σ' := by
  have hL : ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf).length =
      nTurns X ws letterCup (.cup q) := by
    rw [nTurns_cup]; simp [SymPlGH.Record.Direct.length_dualWord]
  have read : ∀ (yy tt : List (Fin d)) (ss : TSel R₀.readerCount),
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ (.cup q) vb
        tb yy tt ss →
      TSel.letters (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.cup q)
          ((yy.drop vb).take (nVars (CExpr.cup (S := R₀.signature) q)))
          ((tt.drop tb).take (nTurns X ws letterCup (.cup q))) ss) = outLettersC X ws (.cup q) ∧
        (∀ i < nTurns X ws letterCup (.cup q),
          R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.cup q)
            ((yy.drop vb).take (nVars (CExpr.cup (S := R₀.signature) q)))
            ((tt.drop tb).take (nTurns X ws letterCup (.cup q))) ss) i = slotVal tt (tb + i)) ∧
        ∀ i < (portWordAt ws q).length, slotVal tt (tb + i) =
          slotVal tt (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i)) := by
    intro yy tt ss hh
    have hc := hh.2.2.2.2.2
    simp only [StrandCompatibleCFL] at hc
    cases hrl : readsSel (readers := R₀.readerCount)
        ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf)
        ((tt.drop tb).take (nTurns X ws letterCup (.cup q))) with
    | none => simp only [hrl] at hc
    | some tw =>
        simp only [hrl] at hc
        have hF : T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.cup q)
            ((yy.drop vb).take (nVars (CExpr.cup (S := R₀.signature) q)))
            ((tt.drop tb).take (nTurns X ws letterCup (.cup q))) ss = tw := by
          simp only [flowCL, hrl, Option.getD_some]
        have hp : ∀ i < nTurns X ws letterCup (.cup q), tw.pos i = slotVal tt (tb + i) := fun i hi => by
          rw [pos_of_readsSel _ _ tw hrl i (hL ▸ hi), slotPos_eq_slotVal, slotVal_loc tt tb _ hi]
        have hT := nTurns_cup X ws letterCup q
        refine ⟨by rw [hF, letters_of_readsSel _ _ tw hrl]; rfl, fun i hi => by rw [hF, posOf_eq_pos]; exact hp i hi,
          fun i hi => ?_⟩
        rw [← hp i (by omega), ← hp _ (by omega)]
        exact hc i hi
  obtain ⟨hl, hpos, hdiag⟩ := read y t σ h
  obtain ⟨hl', hpos', hdiag'⟩ := read y' t' σ' h'
  have hlen : (outLettersC X ws (.cup (S := R₀.signature) q)).length = nTurns X ws letterCup (.cup q) := by
    rw [← hL]; rfl
  have ho : ∀ i < nTurns X ws letterCup (.cup q),
      (outOrigins X ws letterCup tabOrig (.cup q) vb tb).getD i .occOut = .turn (tb + i) := by
    intro i hi
    rw [nTurns_cup] at hi
    simp [outOrigins, List.getD_eq_getElem?_getD, hi]
  refine ⟨hl, hl', fun i hi ha => ?_, fun i hi _ he => ?_, fun p hp => ?_⟩
  · rw [hlen] at hi
    rw [ho i hi] at ha
    rw [hpos i hi, hpos' i hi]
    exact ha.2
  · rw [hlen] at hi
    rw [ho i hi]
    rw [hpos i hi, hpos' i hi] at he
    exact ⟨by simp, he⟩
  · simp only [strandStepsF, turnDiagPairs, List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact agree_iff_of_eq (by simp) (by simp) (hdiag i hi) (hdiag' i hi)

/-- Two readings at a lift agree along the strands of a cap. -/
theorem flowAgreeFL_cap (ρ : H) (q : ℕ × Bool) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (y' t' : List (Fin d)) (σ' : TSel R₀.readerCount)
    (h : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ (.cap q)
      vb tb y t σ)
    (h' : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ (.cap q)
      vb tb y' t' σ') :
    T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ (.cap q)
      vb tb y t σ y' t' σ' := by
  by_cases h0 : turnCoords X letterCup ws (.cap q) = []
  · refine ⟨rfl, rfl, fun k hk => absurd hk (by simp [outLettersC]), fun k hk => absurd hk (by simp [outLettersC]),
      fun p hp => ?_⟩
    simp only [strandStepsF, h0, ↓reduceIte, List.not_mem_nil] at hp
  have hl : ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf).length =
      (portWordAt ws q).length + (portWordAt ws q).length := by
    simp [SymPlGH.Record.Direct.length_dualWord]
  have read : ∀ (yy tt : List (Fin d)) (ss : TSel R₀.readerCount),
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ (.cap q) vb
        tb yy tt ss →
      (∀ i < (portWordAt ws q).length + (portWordAt ws q).length, R₀.posOf ss i = slotVal tt (tb + i)) ∧
      ∀ i < (portWordAt ws q).length, tb + i ∉ free → slotVal tt (tb + i) =
        slotVal tt (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i)) := by
    intro yy tt ss hh
    have hc := hh.2.2.2.2.2
    simp only [StrandCompatibleCFL, h0, ↓reduceIte] at hc
    cases hrl : readsSel (readers := R₀.readerCount)
        ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf)
        ((tt.drop tb).take (nTurns X ws letterCup (.cap q))) with
    | none => simp only [hrl] at hc
    | some tw =>
        simp only [hrl] at hc
        obtain ⟨hag, hdiag⟩ := hc
        have hle := readsSel_length_le _ _ tw hrl
        have hp : ∀ i < (portWordAt ws q).length + (portWordAt ws q).length, tw.pos i = slotVal tt (tb + i) := by
          intro i hi
          have hiτ : i < ((tt.drop tb).take (nTurns X ws letterCup (.cap q))).length := by rw [hl] at hle; omega
          have hin : i < nTurns X ws letterCup (.cap q) := lt_of_lt_of_le hiτ (List.length_take_le _ _)
          rw [pos_of_readsSel _ _ tw hrl i (by rw [hl]; exact hi), slotPos_eq_slotVal, slotVal_loc tt tb _ hin]
        refine ⟨fun i hi => ?_, fun i hi hfree => ?_⟩
        · rw [posOf_eq_pos, hag i (by rw [hl]; exact hi), hp i hi]
        · rw [← hp i (by omega), ← hp _ (by omega)]
          exact hdiag i hi hfree
  obtain ⟨hpos, hd⟩ := read y t σ h
  obtain ⟨hpos', hd'⟩ := read y' t' σ' h'
  refine ⟨rfl, rfl, fun k hk => absurd hk (by simp [outLettersC]), fun k hk => absurd hk (by simp [outLettersC]),
    fun p hp => ?_⟩
  simp only [strandStepsF, h0, ↓reduceIte, turnDiagPairsF, List.mem_append, List.mem_map, List.mem_range,
    List.mem_filter, decide_eq_true_eq] at hp
  rcases hp with ⟨i, hi, rfl⟩ | ⟨i, ⟨hi, hfree⟩, rfl⟩
  · exact agree_iff_of_eq (by simp) (by simp) (hpos i hi).symm (hpos' i hi).symm
  · exact agree_iff_of_eq (by simp) (by simp) (hd i hi hfree) (hd' i hi hfree)

/-- Two readings at a lift agree along the strands of a table when the tables agree. -/
theorem flowAgreeFL_table (ρ : H) (l : ℕ) (s t₀ : ℕ × Bool)
    (hT : TableAgreeL X ws letterCup tabC tabF tabOrig tabSteps l s t₀) (vb tb : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount) (y' t' : List (Fin d)) (σ' : TSel R₀.readerCount)
    (h : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
      (.table l s t₀) vb tb y t σ)
    (h' : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
      (.table l s t₀) vb tb y' t' σ') :
    T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ
      (.table l s t₀) vb tb y t σ y' t' σ' := by
  obtain ⟨⟨-, hsrc, hstep⟩, H⟩ := hT
  have hτ : ((t.drop tb).take (nTurns X ws letterCup (.table l s t₀))).length =
      nTurns X ws letterCup (.table l s t₀) := by
    have := h.2.2.2.2.1; simp; omega
  have hτ' : ((t'.drop tb).take (nTurns X ws letterCup (.table l s t₀))).length =
      nTurns X ws letterCup (.table l s t₀) := by
    have := h'.2.2.2.2.1; simp; omega
  obtain ⟨hl1, hl2, hC3, hC4, hC5⟩ := H ρ _ _ σ σ' h.1 h'.1 hτ hτ' h.2.2.2.2.2 h'.2.2.2.2.2
  have ho : ∀ k, (outOrigins X ws letterCup tabOrig (.table l s t₀) vb tb).getD k .occOut =
      PosSrc.shiftTurn tb ((tabOrig l s t₀).getD k .occOut) := fun k =>
    getD_map_occOut _ rfl _ k
  have hok : ∀ k, TabSrcOK X ws letterCup l s t₀ ((tabOrig l s t₀).getD k .occOut) := by
    intro k
    simp only [List.getD_eq_getElem?_getD]
    cases hk : (tabOrig l s t₀)[k]? with
    | none => trivial
    | some o => exact hsrc o (List.mem_of_getElem? hk)
  refine ⟨hl1, hl2, fun k hk ha => ?_, fun k hk hne he => ?_, fun p hp => ?_⟩
  all_goals try simp only [outLettersC, List.length_map] at hk
  · rw [ho k, agree_shiftTurn l s t₀ tb (hok k)] at ha
    exact hC3 k hk ha
  · rw [ho k] at hne ⊢
    rw [agree_shiftTurn l s t₀ tb (hok k)]
    exact hC4 k hk (fun e => hne (by rw [e]; rfl)) he
  · simp only [strandStepsF, List.mem_map] at hp
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    rw [agree_shiftTurn l s t₀ tb (hstep p₀ hp₀).1, agree_shiftTurn l s t₀ tb (hstep p₀ hp₀).2]
    exact hC5 p₀ hp₀

/-- **An occurrence read at its output at a lift** carries the slots of its output reader layer. -/
theorem flowAgreeFL_occRead (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (ρ : H) (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hnc : carries k = false)
    (htyp : R₀.signature.output k = ls) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (y' t' : List (Fin d)) (σ' : TSel R₀.readerCount)
    (h : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
      (.comp (.occ k) (.select ls)) vb tb y t σ)
    (h' : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
      (.comp (.occ k) (.select ls)) vb tb y' t' σ') :
    T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ
      (.comp (.occ k) (.select ls)) vb tb y t σ y' t' σ' := by
  have nsel : nVars (CExpr.select (S := R₀.signature) ls) = ls.length := by simp [nVars, CExpr.varKinds]
  have nocc : nVars (CExpr.occ (S := R₀.signature) k) = 1 := rfl
  have hk : ∀ j (hj : j < ls.length),
      (CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k) (.select ls)))[1 + j]? = some (some ls[j]) := by
    intro j hj
    rw [show CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k) (.select ls)) =
      CExpr.varKinds (CExpr.occ (S := R₀.signature) k) ++ CExpr.varKinds (CExpr.select (S := R₀.signature) ls)
        from rfl, ← nocc, varKinds_append_right]
    simp [CExpr.varKinds, hj]
  have read : ∀ (yy tt : List (Fin d)) (ss : TSel R₀.readerCount),
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
        (.comp (.occ k) (.select ls)) vb tb yy tt ss →
      ∃ tw : TSel R₀.readerCount, T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
          (.comp (.occ k) (.select ls))
          ((yy.drop vb).take (nVars (CExpr.comp (S := R₀.signature) (.occ k) (.select ls))))
          ((tt.drop tb).take (nTurns X ws letterCup (.comp (.occ k) (.select ls)))) ss = tw ∧
        tw.letters = ls ∧ ∀ j < ls.length, R₀.posOf tw j = slotVal yy (vb + 1 + j) := by
    intro yy tt ss hh
    have hl := hh.2.1
    rw [nVars_comp, nocc, nsel] at hl
    obtain ⟨tw, htw⟩ := readsSel_isSome (readers := R₀.readerCount) ls ((yy.drop (vb + 1)).take ls.length)
      (by simp; omega) fun j hj => by
        rw [slotVal_loc yy (vb + 1) _ hj]
        have := hh.2.2.1 (1 + j) _ (hk j hj)
        rwa [← Nat.add_assoc] at this
    have hd : ((yy.drop vb).take (nVars (CExpr.comp (S := R₀.signature) (.occ k) (.select ls)))).drop 1 =
        (yy.drop (vb + 1)).take ls.length := by
      rw [nVars_comp, nocc, nsel, drop_loc]
    have hcl : ∀ g : RT.Perms, (couponOutL ρ k g ss).length = ls.length := by
      intro g
      have := congrArg List.length (couponLettersL ρ k g ss hh.1)
      simp only [TSel.letters, List.length_map] at this
      rw [this, htyp]
    refine ⟨tw, ?_, letters_of_readsSel _ _ tw htw, fun j hj => ?_⟩
    · simp only [flowCL]
      rw [nocc, hd, htw]
      simp only [Option.map_some, Option.getD_some]
      rw [List.drop_eq_nil_of_le (le_of_eq (hcl _)), List.append_nil]
    · rw [posOf_eq_pos, pos_of_readsSel _ _ tw htw j hj, slotPos_eq_slotVal, slotVal_loc yy (vb + 1) _ hj]
  obtain ⟨tw, hF, hlt, hpos⟩ := read y t σ h
  obtain ⟨tw', hF', hlt', hpos'⟩ := read y' t' σ' h'
  have ho : ∀ j < ls.length,
      (outOrigins X ws letterCup tabOrig (.comp (.occ k) (.select ls)) vb tb).getD j .occOut = .var (vb + 1 + j) := by
    intro j hj
    simp only [outOrigins]
    rw [getD_map_occOut _ rfl]
    simp [List.getD_eq_getElem?_getD, hj, PosSrc.through, nocc]
  have hlet : outLettersC X ws (.comp (S := R₀.signature) (.occ k) (.select ls)) = ls := rfl
  refine ⟨by rw [hF, hlt]; rfl, by rw [hF', hlt']; rfl, fun j hj ha => ?_, fun j hj _ he => ?_, fun p hp => ?_⟩
  · rw [hlet] at hj
    rw [ho j hj] at ha
    rw [hF, hF', hpos j hj, hpos' j hj]
    exact ha.2
  · rw [hlet] at hj
    rw [ho j hj]
    rw [hF, hF', hpos j hj, hpos' j hj] at he
    exact ⟨by simp, he⟩
  · simp [strandStepsF, occReadNode, hnc] at hp

/-- **A decoder read at its output beside the identity of its leg at a lift** (Lemma 14.37) carries the slots of its
reader layer at the outputs but the leg; the leg keeps the position the decoder writes, an output of an occurrence,
and the strands of the decoder have no link. -/
theorem flowAgreeFL_occReadLeg (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (ρ : H) (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (w : ℕ × Bool)
    (htyp : R₀.signature.output k = ls ++ (portWordAt ws w).map X.letterOf) (vb tb : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount) (y' t' : List (Fin d)) (σ' : TSel R₀.readerCount)
    (h : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
      (.comp (.occ k) (.tensor (.select ls) (.identity w))) vb tb y t σ)
    (h' : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
      (.comp (.occ k) (.tensor (.select ls) (.identity w))) vb tb y' t' σ') :
    T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ
      (.comp (.occ k) (.tensor (.select ls) (.identity w))) vb tb y t σ y' t' σ' := by
  have nsel : nVars (CExpr.select (S := R₀.signature) ls) = ls.length := by simp [nVars, CExpr.varKinds]
  have nocc : nVars (CExpr.occ (S := R₀.signature) k) = 1 := rfl
  have nleg : nVars (CExpr.tensor (S := R₀.signature) (.select ls) (.identity w)) = ls.length := by
    rw [nVars_tensor, nsel]; rfl
  have nall : nVars (CExpr.comp (S := R₀.signature) (.occ k) (.tensor (.select ls) (.identity w))) =
      1 + ls.length := by rw [nVars_comp, nocc, nleg]
  have hk : ∀ j (hj : j < ls.length), (CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k)
      (.tensor (.select ls) (.identity w))))[1 + j]? = some (some ls[j]) := by
    intro j hj
    rw [show CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k) (.tensor (.select ls) (.identity w))) =
      CExpr.varKinds (CExpr.occ (S := R₀.signature) k) ++
        CExpr.varKinds (CExpr.tensor (S := R₀.signature) (.select ls) (.identity w)) from rfl,
      ← nocc, varKinds_append_right]
    simp [CExpr.varKinds, hj]
  have read : ∀ (yy tt : List (Fin d)) (ss : TSel R₀.readerCount),
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
        (.comp (.occ k) (.tensor (.select ls) (.identity w))) vb tb yy tt ss →
      ∃ tw τ : TSel R₀.readerCount, T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
          (.comp (.occ k) (.tensor (.select ls) (.identity w)))
          ((yy.drop vb).take (nVars (CExpr.comp (S := R₀.signature) (.occ k) (.tensor (.select ls) (.identity w)))))
          ((tt.drop tb).take (nTurns X ws letterCup (.comp (.occ k) (.tensor (.select ls) (.identity w))))) ss =
          tw ++ τ ∧ tw.letters = ls ∧ τ.letters = (portWordAt ws w).map X.letterOf ∧
        ∀ j < ls.length, R₀.posOf tw j = slotVal yy (vb + 1 + j) := by
    intro yy tt ss hh
    have hl := hh.2.1
    rw [nall] at hl
    obtain ⟨tw, htw⟩ := readsSel_isSome (readers := R₀.readerCount) ls ((yy.drop (vb + 1)).take ls.length)
      (by simp; omega) fun j hj => by
        rw [slotVal_loc yy (vb + 1) _ hj]
        have := hh.2.2.1 (1 + j) _ (hk j hj)
        rwa [← Nat.add_assoc] at this
    have hd : ((yy.drop vb).take (nVars (CExpr.comp (S := R₀.signature) (.occ k)
        (.tensor (.select ls) (.identity w))))).drop 1 = (yy.drop (vb + 1)).take ls.length := by
      rw [nall, drop_loc]
    set O := couponOutL ρ k (topCL code act inProgram outP (.occ k) (((yy.drop vb).take
      (nVars (CExpr.comp (S := R₀.signature) (.occ k) (.tensor (.select ls) (.identity w))))).take 1) ρ) ss with hO
    have hlet : O.letters = ls ++ (portWordAt ws w).map X.letterOf := by
      rw [hO, couponLettersL ρ k _ ss hh.1, htyp]
    refine ⟨tw, O.drop ls.length, ?_, letters_of_readsSel _ _ tw htw, ?_, fun j hj => ?_⟩
    · simp only [flowCL]
      rw [nocc, hd, ← hO]
      simp only [nsel, inLen, List.take_take, min_self, topCL_identity, T.moveSel_one, List.drop_take, Nat.sub_self,
        List.take_zero, htw, Option.map_some, Option.getD_some, List.append_nil]
    · rw [TSel.letters_drop, hlet, List.drop_left' (by simp)]
    · rw [posOf_eq_pos, pos_of_readsSel _ _ tw htw j hj, slotPos_eq_slotVal, slotVal_loc yy (vb + 1) _ hj]
  obtain ⟨tw, τ, hF, htl, hτ, hpos⟩ := read y t σ h
  obtain ⟨tw', τ', hF', htl', hτ', hpos'⟩ := read y' t' σ' h'
  have hA : ∀ (tw₀ τ₀ : TSel R₀.readerCount) (j : ℕ), tw₀.letters = ls → j < ls.length →
      R₀.posOf (tw₀ ++ τ₀) j = R₀.posOf tw₀ j := by
    intro tw₀ τ₀ j htl₀ hj
    have hl : tw₀.length = ls.length := by
      have := congrArg List.length htl₀
      simpa [TSel.letters] using this
    rw [posOf_eq_pos, posOf_eq_pos, TSel.pos_append_left' tw₀ τ₀ (by omega)]
  have hoL : outOrigins X ws letterCup tabOrig (.comp (.occ k) (.tensor (.select ls) (.identity w))) vb tb =
      (List.range ls.length).map (fun j => PosSrc.var (vb + 1 + j)) ++
        List.replicate (portWordAt ws w).length .occOut := by
    simp only [outOrigins, List.map_append, List.map_map, Function.comp_def]
    rw [nocc]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun j _ => rfl) ?_
    refine List.eq_replicate_iff.mpr ⟨by simp, fun b hb => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    simp only [PosSrc.through, PosSrc.shiftInp, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  have ho : ∀ j, (outOrigins X ws letterCup tabOrig (.comp (.occ k) (.tensor (.select ls) (.identity w))) vb
      tb).getD j .occOut = if j < ls.length then .var (vb + 1 + j) else .occOut := by
    intro j
    rw [hoL, List.getD_eq_getElem?_getD]
    by_cases hj : j < ls.length
    · rw [List.getElem?_append_left (by simpa using hj)]
      simp [hj]
    · rw [List.getElem?_append_right (by simpa using hj)]
      simp only [hj, ↓reduceIte, List.getElem?_replicate]
      split_ifs <;> rfl
  refine ⟨?_, ?_, fun j _ ha => ?_, fun j _ hne he => ?_, fun p hp => ?_⟩
  · rw [hF, TSel.letters_append, htl, hτ]; rfl
  · rw [hF', TSel.letters_append, htl', hτ']; rfl
  · rw [ho j] at ha
    split_ifs at ha with hj
    · rw [hF, hF', hA tw τ j htl hj, hA tw' τ' j htl' hj, hpos j hj, hpos' j hj]
      exact ha.2
    · exact absurd rfl ha.1
  · rw [ho j] at hne ⊢
    split_ifs at hne ⊢ with hj
    · rw [hF, hF', hA tw τ j htl hj, hA tw' τ' j htl' hj, hpos j hj, hpos' j hj] at he
      exact ⟨by simp, he⟩
    · exact absurd rfl hne
  · simp [strandStepsF, occReadNode, outOrigins, PosSrc.through, List.getD_eq_getElem?_getD,
      List.getElem?_replicate] at hp
    obtain ⟨⟨a, -, rfl⟩, -, h2⟩ := hp
    split_ifs at h2 <;> simp at h2

/-- **A composite agrees along its strands at a lift** when its factors do. -/
theorem flowAgreeFL_comp (ρ : H) (f g : CExpr R₀.signature)
    (hor : (occReadNode carries f g || occReadLeg carries f g) = false)
    (hfg : outLettersC X ws f = inLettersC X ws g) (vb tb : ℕ)
    (hlenf : (outOrigins X ws letterCup tabOrig f vb tb).length = (outLettersC X ws f).length)
    (y t : List (Fin d)) (σ : TSel R₀.readerCount) (y' t' : List (Fin d)) (σ' : TSel R₀.readerCount)
    (h : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
      (.comp f g) vb tb y t σ)
    (h' : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
      (.comp f g) vb tb y' t' σ')
    (IHf : ∀ σ σ' : TSel R₀.readerCount,
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ f vb tb y t σ →
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ f vb tb y' t'
        σ' →
      T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ f vb tb
        y t σ y' t' σ')
    (IHg : ∀ σ σ' : TSel R₀.readerCount,
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y t σ →
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y' t' σ' →
      T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ g
        (vb + nVars f) (tb + nTurns X ws letterCup f) y t σ y' t' σ') :
    T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ
      (.comp f g) vb tb y t σ y' t' σ' := by
  obtain ⟨hor1, hor2⟩ := Bool.or_eq_false_iff.mp hor
  have hnv := nVars_comp f g
  have hnt := nTurns_comp X ws letterCup f g
  have et : ∀ tt : List (Fin d), ((tt.drop tb).take (nTurns X ws letterCup (.comp f g))).take
      (nTurns X ws letterCup f) = (tt.drop tb).take (nTurns X ws letterCup f) := fun tt => by rw [hnt, take_loc]
  have et2 : ∀ tt : List (Fin d), ((tt.drop tb).take (nTurns X ws letterCup (.comp f g))).drop
      (nTurns X ws letterCup f) = (tt.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) :=
    fun tt => by rw [hnt, drop_loc]
  have eF : ∀ (yy tt : List (Fin d)) (ss : TSel R₀.readerCount),
      T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.comp f g)
        ((yy.drop vb).take (nVars (CExpr.comp f g))) ((tt.drop tb).take (nTurns X ws letterCup (.comp f g))) ss =
      T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ g ((yy.drop (vb + nVars f)).take (nVars g))
        ((tt.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g))
        (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f ((yy.drop vb).take (nVars f))
          ((tt.drop tb).take (nTurns X ws letterCup f)) ss) := by
    intro yy tt ss
    simp only [flowCL]
    rw [loc_take yy vb f g _ hnv, loc_drop yy vb f g _ hnv, et, et2]
  have split : ∀ (yy tt : List (Fin d)) (ss : TSel R₀.readerCount),
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ (.comp f g)
        vb tb yy tt ss →
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ f vb tb yy tt
        ss ∧
        (TSel.letters (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f
            ((yy.drop vb).take (nVars f)) ((tt.drop tb).take (nTurns X ws letterCup f)) ss) = inLettersC X ws g →
          T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ g
            (vb + nVars f) (tb + nTurns X ws letterCup f) yy tt
            (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f ((yy.drop vb).take (nVars f))
              ((tt.drop tb).take (nTurns X ws letterCup f)) ss)) := by
    intro yy tt ss ⟨hl, hlen, hr, ho, hT, hc⟩
    obtain ⟨⟨hlf, hrf, hof⟩, ⟨hlg, hrg, hog⟩⟩ :=
      flowHyps_split_vars (occVal := occVal) f g (.comp f g) rfl vb yy hlen hr ho
    simp only [StrandCompatibleCFL, hor1, hor2, Bool.or_self, Bool.false_eq_true, ite_false] at hc
    rw [loc_take yy vb f g _ hnv, loc_drop yy vb f g _ hnv, et, et2] at hc
    rw [hnt] at hT
    exact ⟨⟨hl, hlf, hrf, hof, by omega, hc.1⟩, fun hlet => ⟨hlet, by omega, hrg, hog, by omega, hc.2⟩⟩
  obtain ⟨hf, hg⟩ := split y t σ h
  obtain ⟨hf', hg'⟩ := split y' t' σ' h'
  obtain ⟨hFl, hFl', hC3f, hC4f, hC5f⟩ := IHf σ σ' hf hf'
  obtain ⟨hGl, hGl', hC3g, hC4g, hC5g⟩ := IHg _ _ (hg (hFl.trans hfg)) (hg' (hFl'.trans hfg))
  have tr : ∀ o : PosSrc, PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb) o ≠ .occOut →
      (PosSrc.Agree y t σ y' t' σ' (PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb) o) ↔
        PosSrc.Agree y t (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f
            ((y.drop vb).take (nVars f)) ((t.drop tb).take (nTurns X ws letterCup f)) σ) y' t'
          (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f ((y'.drop vb).take (nVars f))
            ((t'.drop tb).take (nTurns X ws letterCup f)) σ') o) := by
    intro o ho
    cases o with
    | inp j =>
        have hj : j < (outLettersC X ws f).length := by
          rw [← hlenf]
          by_contra hj
          apply ho
          show (outOrigins X ws letterCup tabOrig f vb tb).getD j .occOut = .occOut
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          rfl
        constructor
        · intro ha
          exact ⟨by simp, hC3f j hj ha⟩
        · intro ha
          exact hC4f j hj ho ha.2
    | turn i => exact Iff.rfl
    | var i => exact Iff.rfl
    | occOut => exact absurd rfl ho
  have hgetD : ∀ k, (outOrigins X ws letterCup tabOrig (.comp f g) vb tb).getD k .occOut =
      PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb)
        ((outOrigins X ws letterCup tabOrig g (vb + nVars f) (tb + nTurns X ws letterCup f)).getD k .occOut) :=
    fun k => getD_map_occOut _ rfl _ k
  refine ⟨by rw [eF]; exact hGl, by rw [eF]; exact hGl', fun k hk ha => ?_, fun k hk hne he => ?_, fun p hp => ?_⟩
  · rw [hgetD] at ha
    rw [eF, eF]
    have hne : PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb)
        ((outOrigins X ws letterCup tabOrig g (vb + nVars f) (tb + nTurns X ws letterCup f)).getD k .occOut) ≠
          .occOut := fun e => by rw [e] at ha; exact ha.1 rfl
    exact hC3g k hk ((tr _ hne).mp ha)
  · rw [hgetD] at hne ⊢
    rw [eF, eF] at he
    have hne' : (outOrigins X ws letterCup tabOrig g (vb + nVars f) (tb + nTurns X ws letterCup f)).getD k .occOut ≠
        .occOut := fun e => hne (by rw [e]; rfl)
    exact (tr _ hne).mpr (hC4g k hk hne' he)
  · simp only [strandStepsF, hor1, Bool.false_eq_true, ite_false, List.mem_append, List.mem_filter, List.mem_map,
      decide_eq_true_eq] at hp
    rcases hp with hp | ⟨⟨q, hq, rfl⟩, hne⟩
    · exact hC5f p hp
    · rw [tr _ hne.1, tr _ hne.2]
      exact hC5g q hq

/-- **A tensor product agrees along its strands at a lift** when its factors do, the first at the left lift of the
output of the second: the input of the first factor is moved by the top label of the second at the left lift of that
input, the same bijection at both readings. -/
theorem flowAgreeFL_tensor (ρ : H) (f g : CExpr R₀.signature) (vb tb : ℕ)
    (hlenf : (outOrigins X ws letterCup tabOrig f vb tb).length = (outLettersC X ws f).length)
    (hbound : ∀ j, PosSrc.inp j ∈ outOrigins X ws letterCup tabOrig f vb tb → j < inLen ws f)
    (hbsteps : ∀ p ∈ strandStepsF X ws letterCup carries tabOrig tabSteps free f vb tb,
      (∀ j, p.1 = .inp j → j < inLen ws f) ∧ (∀ j, p.2 = .inp j → j < inLen ws f))
    (y t : List (Fin d)) (σ : TSel R₀.readerCount) (y' t' : List (Fin d)) (σ' : TSel R₀.readerCount)
    (h : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
      (.tensor f g) vb tb y t σ)
    (h' : T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ
      (.tensor f g) vb tb y' t' σ')
    (IHf : ∀ σ σ' : TSel R₀.readerCount,
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free
        (permLift (outP g) ρ) f vb tb y t σ →
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free
        (permLift (outP g) ρ) f vb tb y' t' σ' →
      T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free
        (permLift (outP g) ρ) f vb tb y t σ y' t' σ')
    (IHg : ∀ σ σ' : TSel R₀.readerCount,
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y t σ →
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y' t' σ' →
      T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ g
        (vb + nVars f) (tb + nTurns X ws letterCup f) y t σ y' t' σ') :
    T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ
      (.tensor f g) vb tb y t σ y' t' σ' := by
  have hnv := nVars_tensor f g
  have hnt := nTurns_tensor X ws letterCup f g
  have hn : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
  have et : ∀ tt : List (Fin d), ((tt.drop tb).take (nTurns X ws letterCup (.tensor f g))).take
      (nTurns X ws letterCup f) = (tt.drop tb).take (nTurns X ws letterCup f) := fun tt => by rw [hnt, take_loc]
  have et2 : ∀ tt : List (Fin d), ((tt.drop tb).take (nTurns X ws letterCup (.tensor f g))).drop
      (nTurns X ws letterCup f) = (tt.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) :=
    fun tt => by rw [hnt, drop_loc]
  -- the list of the second factor, the same at every reading with the occurrence values `occVal`
  obtain ⟨G, hG⟩ : ∃ G : RT.Perms,
      G = topCL code act inProgram outP g ((List.range (nVars g)).map fun i => occVal (vb + nVars f + i)) ρ := ⟨_, rfl⟩
  have htop : ∀ yy : List (Fin d), (∀ i, (CExpr.varKinds g)[i]? = some none →
      yy[vb + nVars f + i]? = some (occVal (vb + nVars f + i))) →
      topCL code act inProgram outP g ((yy.drop (vb + nVars f)).take (nVars g)) ρ = G := by
    intro yy hy
    rw [hG]
    refine topCL_congr code act inProgram outP g _ _ ρ fun i hi => ?_
    have hil : i < nVars g := (List.getElem?_eq_some_iff.mp hi).1
    rw [List.getElem?_take_of_lt hil, List.getElem?_drop, hy i hi]
    simp [hil]
  have eF : ∀ (yy tt : List (Fin d)) (ss : TSel R₀.readerCount),
      T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.tensor f g)
        ((yy.drop vb).take (nVars (CExpr.tensor f g))) ((tt.drop tb).take (nTurns X ws letterCup (.tensor f g))) ss =
      T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (permLift (outP g) ρ) f
          ((yy.drop vb).take (nVars f)) ((tt.drop tb).take (nTurns X ws letterCup f))
          (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((yy.drop (vb + nVars f)).take (nVars g)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (ss.take (inLen ws f))) ++
        T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ g ((yy.drop (vb + nVars f)).take (nVars g))
          ((tt.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g)) (ss.drop (inLen ws f)) := by
    intro yy tt ss
    simp only [flowCL]
    rw [loc_take yy vb f g _ hnv, loc_drop yy vb f g _ hnv, et, et2]
  have split : ∀ (yy tt : List (Fin d)) (ss : TSel R₀.readerCount),
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ (.tensor f g)
        vb tb yy tt ss →
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free
        (permLift (outP g) ρ) f vb tb yy tt
          (T.moveSel R₀.readerCount hreaders G (permLift (inProgram f) (permLift (outP g) ρ)) (ss.take (inLen ws f))) ∧
        T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ g
          (vb + nVars f)
          (tb + nTurns X ws letterCup f) yy tt (ss.drop (inLen ws f)) := by
    intro yy tt ss ⟨hl, hlen, hr, ho, hT, hc⟩
    obtain ⟨⟨hlf, hrf, hof⟩, ⟨hlg, hrg, hog⟩⟩ :=
      flowHyps_split_vars (occVal := occVal) f g (.tensor f g) rfl vb yy hlen hr ho
    simp only [StrandCompatibleCFL] at hc
    rw [loc_take yy vb f g _ hnv, loc_drop yy vb f g _ hnv, et, et2, htop yy hog] at hc
    rw [hnt] at hT
    have hlt : TSel.letters ss = inLettersC X ws f ++ inLettersC X ws g := hl
    refine ⟨⟨?_, hlf, hrf, hof, by omega, hc.1⟩, ⟨?_, by omega, hrg, hog, by omega, hc.2⟩⟩
    · rw [T.letters_moveSel R₀.readerCount hreaders, TSel.letters_take, hlt, ← hn, List.take_left' rfl]
    · rw [TSel.letters_drop, hlt, ← hn, List.drop_left' rfl]
  obtain ⟨hf, hg⟩ := split y t σ h
  obtain ⟨hf', hg'⟩ := split y' t' σ' h'
  obtain ⟨hFl, hFl', hC3f, hC4f, hC5f⟩ := IHf _ _ hf hf'
  obtain ⟨hGl, hGl', hC3g, hC4g, hC5g⟩ := IHg _ _ hg hg'
  have eF' : ∀ (yy tt : List (Fin d)) (ss : TSel R₀.readerCount),
      (∀ i, (CExpr.varKinds g)[i]? = some none → yy[vb + nVars f + i]? = some (occVal (vb + nVars f + i))) →
      T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.tensor f g)
        ((yy.drop vb).take (nVars (CExpr.tensor f g))) ((tt.drop tb).take (nTurns X ws letterCup (.tensor f g))) ss =
      T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (permLift (outP g) ρ) f
          ((yy.drop vb).take (nVars f)) ((tt.drop tb).take (nTurns X ws letterCup f))
          (T.moveSel R₀.readerCount hreaders G (permLift (inProgram f) (permLift (outP g) ρ)) (ss.take (inLen ws f))) ++
        T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ g ((yy.drop (vb + nVars f)).take (nVars g))
          ((tt.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g)) (ss.drop (inLen ws f)) := by
    intro yy tt ss hy
    rw [eF, htop yy hy]
  have hogy := hg.2.2.2.1
  have hogy' := hg'.2.2.2.1
  have hlt : TSel.letters σ = inLettersC X ws f ++ inLettersC X ws g := h.1
  have hlt' : TSel.letters σ' = inLettersC X ws f ++ inLettersC X ws g := h'.1
  have e1 : TSel.letters (σ.take (inLen ws f)) = inLettersC X ws f := by
    rw [TSel.letters_take, hlt, ← hn, List.take_left' rfl]
  have e2 : TSel.letters (σ'.take (inLen ws f)) = inLettersC X ws f := by
    rw [TSel.letters_take, hlt', ← hn, List.take_left' rfl]
  have tr_f : ∀ o : PosSrc, (∀ j, o = .inp j → j < inLen ws f) →
      (PosSrc.Agree y t σ y' t' σ' o ↔ PosSrc.Agree y t
        (T.moveSel R₀.readerCount hreaders G (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))) y' t'
        (T.moveSel R₀.readerCount hreaders G (permLift (inProgram f) (permLift (outP g) ρ)) (σ'.take (inLen ws f))) o) := by
    intro o ho
    cases o with
    | inp j =>
        have hj := ho j rfl
        have hwl : j < (T.word (inLettersC X ws f) (permLift (inProgram f) (permLift (outP g) ρ))).length := by
          rw [T.length_word, hn]; exact hj
        have q1 := T.pos_moveSel R₀.readerCount hreaders G (permLift (inProgram f) (permLift (outP g) ρ))
          (σ.take (inLen ws f)) e1
        have q2 := T.pos_moveSel R₀.readerCount hreaders G (permLift (inProgram f) (permLift (outP g) ρ))
          (σ'.take (inLen ws f)) e2
        simp only [PosSrc.Agree, PosSrc.val, ne_eq, reduceCtorEq, not_false_eq_true, true_and, posOf_eq_pos]
        rw [q1, q2, movePos_getElem G _ _ j hwl, movePos_getElem G _ _ j hwl, TSel.pos_take' σ hj,
          TSel.pos_take' σ' hj]
        exact ⟨fun e => by rw [e], fun e => (moveAtEquiv G _).injective e⟩
    | turn i => exact Iff.rfl
    | var i => exact Iff.rfl
    | occOut => exact Iff.rfl
  have tr_g : ∀ o : PosSrc, PosSrc.Agree y t σ y' t' σ' (PosSrc.shiftInp (inLen ws f) o) ↔
      PosSrc.Agree y t (σ.drop (inLen ws f)) y' t' (σ'.drop (inLen ws f)) o := by
    intro o
    cases o with
    | inp j =>
        simp only [PosSrc.Agree, PosSrc.shiftInp, PosSrc.val, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        rw [posOf_drop', posOf_drop', Nat.add_comm (inLen ws f) j]
    | turn i => exact Iff.rfl
    | var i => exact Iff.rfl
    | occOut => exact Iff.rfl
  have hbd : ∀ k j, (outOrigins X ws letterCup tabOrig f vb tb).getD k .occOut = .inp j → j < inLen ws f :=
    fun k j e => hbound j (mem_of_getD_ne e (by simp))
  have hm : (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (permLift (outP g) ρ) f
      ((y.drop vb).take (nVars f)) ((t.drop tb).take (nTurns X ws letterCup f))
      (T.moveSel R₀.readerCount hreaders G (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f)))).length =
      (outLettersC X ws f).length := by
    rw [← hFl]; simp [TSel.letters]
  have hm' : (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF (permLift (outP g) ρ) f
      ((y'.drop vb).take (nVars f)) ((t'.drop tb).take (nTurns X ws letterCup f))
      (T.moveSel R₀.readerCount hreaders G (permLift (inProgram f) (permLift (outP g) ρ)) (σ'.take (inLen ws f)))).length =
      (outLettersC X ws f).length := by
    rw [← hFl']; simp [TSel.letters]
  have hO : ∀ k, (outOrigins X ws letterCup tabOrig (.tensor f g) vb tb).getD k .occOut =
      if k < (outLettersC X ws f).length then (outOrigins X ws letterCup tabOrig f vb tb).getD k .occOut
      else PosSrc.shiftInp (inLen ws f)
        ((outOrigins X ws letterCup tabOrig g (vb + nVars f) (tb + nTurns X ws letterCup f)).getD
          (k - (outLettersC X ws f).length) .occOut) := by
    intro k
    simp only [outOrigins]
    rw [getD_append_occOut, hlenf, getD_map_occOut _ rfl]
  refine ⟨?_, ?_, fun k hk ha => ?_, fun k hk hne he => ?_, fun p hp => ?_⟩
  · rw [eF' y t σ hogy, TSel.letters_append, hFl, hGl]; rfl
  · rw [eF' y' t' σ' hogy', TSel.letters_append, hFl', hGl']; rfl
  · have hk' : k < (outLettersC X ws f).length + (outLettersC X ws g).length := by
      simpa [outLettersC] using hk
    rw [hO] at ha
    rw [eF' y t σ hogy, eF' y' t' σ' hogy', posOf_append_of _ _ hm, posOf_append_of _ _ hm']
    by_cases hk1 : k < (outLettersC X ws f).length
    · simp only [hk1, ite_true] at ha ⊢
      exact hC3f k hk1 ((tr_f _ (hbd k)).mp ha)
    · simp only [hk1, ite_false] at ha ⊢
      exact hC3g _ (by omega) ((tr_g _).mp ha)
  · have hk' : k < (outLettersC X ws f).length + (outLettersC X ws g).length := by
      simpa [outLettersC] using hk
    rw [hO] at hne ⊢
    rw [eF' y t σ hogy, eF' y' t' σ' hogy', posOf_append_of _ _ hm, posOf_append_of _ _ hm'] at he
    by_cases hk1 : k < (outLettersC X ws f).length
    · simp only [hk1, ite_true] at hne he ⊢
      exact (tr_f _ (hbd k)).mpr (hC4f k hk1 hne he)
    · simp only [hk1, ite_false] at hne he ⊢
      have hne' : (outOrigins X ws letterCup tabOrig g (vb + nVars f) (tb + nTurns X ws letterCup f)).getD
          (k - (outLettersC X ws f).length) .occOut ≠ .occOut := fun e => hne (by rw [e]; rfl)
      exact (tr_g _).mpr (hC4g _ (by omega) hne' he)
  · simp only [strandStepsF, List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · rw [tr_f _ (hbsteps p hp).1, tr_f _ (hbsteps p hp).2]
      exact hC5f p hp
    · rw [tr_g, tr_g]
      exact hC5g q hq

/-- **Two compatible readings at a right lift agree along the strands of a compressed expression**
(Lemmas 14.23 and 14.34 in the labelled frame): at two readings at the lift with the same occurrence values, reader
values in range and compatible turn tuples, the positions at the output agree exactly where their origins agree (off the
outputs of occurrences), and the two origins of every link agree together. -/
theorem agree_flowFL (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (y t y' t' : List (Fin d)) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (vb tb : ℕ) (σ σ' : TSel R₀.readerCount), LetTyped X ws c →
      TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c →
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ c vb tb y t σ →
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal free ρ c vb tb y' t'
        σ' →
      T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ c vb tb
        y t σ y' t' σ'
  | .occ k, ρ, vb, tb, σ, σ', _, _, h, h' => flowAgreeFL_occ couponLettersL ρ k vb tb y t σ y' t' σ' h h'
  | .read a, ρ, vb, tb, σ, σ', _, _, h, h' => flowAgreeFL_read ρ a vb tb y t σ y' t' σ' h h'
  | .select ls, ρ, vb, tb, σ, σ', _, _, h, h' => flowAgreeFL_select ρ ls vb tb y t σ y' t' σ' h h'
  | .identity q, ρ, vb, tb, σ, σ', _, _, h, h' => flowAgreeFL_identity ρ q vb tb y t σ y' t' σ' h h'
  | .cup q, ρ, vb, tb, σ, σ', _, _, h, h' => flowAgreeFL_cup ρ q vb tb y t σ y' t' σ' h h'
  | .cap q, ρ, vb, tb, σ, σ', _, _, h, h' => flowAgreeFL_cap ρ q vb tb y t σ y' t' σ' h h'
  | .table l s t₀, ρ, vb, tb, σ, σ', _, hT, h, h' => flowAgreeFL_table ρ l s t₀ hT vb tb y t σ y' t' σ' h h'
  | .comp f g, ρ, vb, tb, σ, σ', htyp, hT, h, h' => by
      obtain ⟨htf, htg, hfg⟩ := htyp
      by_cases hor : occReadNode carries f g = true
      · obtain ⟨k, ls, rfl, rfl, hnc⟩ := eq_of_occReadNode hor
        exact flowAgreeFL_occRead couponLettersL ρ k ls hnc hfg vb tb y t σ y' t' σ' h h'
      · have hor' : occReadNode carries f g = false := by simpa using hor
        by_cases hleg : occReadLeg carries f g = true
        · obtain ⟨k, ls, w, rfl, rfl, -⟩ := eq_of_occReadLeg hleg
          exact flowAgreeFL_occReadLeg couponLettersL ρ k ls w hfg vb tb y t σ y' t' σ' h h'
        · have hleg' : occReadLeg carries f g = false := by simpa using hleg
          exact flowAgreeFL_comp ρ f g (by rw [hor', hleg']; rfl) hfg vb tb
            (length_outOrigins_shape X ws letterCup tabOrig tabSteps f vb tb (tablesShape_of_tablesOKL f hT.1))
            y t σ y' t' σ' h h'
            (fun σ σ' => agree_flowFL couponLettersL y t y' t' f ρ vb tb σ σ' htf hT.1)
            (fun σ σ' => agree_flowFL couponLettersL y t y' t' g ρ _ _ σ σ' htg hT.2)
  | .tensor f g, ρ, vb, tb, σ, σ', htyp, hT, h, h' =>
      flowAgreeFL_tensor ρ f g vb tb
        (length_outOrigins_shape X ws letterCup tabOrig tabSteps f vb tb (tablesShape_of_tablesOKL f hT.1))
        (inp_lt_shape X ws letterCup carries tabOrig tabSteps f vb tb (tablesShape_of_tablesOKL f hT.1)).1
        (fun p hp => (inp_lt_shape X ws letterCup carries tabOrig tabSteps f vb tb (tablesShape_of_tablesOKL f hT.1)).2
          p (SymPlGH.Record.Direct.mem_strandSteps_of_F X ws letterCup carries tabOrig tabSteps free f vb tb p hp))
        y t σ y' t' σ' h h'
        (fun σ σ' => agree_flowFL couponLettersL y t y' t' f (permLift (outP g) ρ) vb tb σ σ' htyp.1 hT.1)
        (fun σ σ' => agree_flowFL couponLettersL y t y' t' g ρ _ _ σ σ' htyp.2 hT.2)

/-- **Agreement at a lift propagates along the strand graph off the pairs**: two readings at a right lift that agree
along the strands off the pairs of an expression agree at the two ends of every path of links off the pairs. -/
theorem agreeNodeL_eqvGenF (ρ : H) (c : CExpr R₀.signature) {y t y' t' : List (Fin d)}
    {σ σ' : TSel R₀.readerCount}
    (HA : T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ c 0 0
      y t σ y' t' σ') {a b : PosSrc ⊕ ℕ}
    (hab : Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free c) a b) :
    AgreeNode y t σ (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c
        ((y.drop 0).take (nVars c)) ((t.drop 0).take (nTurns X ws letterCup c)) σ) y' t' σ'
        (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c ((y'.drop 0).take (nVars c))
          ((t'.drop 0).take (nTurns X ws letterCup c)) σ') a ↔
      AgreeNode y t σ (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c
        ((y.drop 0).take (nVars c)) ((t.drop 0).take (nTurns X ws letterCup c)) σ) y' t' σ'
        (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c ((y'.drop 0).take (nVars c))
          ((t'.drop 0).take (nTurns X ws letterCup c)) σ') b := by
  obtain ⟨-, -, hC3, hC4, hC5⟩ := HA
  induction hab with
  | rel p q hpq =>
      match p, q, hpq with
      | .inl a, .inl b, h => exact hC5 (a, b) h
      | .inr k, .inl o, ⟨hk, ho, e⟩ =>
          show _ ↔ PosSrc.Agree y t σ y' t' σ' o
          rw [← e]
          exact ⟨hC4 k hk (e ▸ ho), hC3 k hk⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end AgreeL

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
