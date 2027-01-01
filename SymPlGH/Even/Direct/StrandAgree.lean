module

public import SymPlGH.Even.Direct.NodeLiveReads
public import SymPlGH.Even.Direct.Replay.ReplayOracleInst

/-!
# Two compatible readings agree along the strands of a compressed expression

Lemma 14.34 (the position of a strand is its start variable carried along the strand: unchanged through
the continuations of the wiring record and moved by the list of a branch of the reference across
it), Lemma 14.23. Every carried position at the output of a compressed expression comes from one origin
(`outOrigins`): a letter of its input, one of its turn slots, one of its text variables, or the output of an occurrence
whose reader layer replaces it. The read caps, the read caps' slots, the reader layers that read a carried position and
the tables link origins (`strandSteps`). At two compatible readings with the same occurrence values the moves of the
tensor products are the same bijections, so the positions at the outputs agree exactly where their origins agree, and
the two origins of every link agree together (`agree_flow`). The tables enter through their own links (`TableAgree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The origin of a carried position**: a letter of the input, a turn slot or a text variable (numbered in the whole
expression), or the output of an occurrence. -/
inductive PosSrc where
  | inp (j : ℕ)
  | turn (i : ℕ)
  | var (i : ℕ)
  | occOut
  deriving DecidableEq

namespace PosSrc

/-- The value of an origin at the tuples `y`, `t` and the input `σ`. -/
def val {d : ℕ} (y t : List (Fin d)) (σ : SelWord R) : PosSrc → ℕ
  | inp j => R.posOf σ j
  | turn i => slotVal t i
  | var i => slotVal y i
  | occOut => 0

/-- **Two readings agree at an origin**: it is not the output of an occurrence and its values agree. -/
def Agree {d : ℕ} (y t : List (Fin d)) (σ : SelWord R) (y' t' : List (Fin d)) (σ' : SelWord R) (o : PosSrc) :
    Prop :=
  o ≠ occOut ∧ o.val y t σ = o.val y' t' σ'

/-- An origin of the second factor of a composite, read through the outputs `inner` of the first. -/
def through (inner : List PosSrc) : PosSrc → PosSrc
  | inp j => inner.getD j occOut
  | o => o

/-- An origin of the second factor of a tensor product, its input after that of the first. -/
def shiftInp (n : ℕ) : PosSrc → PosSrc
  | inp j => inp (j + n)
  | o => o

/-- An origin of a table at the turn offset `tb`. -/
def shiftTurn (tb : ℕ) : PosSrc → PosSrc
  | turn i => turn (tb + i)
  | o => o

end PosSrc

section Origins

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- The letters at the input of a compressed expression. -/
def inLettersC : CExpr R.signature → List (Fin R.letters)
  | .occ k => R.signature.input k
  | .read a => [a]
  | .select ls => ls
  | .identity q => (portWordAt ws q).map X.letterOf
  | .cup _ => []
  | .cap q => (WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf
  | .table _ s _ => (portWordAt ws s).map X.letterOf
  | .comp f _ => inLettersC f
  | .tensor f g => inLettersC f ++ inLettersC g

/-- The letters at the output of a compressed expression. -/
def outLettersC : CExpr R.signature → List (Fin R.letters)
  | .occ k => R.signature.output k
  | .read a => [a]
  | .select ls => ls
  | .identity q => (portWordAt ws q).map X.letterOf
  | .cup q => (portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf
  | .cap _ => []
  | .table _ _ t => (portWordAt ws t).map X.letterOf
  | .comp _ g => outLettersC g
  | .tensor f g => outLettersC f ++ outLettersC g

/-- **A compressed expression typed by letters**: at every composite the output of the first factor is the input of
the second. -/
def LetTyped : CExpr R.signature → Prop
  | .comp f g => LetTyped f ∧ LetTyped g ∧ outLettersC X ws f = inLettersC X ws g
  | .tensor f g => LetTyped f ∧ LetTyped g
  | _ => True

/-- **The origins of the carried positions at the output** of a compressed expression whose variables start at `vb` and
whose turn slots start at `tb`. -/
def outOrigins : CExpr R.signature → ℕ → ℕ → List PosSrc
  | .occ k, _, _ => List.replicate (R.signature.output k).length .occOut
  | .read _, vb, _ => [.var vb]
  | .select ls, vb, _ => (List.range ls.length).map fun j => .var (vb + j)
  | .identity q, _, _ => (List.range (portWordAt ws q).length).map .inp
  | .cup q, _, tb => (List.range ((portWordAt ws q).length + (portWordAt ws q).length)).map fun i => .turn (tb + i)
  | .cap _, _, _ => []
  | .table l s t, _, tb => (tabOrig l s t).map (PosSrc.shiftTurn tb)
  | .comp f g, vb, tb => (outOrigins g (vb + nVars f) (tb + nTurns X ws letterCup f)).map
      (PosSrc.through (outOrigins f vb tb))
  | .tensor f g, vb, tb => outOrigins f vb tb ++
      (outOrigins g (vb + nVars f) (tb + nTurns X ws letterCup f)).map (PosSrc.shiftInp (inLen ws f))

/-- The pairs of slots on the diagonal of a read cup or read cap of `n` letters, at the turn offset `tb`. -/
def turnDiagPairs (n tb : ℕ) : List (PosSrc × PosSrc) :=
  (List.range n).map fun i => (.turn (tb + i), .turn (tb + (n + n - 1 - i)))

/-- **The links of a compressed expression**: the diagonal slots of the read cups and of the caps reading their slots,
the slots of such a cap and its input, a reader that reads a carried position and the position it reads, and the links
of the tables. A cap whose expansion reads no slot, the genuine cap of a rail word, has no link (Section 14). -/
def strandSteps : CExpr R.signature → ℕ → ℕ → List (PosSrc × PosSrc)
  | .occ _, _, _ => []
  | .read _, vb, _ => [(.var vb, .inp 0)]
  | .select ls, vb, _ => (List.range ls.length).map fun j => (.var (vb + j), .inp j)
  | .identity _, _, _ => []
  | .cup q, _, tb => turnDiagPairs (portWordAt ws q).length tb
  | .cap q, _, tb => if turnCoords X letterCup ws (.cap q) = [] then [] else
      (List.range ((portWordAt ws q).length + (portWordAt ws q).length)).map
        (fun i => (.turn (tb + i), .inp i)) ++ turnDiagPairs (portWordAt ws q).length tb
  | .table l s t, _, tb => (tabSteps l s t).map fun p => (PosSrc.shiftTurn tb p.1, PosSrc.shiftTurn tb p.2)
  | .comp f g, vb, tb => if occReadNode carries f g then [] else
      strandSteps f vb tb ++ ((strandSteps g (vb + nVars f) (tb + nTurns X ws letterCup f)).map (fun p =>
        (PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb) p.1,
          PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb) p.2))).filter
          fun p => p.1 ≠ .occOut ∧ p.2 ≠ .occOut
  | .tensor f g, vb, tb => strandSteps f vb tb ++ (strandSteps g (vb + nVars f) (tb + nTurns X ws letterCup f)).map
      fun p =>
      (PosSrc.shiftInp (inLen ws f) p.1, PosSrc.shiftInp (inLen ws f) p.2)

/-- The input letters have the input length. -/
theorem length_inLettersC : ∀ c : CExpr R.signature, (inLettersC X ws c).length = inLen ws c
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl
  | .identity _ => by simp [inLettersC, inLen]
  | .cup _ => rfl
  | .cap _ => by simp [inLettersC, inLen, length_dualWord]
  | .table _ _ _ => by simp [inLettersC, inLen]
  | .comp f _ => length_inLettersC f
  | .tensor f g => by simp [inLettersC, inLen, length_inLettersC f, length_inLettersC g]

end Origins

/-! ## The top label at the values of the occurrences -/

section Top

variable {d : ℕ} (code : R.Perms ↪ Fin d)

/-- **The top label of a node depends only on the values of its occurrence variables.** -/
theorem topC_congr : ∀ (c : CExpr R.signature) (y y' : List (Fin d)),
    (∀ i : ℕ, (CExpr.varKinds c)[i]? = some none → y[i]? = y'[i]?) → topC code c y = topC code c y'
  | .occ _, y, y', h => by
      have hy : y[0]? = y'[0]? := h 0 rfl
      simp only [topC, List.head?_eq_getElem?, hy]
  | .read _, _, _, _ => rfl
  | .select _, _, _, _ => rfl
  | .table _ _ _, _, _, _ => rfl
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .cap _, _, _, _ => rfl
  | .comp f g, y, y', h => by
      have hf : topC code f (y.take (nVars f)) = topC code f (y'.take (nVars f)) :=
        topC_congr f _ _ fun i hi => by
          have hl : i < (CExpr.varKinds f).length := (List.getElem?_eq_some_iff.mp hi).1
          rw [List.getElem?_take_of_lt hl, List.getElem?_take_of_lt hl]
          exact h i (by simp [CExpr.varKinds, List.getElem?_append_left hl, hi])
      have hg : topC code g (y.drop (nVars f)) = topC code g (y'.drop (nVars f)) :=
        topC_congr g _ _ fun i hi => by
          rw [List.getElem?_drop, List.getElem?_drop]
          exact h _ (by simp [CExpr.varKinds, List.getElem?_append_right, hi])
      simp only [topC]
      rw [hf, hg]
  | .tensor f g, y, y', h => by
      have hf : topC code f (y.take (nVars f)) = topC code f (y'.take (nVars f)) :=
        topC_congr f _ _ fun i hi => by
          have hl : i < (CExpr.varKinds f).length := (List.getElem?_eq_some_iff.mp hi).1
          rw [List.getElem?_take_of_lt hl, List.getElem?_take_of_lt hl]
          exact h i (by simp [CExpr.varKinds, List.getElem?_append_left hl, hi])
      have hg : topC code g (y.drop (nVars f)) = topC code g (y'.drop (nVars f)) :=
        topC_congr g _ _ fun i hi => by
          rw [List.getElem?_drop, List.getElem?_drop]
          exact h _ (by simp [CExpr.varKinds, List.getElem?_append_right, hi])
      simp only [topC]
      rw [hf, hg]

end Top

/-! ## Agreement at two readings -/

section Agree

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (occVal : ℕ → Fin d)

/-- The slot value of a local slice is the slot value at the shifted index. -/
theorem slotVal_loc (y : List (Fin d)) (vb n : ℕ) {i : ℕ} (hi : i < n) :
    slotVal ((y.drop vb).take n) i = slotVal y (vb + i) := by
  rw [slotVal_take _ hi, slotVal_drop]

/-- A prefix of a local slice is the shorter local slice. -/
theorem take_loc (y : List (Fin d)) (vb n m : ℕ) : ((y.drop vb).take (n + m)).take n = (y.drop vb).take n := by
  rw [List.take_take, Nat.min_eq_left (Nat.le_add_right n m)]

/-- A suffix of a local slice is the later local slice. -/
theorem drop_loc (y : List (Fin d)) (vb n m : ℕ) : ((y.drop vb).take (n + m)).drop n = (y.drop (vb + n)).take m := by
  rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]

/-- **The hypotheses of a reading** of a compressed expression whose variables start at `vb` and whose turn slots start
at `tb`: its input carries the letters of its input, its occurrence variables hold the values of `occVal`, its reader
values are in range, and the reading is compatible. -/
def FlowHyps (c : CExpr R.signature) (vb tb : ℕ) (y t : List (Fin d)) (σ : SelWord R) : Prop :=
  SelWord.letters σ = inLettersC X ws c ∧ vb + nVars c ≤ y.length ∧
    (∀ i a, (CExpr.varKinds c)[i]? = some (some a) → slotVal y (vb + i) < R.readerCount a) ∧
    (∀ i, (CExpr.varKinds c)[i]? = some none → y[vb + i]? = some (occVal (vb + i))) ∧
    tb + nTurns X ws letterCup c ≤ t.length ∧
    StrandCompatibleC laws code X ws letterCup couponOut carries isStrip c ((y.drop vb).take (nVars c))
      ((t.drop tb).take (nTurns X ws letterCup c)) σ

/-- **Two readings agree along the strands**: both carry the letters of the output, the positions at the output agree
where their origins agree (and conversely, off the outputs of the occurrences), and the two origins of every link agree
together. -/
def FlowAgree (c : CExpr R.signature) (vb tb : ℕ) (y t : List (Fin d)) (σ : SelWord R) (y' t' : List (Fin d))
    (σ' : SelWord R) : Prop :=
  SelWord.letters (flowC (laws := laws) code X ws letterCup couponOut c ((y.drop vb).take (nVars c))
      ((t.drop tb).take (nTurns X ws letterCup c)) σ) = outLettersC X ws c ∧
    SelWord.letters (flowC (laws := laws) code X ws letterCup couponOut c ((y'.drop vb).take (nVars c))
      ((t'.drop tb).take (nTurns X ws letterCup c)) σ') = outLettersC X ws c ∧
    (∀ k < (outLettersC X ws c).length,
      PosSrc.Agree y t σ y' t' σ' ((outOrigins X ws letterCup tabOrig c vb tb).getD k .occOut) →
      R.posOf (flowC (laws := laws) code X ws letterCup couponOut c ((y.drop vb).take (nVars c))
          ((t.drop tb).take (nTurns X ws letterCup c)) σ) k =
        R.posOf (flowC (laws := laws) code X ws letterCup couponOut c ((y'.drop vb).take (nVars c))
          ((t'.drop tb).take (nTurns X ws letterCup c)) σ') k) ∧
    (∀ k < (outLettersC X ws c).length, (outOrigins X ws letterCup tabOrig c vb tb).getD k .occOut ≠ .occOut →
      R.posOf (flowC (laws := laws) code X ws letterCup couponOut c ((y.drop vb).take (nVars c))
          ((t.drop tb).take (nTurns X ws letterCup c)) σ) k =
        R.posOf (flowC (laws := laws) code X ws letterCup couponOut c ((y'.drop vb).take (nVars c))
          ((t'.drop tb).take (nTurns X ws letterCup c)) σ') k →
      PosSrc.Agree y t σ y' t' σ' ((outOrigins X ws letterCup tabOrig c vb tb).getD k .occOut)) ∧
    ∀ p ∈ strandSteps X ws letterCup carries tabOrig tabSteps c vb tb,
      (PosSrc.Agree y t σ y' t' σ' p.1 ↔ PosSrc.Agree y t σ y' t' σ' p.2)

variable {code laws X ws letterCup couponOut carries isStrip tabOrig tabSteps occVal}

/-- Two values linked by the same equation at both readings agree together. -/
theorem agree_iff_of_eq {d : ℕ} {y t y' t' : List (Fin d)} {σ σ' : SelWord R} {a b : PosSrc}
    (ha : a ≠ .occOut) (hb : b ≠ .occOut) (h : a.val y t σ = b.val y t σ) (h' : a.val y' t' σ' = b.val y' t' σ') :
    PosSrc.Agree y t σ y' t' σ' a ↔ PosSrc.Agree y t σ y' t' σ' b := by
  unfold PosSrc.Agree
  rw [h, h']
  exact ⟨fun e => ⟨hb, e.2⟩, fun e => ⟨ha, e.2⟩⟩

/-- Two compatible readings agree along the strands of an identity. -/
theorem flowAgree_identity (q : ℕ × Bool) (vb tb : ℕ) (y t : List (Fin d)) (σ : SelWord R) (y' t' : List (Fin d))
    (σ' : SelWord R) (h : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.identity q) vb tb y t σ)
    (h' : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.identity q) vb tb y' t' σ') :
    FlowAgree code laws X ws letterCup couponOut carries tabOrig tabSteps (.identity q) vb tb y t σ y' t' σ' := by
  have ho : ∀ k < (outLettersC X ws (.identity (S := R.signature) q)).length,
      (outOrigins X ws letterCup tabOrig (.identity q) vb tb).getD k .occOut = .inp k := by
    intro k hk
    simp only [outLettersC, List.length_map] at hk
    simp [outOrigins, List.getD_eq_getElem?_getD, hk]
  refine ⟨h.1, h'.1, fun k hk ha => ?_, fun k hk _ he => ?_, fun p hp => by simp [strandSteps] at hp⟩
  · rw [ho k hk] at ha
    exact ha.2
  · rw [ho k hk]
    exact ⟨by simp, he⟩

/-- Two compatible readings agree along the strands of an occurrence. -/
theorem flowAgree_occ (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k) (k : Fin R.signature.coupons) (vb tb : ℕ)
    (y t : List (Fin d)) (σ : SelWord R) (y' t' : List (Fin d)) (σ' : SelWord R)
    (h : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.occ k) vb tb y t σ)
    (h' : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.occ k) vb tb y' t' σ') :
    FlowAgree code laws X ws letterCup couponOut carries tabOrig tabSteps (.occ k) vb tb y t σ y' t' σ' := by
  have ho : ∀ j, (outOrigins X ws letterCup tabOrig (.occ (S := R.signature) k) vb tb).getD j .occOut = .occOut := by
    intro j
    simp only [outOrigins, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  refine ⟨couponLetters k _ σ h.1, couponLetters k _ σ' h'.1, fun j _ ha => ?_, fun j _ hne => absurd (ho j) hne,
    fun p hp => by simp [strandSteps] at hp⟩
  rw [ho j] at ha
  exact absurd rfl ha.1

/-- Two compatible readings agree along the strands of a selection. -/
theorem flowAgree_select (ls : List (Fin R.letters)) (vb tb : ℕ) (y t : List (Fin d)) (σ : SelWord R)
    (y' t' : List (Fin d)) (σ' : SelWord R)
    (h : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.select ls) vb tb y t σ)
    (h' : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.select ls) vb tb y' t' σ') :
    FlowAgree code laws X ws letterCup couponOut carries tabOrig tabSteps (.select ls) vb tb y t σ y' t' σ' := by
  have nv : nVars (CExpr.select (S := R.signature) ls) = ls.length := by simp [nVars, CExpr.varKinds]
  have hk : ∀ j (hj : j < ls.length),
      (CExpr.varKinds (CExpr.select (S := R.signature) ls))[j]? = some (some ls[j]) := by
    intro j hj; simp [CExpr.varKinds, hj]
  -- the reader layer at a reading
  have read : ∀ (yy tt : List (Fin d)) (ss : SelWord R),
      FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.select ls) vb tb yy tt ss →
      ∃ ℓ, readsLabels ls ((yy.drop vb).take (nVars (CExpr.select (S := R.signature) ls))) = some ℓ ∧
        flowC (laws := laws) code X ws letterCup couponOut (.select ls)
          ((yy.drop vb).take (nVars (CExpr.select (S := R.signature) ls)))
          ((tt.drop tb).take (nTurns X ws letterCup (.select ls))) ss = outSel couponOut (readsOn ls) ℓ [] ∧
        (∀ j < ls.length, R.posOf ss j = slotVal yy (vb + j)) := by
    intro yy tt ss hh
    have hlen : ss.length = ls.length := by
      have := congrArg List.length hh.1
      simpa [inLettersC] using this
    obtain ⟨ℓ, hℓ⟩ := readsLabels_isSome ls ((yy.drop vb).take (nVars (CExpr.select (S := R.signature) ls)))
      (by rw [nv]; simp; have := hh.2.1; rw [nv] at this; omega) fun j hj => by
        rw [slotVal_loc yy vb _ (by rw [nv]; exact hj)]
        exact hh.2.2.1 j _ (hk j hj)
    refine ⟨ℓ, hℓ, ?_, fun j hj => ?_⟩
    · simp only [flowC, hℓ]
      rw [outSel_readsOn_append, List.drop_eq_nil_of_le (le_of_eq hlen), List.append_nil]
    · have hc := hh.2.2.2.2.2
      simp only [StrandCompatibleC, hℓ] at hc
      rw [hc j hj, readsPos_eq_slotVal hℓ hj, slotVal_loc yy vb _ (by rw [nv]; exact hj)]
  obtain ⟨ℓ, hℓ, hF, hσ⟩ := read y t σ h
  obtain ⟨ℓ', hℓ', hF', hσ'⟩ := read y' t' σ' h'
  have hpos : ∀ (yy : List (Fin d)) (ℓ₀ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)),
      readsLabels ls ((yy.drop vb).take (nVars (CExpr.select (S := R.signature) ls))) = some ℓ₀ →
      ∀ j < ls.length, R.posOf (outSel couponOut (readsOn ls) ℓ₀ []) j = slotVal yy (vb + j) := by
    intro yy ℓ₀ h₀ j hj
    rw [posOf_outSel_readsOn_nil couponOut _ ℓ₀, readsPos_eq_slotVal h₀ hj, slotVal_loc yy vb _ (by rw [nv]; exact hj)]
  have ho : ∀ j < ls.length, (outOrigins X ws letterCup tabOrig (.select ls) vb tb).getD j .occOut = .var (vb + j) := by
    intro j hj
    simp [outOrigins, List.getD_eq_getElem?_getD, hj]
  refine ⟨?_, ?_, fun j hj ha => ?_, fun j hj _ he => ?_, fun p hp => ?_⟩
  · rw [hF]
    exact letters_outSel_readsOn_nil couponOut _ ℓ
  · rw [hF']
    exact letters_outSel_readsOn_nil couponOut _ ℓ'
  · simp only [outLettersC] at hj
    rw [ho j hj] at ha
    rw [hF, hF', hpos y ℓ hℓ j hj, hpos y' ℓ' hℓ' j hj]
    exact ha.2
  · simp only [outLettersC] at hj
    rw [ho j hj]
    rw [hF, hF', hpos y ℓ hℓ j hj, hpos y' ℓ' hℓ' j hj] at he
    exact ⟨by simp, he⟩
  · simp only [strandSteps, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    exact agree_iff_of_eq (by simp) (by simp) (hσ j hj).symm (hσ' j hj).symm

/-- Two compatible readings agree along the strands of a read. -/
theorem flowAgree_read (a : Fin R.letters) (vb tb : ℕ) (y t : List (Fin d)) (σ : SelWord R) (y' t' : List (Fin d))
    (σ' : SelWord R) (h : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.read a) vb tb y t σ)
    (h' : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.read a) vb tb y' t' σ') :
    FlowAgree code laws X ws letterCup couponOut carries tabOrig tabSteps (.read a) vb tb y t σ y' t' σ' := by
  have read : ∀ (yy tt : List (Fin d)) (ss : SelWord R),
      FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.read a) vb tb yy tt ss →
      ∃ hlt : slotVal yy vb < R.readerCount a,
        flowC (laws := laws) code X ws letterCup couponOut (.read a)
          ((yy.drop vb).take (nVars (CExpr.read (S := R.signature) a)))
          ((tt.drop tb).take (nTurns X ws letterCup (.read a))) ss = [⟨a, ⟨slotVal yy vb, hlt⟩⟩] ∧
        R.posOf ss 0 = slotVal yy vb := by
    intro yy tt ss hh
    have hn : nVars (CExpr.read (S := R.signature) a) = 1 := rfl
    have hvb : vb < yy.length := by have := hh.2.1; rw [hn] at this; omega
    have hhead : ((yy.drop vb).take (nVars (CExpr.read (S := R.signature) a))).head? = some yy[vb] := by
      rw [hn, List.head?_take, List.head?_drop, List.getElem?_eq_getElem hvb]
      rfl
    have hsv : slotVal yy vb = (yy[vb]).val := by simp [slotVal, List.getElem?_eq_getElem hvb]
    have hlt : slotVal yy vb < R.readerCount a := by
      have := hh.2.2.1 0 a rfl
      simpa using this
    refine ⟨hlt, ?_, ?_⟩
    · have hlt' : (yy[vb]).val < R.readerCount a := hsv ▸ hlt
      simp only [flowC, hhead, hlt', ↓reduceDIte]
      congr 2
      exact Fin.ext hsv.symm
    · have hc := hh.2.2.2.2.2
      simp only [StrandCompatibleC, hhead] at hc
      rw [hc, hsv]
  obtain ⟨hlt, hF, hσ⟩ := read y t σ h
  obtain ⟨hlt', hF', hσ'⟩ := read y' t' σ' h'
  refine ⟨by rw [hF]; rfl, by rw [hF']; rfl, fun k hk ha => ?_, fun k hk _ he => ?_, fun p hp => ?_⟩
  · simp only [outLettersC, List.length_singleton, Nat.lt_one_iff] at hk
    subst hk
    rw [hF, hF']
    exact ha.2
  · simp only [outLettersC, List.length_singleton, Nat.lt_one_iff] at hk
    subst hk
    rw [hF, hF'] at he
    exact ⟨by simp [outOrigins], he⟩
  · simp only [strandSteps, List.mem_singleton] at hp
    subst hp
    exact agree_iff_of_eq (by simp) (by simp) hσ.symm hσ'.symm

/-- The slots of a reader layer of a word node at the turn offset `tb`. -/
theorem readsPos_loc {ls : List (Fin R.letters)} {tt : List (Fin d)} {tb : ℕ}
    {ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)}
    (hℓ : readsLabels ls ((tt.drop tb).take ls.length) = some ℓ) {i : ℕ} (hi : i < ls.length) :
    readsPos ls ℓ i = slotVal tt (tb + i) := by
  rw [readsPos_eq_slotVal hℓ hi, slotVal_loc tt tb _ hi]

/-- Two compatible readings agree along the strands of a cup. -/
theorem flowAgree_cup (q : ℕ × Bool) (vb tb : ℕ) (y t : List (Fin d)) (σ : SelWord R) (y' t' : List (Fin d))
    (σ' : SelWord R) (h : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.cup q) vb tb y t σ)
    (h' : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.cup q) vb tb y' t' σ') :
    FlowAgree code laws X ws letterCup couponOut carries tabOrig tabSteps (.cup q) vb tb y t σ y' t' σ' := by
  have hL : ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf).length =
      nTurns X ws letterCup (.cup q) := by
    rw [nTurns_cup]; simp [length_dualWord]
  have read : ∀ (yy tt : List (Fin d)) (ss : SelWord R),
      FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.cup q) vb tb yy tt ss →
      ∃ ℓ, flowC (laws := laws) code X ws letterCup couponOut (.cup q)
          ((yy.drop vb).take (nVars (CExpr.cup (S := R.signature) q)))
          ((tt.drop tb).take (nTurns X ws letterCup (.cup q))) ss = outSel couponOut (readsOn _) ℓ [] ∧
        (∀ i < nTurns X ws letterCup (.cup q),
          readsPos ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf) ℓ i =
            slotVal tt (tb + i)) ∧
        TurnDiag (portWordAt ws q).length
          (readsPos ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf) ℓ) := by
    intro yy tt ss hh
    have hc := hh.2.2.2.2.2
    simp only [StrandCompatibleC] at hc
    split at hc
    · rename_i ℓ hℓ
      refine ⟨ℓ, by simp only [flowC, hℓ], fun i hi => ?_, hc⟩
      rw [← hL] at hℓ hi
      exact readsPos_loc hℓ hi
    · exact hc.elim
  obtain ⟨ℓ, hF, hpos, hdiag⟩ := read y t σ h
  obtain ⟨ℓ', hF', hpos', hdiag'⟩ := read y' t' σ' h'
  have hlen : (outLettersC X ws (.cup (S := R.signature) q)).length = nTurns X ws letterCup (.cup q) := by
    rw [← hL]; rfl
  have ho : ∀ i < nTurns X ws letterCup (.cup q),
      (outOrigins X ws letterCup tabOrig (.cup q) vb tb).getD i .occOut = .turn (tb + i) := by
    intro i hi
    rw [nTurns_cup] at hi
    simp [outOrigins, List.getD_eq_getElem?_getD, hi]
  have hP : ∀ (ℓ₀ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature)
      ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf))) (i : ℕ),
      R.posOf (outSel couponOut (readsOn _) ℓ₀ []) i = readsPos _ ℓ₀ i := fun ℓ₀ i => by
    rw [posOf_outSel_readsOn_nil couponOut _ ℓ₀]
  refine ⟨?_, ?_, fun i hi ha => ?_, fun i hi _ he => ?_, fun p hp => ?_⟩
  · rw [hF]; exact letters_outSel_readsOn_nil couponOut _ ℓ
  · rw [hF']; exact letters_outSel_readsOn_nil couponOut _ ℓ'
  · rw [hlen] at hi
    rw [ho i hi] at ha
    rw [hF, hF', hP, hP, hpos i hi, hpos' i hi]
    exact ha.2
  · rw [hlen] at hi
    rw [ho i hi]
    rw [hF, hF', hP, hP, hpos i hi, hpos' i hi] at he
    exact ⟨by simp, he⟩
  · simp only [strandSteps, turnDiagPairs, List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    have hT : nTurns X ws letterCup (.cup (S := R.signature) q) = (portWordAt ws q).length + (portWordAt ws q).length :=
      nTurns_cup X ws letterCup q
    refine agree_iff_of_eq (by simp) (by simp) ?_ ?_
    · show slotVal t (tb + i) = slotVal t (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i))
      rw [← hpos i (by omega), ← hpos _ (by omega), hdiag i hi]
    · show slotVal t' (tb + i) = slotVal t' (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i))
      rw [← hpos' i (by omega), ← hpos' _ (by omega), hdiag' i hi]

/-- Two compatible readings agree along the strands of a cap. -/
theorem flowAgree_cap (q : ℕ × Bool) (vb tb : ℕ) (y t : List (Fin d)) (σ : SelWord R) (y' t' : List (Fin d))
    (σ' : SelWord R) (h : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.cap q) vb tb y t σ)
    (h' : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.cap q) vb tb y' t' σ') :
    FlowAgree code laws X ws letterCup couponOut carries tabOrig tabSteps (.cap q) vb tb y t σ y' t' σ' := by
  by_cases h0 : turnCoords X letterCup ws (.cap q) = []
  · refine ⟨rfl, rfl, fun k hk => absurd hk (by simp [outLettersC]), fun k hk => absurd hk (by simp [outLettersC]),
      fun p hp => ?_⟩
    simp only [strandSteps, h0, ↓reduceIte, List.not_mem_nil] at hp
  have hl : ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf).length =
      (portWordAt ws q).length + (portWordAt ws q).length := by
    simp [length_dualWord]
  have read : ∀ (yy tt : List (Fin d)) (ss : SelWord R),
      FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.cap q) vb tb yy tt ss →
      (∀ i < (portWordAt ws q).length + (portWordAt ws q).length, R.posOf ss i = slotVal tt (tb + i)) ∧
      ∀ i < (portWordAt ws q).length, slotVal tt (tb + i) =
        slotVal tt (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i)) := by
    intro yy tt ss hh
    have hc := hh.2.2.2.2.2
    simp only [StrandCompatibleC, h0, ↓reduceIte] at hc
    split at hc
    · rename_i ℓ hℓ
      obtain ⟨hag, hdiag⟩ := hc
      have hle := (readsPos_of_readsLabels _ _ ℓ hℓ).1.trans (List.length_take_le _ _)
      rw [readsLabels_take, List.take_take, min_eq_left hle] at hℓ
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [← hl] at hi
        rw [hag i hi, readsPos_loc hℓ hi]
      · have h1 := hdiag i hi
        rw [readsPos_loc hℓ (by omega), readsPos_loc hℓ (by omega)] at h1
        exact h1
    · exact hc.elim
  obtain ⟨hpos, hd⟩ := read y t σ h
  obtain ⟨hpos', hd'⟩ := read y' t' σ' h'
  refine ⟨rfl, rfl, fun k hk => absurd hk (by simp [outLettersC]), fun k hk => absurd hk (by simp [outLettersC]),
    fun p hp => ?_⟩
  simp only [strandSteps, h0, ↓reduceIte, turnDiagPairs, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact agree_iff_of_eq (by simp) (by simp) (hpos i hi).symm (hpos' i hi).symm
  · exact agree_iff_of_eq (by simp) (by simp) (hd i hi) (hd' i hi)

variable (code laws X ws letterCup couponOut carries isStrip tabOrig tabSteps) in
/-- The origins a table may use: its input letters and its turn slots. -/
def TabSrcOK (l : ℕ) (s t : ℕ × Bool) : PosSrc → Prop
  | .var _ => False
  | .turn i => i < nTurns X ws letterCup (.table l s t)
  | .inp j => j < (portWordAt ws s).length
  | .occOut => True

variable (code laws X ws letterCup couponOut carries isStrip tabOrig tabSteps) in
/-- **The links of a table** (the clause of the tables in `agree_flow`): its origins and links use its input letters and
its turn slots; at two compatible readings of the table it carries the letters of its target, the positions at its
output agree where their origins agree (and conversely off the outputs of occurrences), and the two origins of every
link agree together. -/
def TableAgree (l : ℕ) (s t : ℕ × Bool) : Prop :=
  (tabOrig l s t).length = (portWordAt ws t).length ∧
    (∀ o ∈ tabOrig l s t, TabSrcOK X ws letterCup l s t o) ∧
    (∀ p ∈ tabSteps l s t, TabSrcOK X ws letterCup l s t p.1 ∧ TabSrcOK X ws letterCup l s t p.2) ∧
    ∀ (τ τ' : List (Fin d)) (σ σ' : SelWord R),
      SelWord.letters σ = (portWordAt ws s).map X.letterOf → SelWord.letters σ' = (portWordAt ws s).map X.letterOf →
      τ.length = nTurns X ws letterCup (.table l s t) → τ'.length = nTurns X ws letterCup (.table l s t) →
      StrandCompatibleC laws code X ws letterCup couponOut carries isStrip (.table l s t) [] τ σ →
      StrandCompatibleC laws code X ws letterCup couponOut carries isStrip (.table l s t) [] τ' σ' →
      SelWord.letters (flowC (laws := laws) code X ws letterCup couponOut (.table l s t) [] τ σ) =
          (portWordAt ws t).map X.letterOf ∧
        SelWord.letters (flowC (laws := laws) code X ws letterCup couponOut (.table l s t) [] τ' σ') =
          (portWordAt ws t).map X.letterOf ∧
        (∀ k < (portWordAt ws t).length, PosSrc.Agree [] τ σ [] τ' σ' ((tabOrig l s t).getD k .occOut) →
          R.posOf (flowC (laws := laws) code X ws letterCup couponOut (.table l s t) [] τ σ) k =
            R.posOf (flowC (laws := laws) code X ws letterCup couponOut (.table l s t) [] τ' σ') k) ∧
        (∀ k < (portWordAt ws t).length, (tabOrig l s t).getD k .occOut ≠ .occOut →
          R.posOf (flowC (laws := laws) code X ws letterCup couponOut (.table l s t) [] τ σ) k =
            R.posOf (flowC (laws := laws) code X ws letterCup couponOut (.table l s t) [] τ' σ') k →
          PosSrc.Agree [] τ σ [] τ' σ' ((tabOrig l s t).getD k .occOut)) ∧
        ∀ p ∈ tabSteps l s t, (PosSrc.Agree [] τ σ [] τ' σ' p.1 ↔ PosSrc.Agree [] τ σ [] τ' σ' p.2)

/-- An origin of a table read in the whole tuple of turn slots agrees exactly where it agrees in the table's own. -/
theorem agree_shiftTurn (l : ℕ) (s t₀ : ℕ × Bool) (tb : ℕ) {y t y' t' : List (Fin d)} {σ σ' : SelWord R} {o : PosSrc}
    (ho : TabSrcOK X ws letterCup l s t₀ o) :
    PosSrc.Agree y t σ y' t' σ' (PosSrc.shiftTurn tb o) ↔
      PosSrc.Agree [] ((t.drop tb).take (nTurns X ws letterCup (.table l s t₀))) σ []
        ((t'.drop tb).take (nTurns X ws letterCup (.table l s t₀))) σ' o := by
  cases o with
  | inp j => exact Iff.rfl
  | turn i =>
      simp only [TabSrcOK] at ho
      simp only [PosSrc.Agree, PosSrc.shiftTurn, PosSrc.val, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      rw [slotVal_loc t tb _ ho, slotVal_loc t' tb _ ho]
  | var i => exact ho.elim
  | occOut => exact Iff.rfl

/-- Mapping by a map fixing the default commutes with reading at an index. -/
theorem getD_map_occOut (f : PosSrc → PosSrc) (hf : f .occOut = .occOut) (l : List PosSrc) (k : ℕ) :
    (l.map f).getD k .occOut = f (l.getD k .occOut) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp [hf]

/-- Two compatible readings agree along the strands of a table when the tables agree. -/
theorem flowAgree_table (l : ℕ) (s t₀ : ℕ × Bool)
    (hT : TableAgree code laws X ws letterCup couponOut carries isStrip tabOrig tabSteps l s t₀)
    (vb tb : ℕ) (y t : List (Fin d)) (σ : SelWord R) (y' t' : List (Fin d)) (σ' : SelWord R)
    (h : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.table l s t₀) vb tb y t σ)
    (h' : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.table l s t₀) vb tb y' t' σ') :
    FlowAgree code laws X ws letterCup couponOut carries tabOrig tabSteps (.table l s t₀) vb tb y t σ y' t' σ' := by
  obtain ⟨-, hsrc, hstep, H⟩ := hT
  have hy : ∀ yy : List (Fin d), (yy.drop vb).take (nVars (CExpr.table (S := R.signature) l s t₀)) = [] :=
    fun yy => by simp [nVars, CExpr.varKinds]
  have hτ : ((t.drop tb).take (nTurns X ws letterCup (.table l s t₀))).length =
      nTurns X ws letterCup (.table l s t₀) := by
    have := h.2.2.2.2.1; simp; omega
  have hτ' : ((t'.drop tb).take (nTurns X ws letterCup (.table l s t₀))).length =
      nTurns X ws letterCup (.table l s t₀) := by
    have := h'.2.2.2.2.1; simp; omega
  have hc := h.2.2.2.2.2
  have hc' := h'.2.2.2.2.2
  rw [hy] at hc hc'
  obtain ⟨hl1, hl2, hC3, hC4, hC5⟩ := H _ _ σ σ' h.1 h'.1 hτ hτ' hc hc'
  have ho : ∀ k, (outOrigins X ws letterCup tabOrig (.table l s t₀) vb tb).getD k .occOut =
      PosSrc.shiftTurn tb ((tabOrig l s t₀).getD k .occOut) := fun k =>
    getD_map_occOut _ rfl _ k
  have hok : ∀ k, TabSrcOK X ws letterCup l s t₀ ((tabOrig l s t₀).getD k .occOut) := by
    intro k
    simp only [List.getD_eq_getElem?_getD]
    cases hk : (tabOrig l s t₀)[k]? with
    | none => trivial
    | some o => exact hsrc o (List.mem_of_getElem? hk)
  refine ⟨by rw [hy]; exact hl1, by rw [hy]; exact hl2, fun k hk ha => ?_, fun k hk hne he => ?_, fun p hp => ?_⟩
  all_goals try simp only [outLettersC, List.length_map] at hk
  · rw [hy, hy]
    rw [ho k, agree_shiftTurn l s t₀ tb (hok k)] at ha
    exact hC3 k hk ha
  · rw [hy, hy] at he
    rw [ho k] at hne ⊢
    rw [agree_shiftTurn l s t₀ tb (hok k)]
    refine hC4 k hk (fun e => hne (by rw [e]; rfl)) he
  · simp only [strandSteps, List.mem_map] at hp
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    rw [agree_shiftTurn l s t₀ tb (hstep p₀ hp₀).1,
      agree_shiftTurn l s t₀ tb (hstep p₀ hp₀).2]
    exact hC5 p₀ hp₀

/-! ### Composites and tensor products -/

/-- A prefix of the local slice of a composite is the local slice of the left factor. -/
theorem loc_take (yy : List (Fin d)) (vb : ℕ) (f g : CExpr R.signature) (n : ℕ) (hn : n = nVars f + nVars g) :
    ((yy.drop vb).take n).take (nVars f) = (yy.drop vb).take (nVars f) := by
  rw [hn, take_loc]

/-- A suffix of the local slice of a composite is the local slice of the right factor. -/
theorem loc_drop (yy : List (Fin d)) (vb : ℕ) (f g : CExpr R.signature) (n : ℕ) (hn : n = nVars f + nVars g) :
    ((yy.drop vb).take n).drop (nVars f) = (yy.drop (vb + nVars f)).take (nVars g) := by
  rw [hn, drop_loc]

/-- The varKinds of a composite or tensor product at the variables of its second factor. -/
theorem varKinds_append_right (f g : CExpr R.signature) (i : ℕ) :
    (CExpr.varKinds f ++ CExpr.varKinds g)[nVars f + i]? = (CExpr.varKinds g)[i]? := by
  rw [List.getElem?_append_right (by simp [nVars])]
  simp [nVars]

/-- A defined kind of the left factor is the kind of the concatenation. -/
theorem varKinds_append_left (f g : CExpr R.signature) {i : ℕ} (hi : (CExpr.varKinds f)[i]? ≠ none) :
    (CExpr.varKinds f ++ CExpr.varKinds g)[i]? = (CExpr.varKinds f)[i]? := by
  rw [List.getElem?_append_left]
  by_contra h
  exact hi (List.getElem?_eq_none (by omega))

/-- **The hypotheses of a reading of a binary node split to its factors**, given the varKinds and the tuples of the
two factors. -/
theorem flowHyps_split_vars (f g c : CExpr R.signature) (hk : CExpr.varKinds c = CExpr.varKinds f ++ CExpr.varKinds g)
    (vb : ℕ) (yy : List (Fin d))
    (hlen : vb + nVars c ≤ yy.length)
    (hrange : ∀ i a, (CExpr.varKinds c)[i]? = some (some a) → slotVal yy (vb + i) < R.readerCount a)
    (hocc : ∀ i, (CExpr.varKinds c)[i]? = some none → yy[vb + i]? = some (occVal (vb + i))) :
    (vb + nVars f ≤ yy.length ∧
      (∀ i a, (CExpr.varKinds f)[i]? = some (some a) → slotVal yy (vb + i) < R.readerCount a) ∧
      ∀ i, (CExpr.varKinds f)[i]? = some none → yy[vb + i]? = some (occVal (vb + i))) ∧
    (vb + nVars f + nVars g ≤ yy.length ∧
      (∀ i a, (CExpr.varKinds g)[i]? = some (some a) → slotVal yy (vb + nVars f + i) < R.readerCount a) ∧
      ∀ i, (CExpr.varKinds g)[i]? = some none →
        yy[vb + nVars f + i]? = some (occVal (vb + nVars f + i))) := by
  have hn : nVars c = nVars f + nVars g := by simp [nVars, hk]
  refine ⟨⟨by omega, fun i a hi => hrange i a ?_, fun i hi => hocc i ?_⟩,
    ⟨by omega, fun i a hi => ?_, fun i hi => ?_⟩⟩
  · rw [hk, varKinds_append_left f g (by rw [hi]; simp)]; exact hi
  · rw [hk, varKinds_append_left f g (by rw [hi]; simp)]; exact hi
  · have := hrange (nVars f + i) a (by rw [hk, varKinds_append_right]; exact hi)
    rwa [← Nat.add_assoc] at this
  · have := hocc (nVars f + i) (by rw [hk, varKinds_append_right]; exact hi)
    rwa [← Nat.add_assoc] at this

/-- The position of a moved selection is the moved position. -/
theorem posOf_move_lt (h : R.Perms) : ∀ (σ : SelWord R) (j : ℕ) (hj : j < σ.length),
    R.posOf (SelWord.move h σ) j = R.moveAt h (σ[j]'hj).1 (R.posOf σ j)
  | [], _, hj => absurd hj (by simp)
  | s :: rest, 0, _ => by
      simp [SelWord.move, RecordDatum.posOf, RecordDatum.moveAt, s.2.isLt]
  | s :: rest, j + 1, hj => by
      have := posOf_move_lt h rest j (by simpa using hj)
      simpa [SelWord.move, RecordDatum.posOf] using this

/-- The position of a suffix is the shifted position. -/
theorem posOf_drop' (σ : SelWord R) (n j : ℕ) : R.posOf (σ.drop n) j = R.posOf σ (j + n) := by
  simp [RecordDatum.posOf, List.getElem?_drop, Nat.add_comm]

/-- **An occurrence read at its output** carries the slots of its output reader layer. -/
theorem flowAgree_occRead (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k) (k : Fin R.signature.coupons) (ls : List (Fin R.letters))
    (hnc : carries k = false) (htyp : R.signature.output k = ls) (vb tb : ℕ) (y t : List (Fin d)) (σ : SelWord R)
    (y' t' : List (Fin d)) (σ' : SelWord R)
    (h : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.comp (.occ k) (.select ls)) vb tb y t σ)
    (h' : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.comp (.occ k) (.select ls)) vb tb y' t'
      σ') :
    FlowAgree code laws X ws letterCup couponOut carries tabOrig tabSteps (.comp (.occ k) (.select ls)) vb tb y t σ
      y' t' σ' := by
  have nsel : nVars (CExpr.select (S := R.signature) ls) = ls.length := by simp [nVars, CExpr.varKinds]
  have nocc : nVars (CExpr.occ (S := R.signature) k) = 1 := rfl
  have hk : ∀ j (hj : j < ls.length),
      (CExpr.varKinds (CExpr.comp (S := R.signature) (.occ k) (.select ls)))[1 + j]? = some (some ls[j]) := by
    intro j hj
    rw [show CExpr.varKinds (CExpr.comp (S := R.signature) (.occ k) (.select ls)) =
      CExpr.varKinds (CExpr.occ (S := R.signature) k) ++ CExpr.varKinds (CExpr.select (S := R.signature) ls) from rfl,
      ← nocc, varKinds_append_right]
    simp [CExpr.varKinds, hj]
  have read : ∀ (yy tt : List (Fin d)) (ss : SelWord R),
      FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.comp (.occ k) (.select ls)) vb tb yy tt ss →
      ∃ ℓ, flowC (laws := laws) code X ws letterCup couponOut (.comp (.occ k) (.select ls))
          ((yy.drop vb).take (nVars (CExpr.comp (S := R.signature) (.occ k) (.select ls))))
          ((tt.drop tb).take (nTurns X ws letterCup (.comp (.occ k) (.select ls)))) ss =
          outSel couponOut (readsOn ls) ℓ [] ∧
        ∀ j < ls.length, R.posOf (outSel couponOut (readsOn ls) ℓ []) j = slotVal yy (vb + 1 + j) := by
    intro yy tt ss hh
    have hl := hh.2.1
    rw [nVars_comp, nocc, nsel] at hl
    obtain ⟨ℓ, hℓ⟩ := readsLabels_isSome ls ((yy.drop (vb + 1)).take ls.length) (by simp; omega) fun j hj => by
      rw [slotVal_loc yy (vb + 1) _ hj]
      have := hh.2.2.1 (1 + j) _ (hk j hj)
      rwa [← Nat.add_assoc] at this
    have hcl : (couponOut k (topC code (.occ k)
        (((yy.drop vb).take (nVars (CExpr.comp (S := R.signature) (.occ k) (.select ls)))).take 1)) ss).length =
        ls.length := by
      have := congrArg List.length (couponLetters k (topC code (.occ k)
        (((yy.drop vb).take (nVars (CExpr.comp (S := R.signature) (.occ k) (.select ls)))).take 1)) ss hh.1)
      simp only [SelWord.letters, List.length_map] at this
      rw [this, htyp]
    refine ⟨ℓ, ?_, fun j hj => ?_⟩
    · have hd : ((yy.drop vb).take (nVars (CExpr.comp (S := R.signature) (.occ k) (.select ls)))).drop 1 =
          (yy.drop (vb + 1)).take ls.length := by
        rw [nVars_comp, nocc, nsel, drop_loc]
      simp only [flowC]
      rw [show nVars (CExpr.occ (S := R.signature) k) = 1 from rfl, hd, hℓ]
      dsimp only
      rw [outSel_readsOn_append, List.drop_eq_nil_of_le (le_of_eq ?_), List.append_nil]
      convert hcl using 3
    · rw [posOf_outSel_readsOn_nil couponOut _ ℓ, readsPos_eq_slotVal hℓ hj, slotVal_loc yy (vb + 1) _ hj]
  obtain ⟨ℓ, hF, hpos⟩ := read y t σ h
  obtain ⟨ℓ', hF', hpos'⟩ := read y' t' σ' h'
  have ho : ∀ j < ls.length,
      (outOrigins X ws letterCup tabOrig (.comp (.occ k) (.select ls)) vb tb).getD j .occOut = .var (vb + 1 + j) := by
    intro j hj
    simp only [outOrigins]
    rw [getD_map_occOut _ rfl]
    simp [List.getD_eq_getElem?_getD, hj, PosSrc.through, nocc]
  have hlet : (outLettersC X ws (.comp (S := R.signature) (.occ k) (.select ls))) = ls := rfl
  refine ⟨?_, ?_, fun j hj ha => ?_, fun j hj _ he => ?_, fun p hp => ?_⟩
  · rw [hF]; exact letters_outSel_readsOn_nil couponOut _ ℓ
  · rw [hF']; exact letters_outSel_readsOn_nil couponOut _ ℓ'
  · rw [hlet] at hj
    rw [ho j hj] at ha
    rw [hF, hF', hpos j hj, hpos' j hj]
    exact ha.2
  · rw [hlet] at hj
    rw [ho j hj]
    rw [hF, hF', hpos j hj, hpos' j hj] at he
    exact ⟨by simp, he⟩
  · simp [strandSteps, occReadNode, hnc] at hp

/-- **A decoder read at its output beside the identity of its leg** (Lemmas 14.36 and 14.37) carries the slots of
its reader
layer at the outputs but the leg; the leg keeps the position the decoder writes, an output of an occurrence, and the
strands of the decoder have no link. -/
theorem flowAgree_occReadLeg (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k) (k : Fin R.signature.coupons) (ls : List (Fin R.letters))
    (w : ℕ × Bool) (htyp : R.signature.output k = ls ++ (portWordAt ws w).map X.letterOf) (vb tb : ℕ)
    (y t : List (Fin d)) (σ : SelWord R) (y' t' : List (Fin d)) (σ' : SelWord R)
    (h : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal
      (.comp (.occ k) (.tensor (.select ls) (.identity w))) vb tb y t σ)
    (h' : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal
      (.comp (.occ k) (.tensor (.select ls) (.identity w))) vb tb y' t' σ') :
    FlowAgree code laws X ws letterCup couponOut carries tabOrig tabSteps
      (.comp (.occ k) (.tensor (.select ls) (.identity w))) vb tb y t σ y' t' σ' := by
  have nsel : nVars (CExpr.select (S := R.signature) ls) = ls.length := by simp [nVars, CExpr.varKinds]
  have nocc : nVars (CExpr.occ (S := R.signature) k) = 1 := rfl
  have nleg : nVars (CExpr.tensor (S := R.signature) (.select ls) (.identity w)) = ls.length := by
    rw [nVars_tensor, nsel]; rfl
  have nall : nVars (CExpr.comp (S := R.signature) (.occ k) (.tensor (.select ls) (.identity w))) =
      1 + ls.length := by rw [nVars_comp, nocc, nleg]
  have hk : ∀ j (hj : j < ls.length), (CExpr.varKinds (CExpr.comp (S := R.signature) (.occ k)
      (.tensor (.select ls) (.identity w))))[1 + j]? = some (some ls[j]) := by
    intro j hj
    rw [show CExpr.varKinds (CExpr.comp (S := R.signature) (.occ k) (.tensor (.select ls) (.identity w))) =
      CExpr.varKinds (CExpr.occ (S := R.signature) k) ++
        CExpr.varKinds (CExpr.tensor (S := R.signature) (.select ls) (.identity w)) from rfl,
      ← nocc, varKinds_append_right]
    simp [CExpr.varKinds, hj]
  have read : ∀ (yy tt : List (Fin d)) (ss : SelWord R),
      FlowHyps code laws X ws letterCup couponOut carries isStrip occVal
        (.comp (.occ k) (.tensor (.select ls) (.identity w))) vb tb yy tt ss →
      ∃ ℓ, ∃ τ : SelWord R, flowC (laws := laws) code X ws letterCup couponOut
          (.comp (.occ k) (.tensor (.select ls) (.identity w)))
          ((yy.drop vb).take (nVars (CExpr.comp (S := R.signature) (.occ k) (.tensor (.select ls) (.identity w)))))
          ((tt.drop tb).take (nTurns X ws letterCup (.comp (.occ k) (.tensor (.select ls) (.identity w))))) ss =
          outSel couponOut (readsOn ls) ℓ [] ++ τ ∧ SelWord.letters τ = (portWordAt ws w).map X.letterOf ∧
        ∀ j < ls.length, R.posOf (outSel couponOut (readsOn ls) ℓ []) j = slotVal yy (vb + 1 + j) := by
    intro yy tt ss hh
    have hl := hh.2.1
    rw [nall] at hl
    obtain ⟨ℓ, hℓ⟩ := readsLabels_isSome ls ((yy.drop (vb + 1)).take ls.length) (by simp; omega) fun j hj => by
      rw [slotVal_loc yy (vb + 1) _ hj]
      have := hh.2.2.1 (1 + j) _ (hk j hj)
      rwa [← Nat.add_assoc] at this
    have hd : ((yy.drop vb).take (nVars (CExpr.comp (S := R.signature) (.occ k)
        (.tensor (.select ls) (.identity w))))).drop 1 = (yy.drop (vb + 1)).take ls.length := by
      rw [nall, drop_loc]
    set g := topC code (.occ k) (((yy.drop vb).take
      (nVars (CExpr.comp (S := R.signature) (.occ k) (.tensor (.select ls) (.identity w))))).take 1) with hg
    have hlet := couponLetters k g ss hh.1
    have hcl : (couponOut k g ss).length = ls.length + (portWordAt ws w).length := by
      have := congrArg List.length hlet
      simp only [SelWord.letters, List.length_map] at this
      rw [this, htyp]
      simp
    refine ⟨ℓ, (couponOut k g ss).drop ls.length, ?_, ?_, fun j hj => ?_⟩
    · simp only [flowC]
      rw [show nVars (CExpr.occ (S := R.signature) k) = 1 from rfl, hd, ← hg]
      simp only [nsel, List.take_take, min_self, List.drop_take, Nat.sub_self, List.take_zero,
        topC_identity, SelWord.move_one, inLen, hℓ]
      rw [outSel_readsOn_append, List.drop_eq_nil_of_le (by simp [hcl]), List.append_nil]
    · rw [SelWord.letters_drop, hlet, htyp, List.drop_left' (by simp)]
    · rw [posOf_outSel_readsOn_nil couponOut _ ℓ, readsPos_eq_slotVal hℓ hj, slotVal_loc yy (vb + 1) _ hj]
  obtain ⟨ℓ, τ, hF, hτ, hpos⟩ := read y t σ h
  obtain ⟨ℓ', τ', hF', hτ', hpos'⟩ := read y' t' σ' h'
  have hA : ∀ (ℓ₀ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)) (τ₀ : SelWord R) (j : ℕ),
      j < ls.length → R.posOf (outSel couponOut (readsOn ls) ℓ₀ [] ++ τ₀) j =
        R.posOf (outSel couponOut (readsOn ls) ℓ₀ []) j := by
    intro ℓ₀ τ₀ j hj
    have hl : (outSel couponOut (readsOn (S := R.signature) ls) ℓ₀ []).length = ls.length := by
      have := congrArg List.length (letters_outSel_readsOn_nil couponOut ls ℓ₀)
      simpa [SelWord.letters] using this
    simp only [RecordDatum.posOf]
    rw [List.getElem?_append_left (by omega)]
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
  have hlet : outLettersC X ws (.comp (S := R.signature) (.occ k) (.tensor (.select ls) (.identity w))) =
      ls ++ (portWordAt ws w).map X.letterOf := rfl
  refine ⟨?_, ?_, fun j _ ha => ?_, fun j _ hne he => ?_, fun p hp => ?_⟩
  · rw [hF, SelWord.letters_append, letters_outSel_readsOn_nil couponOut _ ℓ, hτ]; rfl
  · rw [hF', SelWord.letters_append, letters_outSel_readsOn_nil couponOut _ ℓ', hτ']; rfl
  · rw [ho j] at ha
    split_ifs at ha with hj
    · rw [hF, hF', hA ℓ τ j hj, hA ℓ' τ' j hj, hpos j hj, hpos' j hj]
      exact ha.2
    · exact absurd rfl ha.1
  · rw [ho j] at hne ⊢
    split_ifs at hne ⊢ with hj
    · rw [hF, hF', hA ℓ τ j hj, hA ℓ' τ' j hj, hpos j hj, hpos' j hj] at he
      exact ⟨by simp, he⟩
    · exact absurd rfl hne
  · simp [strandSteps, occReadNode, outOrigins, PosSrc.through, List.getD_eq_getElem?_getD,
      List.getElem?_replicate] at hp
    obtain ⟨⟨a, -, rfl⟩, -, h2⟩ := hp
    split_ifs at h2 <;> simp at h2

variable (code laws X ws letterCup couponOut carries isStrip tabOrig tabSteps) in
/-- **The tables of a compressed expression satisfy their links.** -/
def TablesOK : CExpr R.signature → Prop
  | .table l s t => TableAgree code laws X ws letterCup couponOut carries isStrip tabOrig tabSteps l s t
  | .comp f g => TablesOK f ∧ TablesOK g
  | .tensor f g => TablesOK f ∧ TablesOK g
  | _ => True

/-- A non-default entry read with default is a member. -/
theorem mem_of_getD_ne {l : List PosSrc} {k : ℕ} {x : PosSrc} (h : l.getD k .occOut = x) (hx : x ≠ .occOut) :
    x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hk : l[k]? with
  | none => rw [hk] at h; exact absurd h.symm hx
  | some o => rw [hk] at h; simp only [Option.getD_some] at h; subst h; exact List.mem_of_getElem? hk

/-- An origin passed through an inner list that is an input comes from an input of the inner list. -/
theorem through_eq_inp {inner : List PosSrc} {o : PosSrc} {j : ℕ} (h : PosSrc.through inner o = .inp j) :
    PosSrc.inp j ∈ inner := by
  cases o with
  | inp j' => exact mem_of_getD_ne h (by simp)
  | turn _ => simp [PosSrc.through] at h
  | var _ => simp [PosSrc.through] at h
  | occOut => simp [PosSrc.through] at h

/-- A shifted input origin is a shifted input. -/
theorem shiftInp_eq_inp {n : ℕ} {o : PosSrc} {j : ℕ} (h : PosSrc.shiftInp n o = .inp j) :
    ∃ j', o = .inp j' ∧ j = j' + n := by
  cases o with
  | inp j' => simp only [PosSrc.shiftInp, PosSrc.inp.injEq] at h; exact ⟨j', rfl, h.symm⟩
  | turn _ => simp [PosSrc.shiftInp] at h
  | var _ => simp [PosSrc.shiftInp] at h
  | occOut => simp [PosSrc.shiftInp] at h

/-- **The input origins of an expression are letters of its input.** -/
theorem inp_lt : ∀ (c : CExpr R.signature) (vb tb : ℕ),
    TablesOK code laws X ws letterCup couponOut carries isStrip tabOrig tabSteps c →
    (∀ j, PosSrc.inp j ∈ outOrigins X ws letterCup tabOrig c vb tb → j < inLen ws c) ∧
      ∀ p ∈ strandSteps X ws letterCup carries tabOrig tabSteps c vb tb,
        (∀ j, p.1 = .inp j → j < inLen ws c) ∧ (∀ j, p.2 = .inp j → j < inLen ws c)
  | .occ k, _, _, _ => ⟨fun j hj => by simp [outOrigins] at hj, fun p hp => by simp [strandSteps] at hp⟩
  | .read _, _, _, _ => ⟨fun j hj => by simp [outOrigins] at hj, fun p hp => by
      simp only [strandSteps, List.mem_singleton] at hp
      subst hp
      exact ⟨fun j hj => by simp at hj, fun j hj => by simp at hj; simp [inLen, ← hj]⟩⟩
  | .select ls, _, _, _ => ⟨fun j hj => by simp [outOrigins] at hj, fun p hp => by
      simp only [strandSteps, List.mem_map, List.mem_range] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      exact ⟨fun j hj => by simp at hj, fun j hj => by simp at hj; simp [inLen, ← hj, hi]⟩⟩
  | .identity q, _, _, _ => ⟨fun j hj => by simpa [outOrigins, inLen] using hj, fun p hp => by simp [strandSteps] at hp⟩
  | .cup q, _, _, _ => ⟨fun j hj => by simp [outOrigins] at hj, fun p hp => by
      simp only [strandSteps, turnDiagPairs, List.mem_map, List.mem_range] at hp
      obtain ⟨i, -, rfl⟩ := hp
      exact ⟨fun j hj => by simp at hj, fun j hj => by simp at hj⟩⟩
  | .cap q, _, _, _ => ⟨fun j hj => by simp [outOrigins] at hj, fun p hp => by
      by_cases h0 : turnCoords X letterCup ws (.cap q) = []
      · simp only [strandSteps, h0, ↓reduceIte, List.not_mem_nil] at hp
      simp only [strandSteps, h0, ↓reduceIte, turnDiagPairs, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨i, hi, rfl⟩ | ⟨i, -, rfl⟩
      · exact ⟨fun j hj => by simp at hj, fun j hj => by simp at hj; simp [inLen, ← hj, hi]⟩
      · exact ⟨fun j hj => by simp at hj, fun j hj => by simp at hj⟩⟩
  | .table l s t, _, tb, hT => by
      obtain ⟨-, hsrc, hstep, -⟩ := hT
      have key : ∀ o, TabSrcOK X ws letterCup l s t o → ∀ j, PosSrc.shiftTurn tb o = .inp j →
          j < inLen ws (.table (S := R.signature) l s t) := by
        intro o ho j hj
        cases o with
        | inp j' =>
            simp only [PosSrc.shiftTurn, PosSrc.inp.injEq] at hj
            subst hj
            exact ho
        | turn _ => simp [PosSrc.shiftTurn] at hj
        | var _ => exact ho.elim
        | occOut => simp [PosSrc.shiftTurn] at hj
      refine ⟨fun j hj => ?_, fun p hp => ?_⟩
      · simp only [outOrigins, List.mem_map] at hj
        obtain ⟨o, ho, e⟩ := hj
        exact key o (hsrc o ho) j e
      · simp only [strandSteps, List.mem_map] at hp
        obtain ⟨p₀, hp₀, rfl⟩ := hp
        exact ⟨key _ (hstep p₀ hp₀).1, key _ (hstep p₀ hp₀).2⟩
  | .comp f g, vb, tb, hT => by
      obtain ⟨hf, hfs⟩ := inp_lt f vb tb hT.1
      have hl : inLen ws (CExpr.comp (S := R.signature) f g) = inLen ws f := rfl
      refine ⟨fun j hj => ?_, fun p hp => ?_⟩
      · simp only [outOrigins, List.mem_map] at hj
        obtain ⟨o, -, e⟩ := hj
        rw [hl]; exact hf j (through_eq_inp e)
      · simp only [strandSteps] at hp
        split_ifs at hp
        · simp at hp
        · rcases List.mem_append.mp hp with hp | hp
          · exact hfs p hp
          · simp only [List.mem_filter, List.mem_map] at hp
            obtain ⟨⟨q, -, rfl⟩, -⟩ := hp
            exact ⟨fun j hj => hf j (through_eq_inp hj), fun j hj => hf j (through_eq_inp hj)⟩
  | .tensor f g, vb, tb, hT => by
      obtain ⟨hf, hfs⟩ := inp_lt f vb tb hT.1
      obtain ⟨hg, hgs⟩ := inp_lt g (vb + nVars f) (tb + nTurns X ws letterCup f) hT.2
      have hl : inLen ws (CExpr.tensor (S := R.signature) f g) = inLen ws f + inLen ws g := rfl
      refine ⟨fun j hj => ?_, fun p hp => ?_⟩
      · simp only [outOrigins, List.mem_append, List.mem_map] at hj
        rcases hj with hj | ⟨o, ho, e⟩
        · have := hf j hj; omega
        · obtain ⟨j', rfl, rfl⟩ := shiftInp_eq_inp e
          have := hg j' ho; omega
      · simp only [strandSteps, List.mem_append, List.mem_map] at hp
        rcases hp with hp | ⟨q, hq, rfl⟩
        · obtain ⟨h1, h2⟩ := hfs p hp
          exact ⟨fun j hj => by have := h1 j hj; omega, fun j hj => by have := h2 j hj; omega⟩
        · obtain ⟨h1, h2⟩ := hgs q hq
          refine ⟨fun j hj => ?_, fun j hj => ?_⟩
          · obtain ⟨j', e, rfl⟩ := shiftInp_eq_inp hj
            have := h1 j' e; omega
          · obtain ⟨j', e, rfl⟩ := shiftInp_eq_inp hj
            have := h2 j' e; omega

/-- **A composite agrees along its strands** when its factors do. -/
theorem flowAgree_comp (f g : CExpr R.signature) (hor : (occReadNode carries f g || occReadLeg carries f g) = false)
    (hfg : outLettersC X ws f = inLettersC X ws g) (vb tb : ℕ)
    (hlenf : (outOrigins X ws letterCup tabOrig f vb tb).length = (outLettersC X ws f).length)
    (y t : List (Fin d)) (σ : SelWord R)
    (y' t' : List (Fin d)) (σ' : SelWord R)
    (h : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.comp f g) vb tb y t σ)
    (h' : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.comp f g) vb tb y' t' σ')
    (IHf : ∀ σ σ' : SelWord R, FlowHyps code laws X ws letterCup couponOut carries isStrip occVal f vb tb y t σ →
      FlowHyps code laws X ws letterCup couponOut carries isStrip occVal f vb tb y' t' σ' →
      FlowAgree code laws X ws letterCup couponOut carries tabOrig tabSteps f vb tb y t σ y' t' σ')
    (IHg : ∀ σ σ' : SelWord R, FlowHyps code laws X ws letterCup couponOut carries isStrip occVal g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y t σ →
      FlowHyps code laws X ws letterCup couponOut carries isStrip occVal g (vb + nVars f) (tb + nTurns X ws letterCup f)
        y' t' σ' →
      FlowAgree code laws X ws letterCup couponOut carries tabOrig tabSteps g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y t σ y' t' σ') :
    FlowAgree code laws X ws letterCup couponOut carries tabOrig tabSteps (.comp f g) vb tb y t σ y' t' σ' := by
  obtain ⟨hor1, hor2⟩ := Bool.or_eq_false_iff.mp hor
  have hnv := nVars_comp f g
  have hnt := nTurns_comp X ws letterCup f g
  have et : ∀ tt : List (Fin d), ((tt.drop tb).take (nTurns X ws letterCup (.comp f g))).take
      (nTurns X ws letterCup f) = (tt.drop tb).take (nTurns X ws letterCup f) := fun tt => by rw [hnt, take_loc]
  have et2 : ∀ tt : List (Fin d), ((tt.drop tb).take (nTurns X ws letterCup (.comp f g))).drop
      (nTurns X ws letterCup f) = (tt.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) :=
    fun tt => by rw [hnt, drop_loc]
  have eF : ∀ (yy tt : List (Fin d)) (ss : SelWord R),
      flowC (laws := laws) code X ws letterCup couponOut (.comp f g) ((yy.drop vb).take (nVars (CExpr.comp f g)))
        ((tt.drop tb).take (nTurns X ws letterCup (.comp f g))) ss =
      flowC (laws := laws) code X ws letterCup couponOut g ((yy.drop (vb + nVars f)).take (nVars g))
        ((tt.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g))
        (flowC (laws := laws) code X ws letterCup couponOut f ((yy.drop vb).take (nVars f))
          ((tt.drop tb).take (nTurns X ws letterCup f)) ss) := by
    intro yy tt ss
    simp only [flowC]
    rw [loc_take yy vb f g _ hnv, loc_drop yy vb f g _ hnv, et, et2]
  have split : ∀ (yy tt : List (Fin d)) (ss : SelWord R),
      FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.comp f g) vb tb yy tt ss →
      FlowHyps code laws X ws letterCup couponOut carries isStrip occVal f vb tb yy tt ss ∧
        (SelWord.letters (flowC (laws := laws) code X ws letterCup couponOut f ((yy.drop vb).take (nVars f))
            ((tt.drop tb).take (nTurns X ws letterCup f)) ss) = inLettersC X ws g →
          FlowHyps code laws X ws letterCup couponOut carries isStrip occVal g (vb + nVars f)
            (tb + nTurns X ws letterCup f) yy tt
            (flowC (laws := laws) code X ws letterCup couponOut f ((yy.drop vb).take (nVars f))
              ((tt.drop tb).take (nTurns X ws letterCup f)) ss)) := by
    intro yy tt ss ⟨hl, hlen, hr, ho, hT, hc⟩
    obtain ⟨⟨hlf, hrf, hof⟩, ⟨hlg, hrg, hog⟩⟩ :=
      flowHyps_split_vars (occVal := occVal) f g (.comp f g) rfl vb yy hlen hr ho
    simp only [StrandCompatibleC, hor1, hor2, Bool.or_self, Bool.false_eq_true, ite_false] at hc
    rw [loc_take yy vb f g _ hnv, loc_drop yy vb f g _ hnv, et, et2] at hc
    rw [hnt] at hT
    exact ⟨⟨hl, hlf, hrf, hof, by omega, hc.1⟩, fun hlet => ⟨hlet, by omega, hrg, hog, by omega, hc.2⟩⟩
  obtain ⟨hf, hg⟩ := split y t σ h
  obtain ⟨hf', hg'⟩ := split y' t' σ' h'
  obtain ⟨hFl, hFl', hC3f, hC4f, hC5f⟩ := IHf σ σ' hf hf'
  obtain ⟨hGl, hGl', hC3g, hC4g, hC5g⟩ := IHg _ _ (hg (hFl.trans hfg)) (hg' (hFl'.trans hfg))
  have tr : ∀ o : PosSrc, PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb) o ≠ .occOut →
      (PosSrc.Agree y t σ y' t' σ' (PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb) o) ↔
        PosSrc.Agree y t (flowC (laws := laws) code X ws letterCup couponOut f ((y.drop vb).take (nVars f))
            ((t.drop tb).take (nTurns X ws letterCup f)) σ) y' t'
          (flowC (laws := laws) code X ws letterCup couponOut f ((y'.drop vb).take (nVars f))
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
  · simp only [strandSteps, hor1, Bool.false_eq_true, ite_false, List.mem_append, List.mem_filter, List.mem_map,
      decide_eq_true_eq] at hp
    rcases hp with hp | ⟨⟨q, hq, rfl⟩, hne⟩
    · exact hC5f p hp
    · rw [tr _ hne.1, tr _ hne.2]
      exact hC5g q hq

/-- Reading a concatenation with default at `k` reads the first list when `k` is below its length,
    and the second list at `k` minus that length otherwise. -/
theorem getD_append_occOut (l₁ l₂ : List PosSrc) (k : ℕ) :
    (l₁ ++ l₂).getD k .occOut = if k < l₁.length then l₁.getD k .occOut else l₂.getD (k - l₁.length) .occOut := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with hk
  · rw [List.getElem?_append_left hk]
  · rw [List.getElem?_append_right (by omega)]

/-- The position of a concatenation at `k` is that of the first part when `k` is below its length
    `m`, and that of the second part at `k - m` otherwise. -/
theorem posOf_append_of (s₁ s₂ : SelWord R) {m : ℕ} (hm : s₁.length = m) (k : ℕ) :
    R.posOf (s₁ ++ s₂) k = if k < m then R.posOf s₁ k else R.posOf s₂ (k - m) := by
  split_ifs with hk
  · exact posOf_append_left s₁ s₂ (by omega)
  · obtain ⟨i, rfl⟩ : ∃ i, k = m + i := ⟨k - m, by omega⟩
    rw [← hm, posOf_append_right, Nat.add_sub_cancel_left]

/-- **A tensor product agrees along its strands** when its factors do: the input of the first factor is moved by the
list of the second, the same bijection at both readings. -/
theorem flowAgree_tensor (f g : CExpr R.signature) (vb tb : ℕ)
    (hlenf : (outOrigins X ws letterCup tabOrig f vb tb).length = (outLettersC X ws f).length)
    (hbound : ∀ j, PosSrc.inp j ∈ outOrigins X ws letterCup tabOrig f vb tb → j < inLen ws f)
    (hbsteps : ∀ p ∈ strandSteps X ws letterCup carries tabOrig tabSteps f vb tb,
      (∀ j, p.1 = .inp j → j < inLen ws f) ∧ (∀ j, p.2 = .inp j → j < inLen ws f))
    (y t : List (Fin d)) (σ : SelWord R) (y' t' : List (Fin d)) (σ' : SelWord R)
    (h : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.tensor f g) vb tb y t σ)
    (h' : FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.tensor f g) vb tb y' t' σ')
    (IHf : ∀ σ σ' : SelWord R, FlowHyps code laws X ws letterCup couponOut carries isStrip occVal f vb tb y t σ →
      FlowHyps code laws X ws letterCup couponOut carries isStrip occVal f vb tb y' t' σ' →
      FlowAgree code laws X ws letterCup couponOut carries tabOrig tabSteps f vb tb y t σ y' t' σ')
    (IHg : ∀ σ σ' : SelWord R, FlowHyps code laws X ws letterCup couponOut carries isStrip occVal g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y t σ →
      FlowHyps code laws X ws letterCup couponOut carries isStrip occVal g (vb + nVars f) (tb + nTurns X ws letterCup f)
        y' t' σ' →
      FlowAgree code laws X ws letterCup couponOut carries tabOrig tabSteps g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y t σ y' t' σ') :
    FlowAgree code laws X ws letterCup couponOut carries tabOrig tabSteps (.tensor f g) vb tb y t σ y' t' σ' := by
  have hnv := nVars_tensor f g
  have hnt := nTurns_tensor X ws letterCup f g
  have hn : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
  have et : ∀ tt : List (Fin d), ((tt.drop tb).take (nTurns X ws letterCup (.tensor f g))).take
      (nTurns X ws letterCup f) = (tt.drop tb).take (nTurns X ws letterCup f) := fun tt => by rw [hnt, take_loc]
  have et2 : ∀ tt : List (Fin d), ((tt.drop tb).take (nTurns X ws letterCup (.tensor f g))).drop
      (nTurns X ws letterCup f) = (tt.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) :=
    fun tt => by rw [hnt, drop_loc]
  -- the list of the second factor, the same at every reading with the occurrence values `occVal`
  obtain ⟨G, hG⟩ : ∃ G : R.Perms, G = topC code g ((List.range (nVars g)).map fun i => occVal (vb + nVars f + i)) :=
    ⟨_, rfl⟩
  have htop : ∀ yy : List (Fin d), (∀ i, (CExpr.varKinds g)[i]? = some none →
      yy[vb + nVars f + i]? = some (occVal (vb + nVars f + i))) →
      topC code g ((yy.drop (vb + nVars f)).take (nVars g)) = G := by
    intro yy hy
    rw [hG]
    refine topC_congr code g _ _ fun i hi => ?_
    have hil : i < nVars g := (List.getElem?_eq_some_iff.mp hi).1
    rw [List.getElem?_take_of_lt hil, List.getElem?_drop, hy i hi]
    simp [hil]
  have eF : ∀ (yy tt : List (Fin d)) (ss : SelWord R),
      flowC (laws := laws) code X ws letterCup couponOut (.tensor f g) ((yy.drop vb).take (nVars (CExpr.tensor f g)))
        ((tt.drop tb).take (nTurns X ws letterCup (.tensor f g))) ss =
      flowC (laws := laws) code X ws letterCup couponOut f ((yy.drop vb).take (nVars f))
          ((tt.drop tb).take (nTurns X ws letterCup f))
          (SelWord.move (topC code g ((yy.drop (vb + nVars f)).take (nVars g))) (ss.take (inLen ws f))) ++
        flowC (laws := laws) code X ws letterCup couponOut g ((yy.drop (vb + nVars f)).take (nVars g))
          ((tt.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g)) (ss.drop (inLen ws f)) := by
    intro yy tt ss
    simp only [flowC]
    rw [loc_take yy vb f g _ hnv, loc_drop yy vb f g _ hnv, et, et2]
  have split : ∀ (yy tt : List (Fin d)) (ss : SelWord R),
      FlowHyps code laws X ws letterCup couponOut carries isStrip occVal (.tensor f g) vb tb yy tt ss →
      FlowHyps code laws X ws letterCup couponOut carries isStrip occVal f vb tb yy tt
          (SelWord.move G (ss.take (inLen ws f))) ∧
        FlowHyps code laws X ws letterCup couponOut carries isStrip occVal g (vb + nVars f)
          (tb + nTurns X ws letterCup f) yy tt (ss.drop (inLen ws f)) := by
    intro yy tt ss ⟨hl, hlen, hr, ho, hT, hc⟩
    obtain ⟨⟨hlf, hrf, hof⟩, ⟨hlg, hrg, hog⟩⟩ :=
      flowHyps_split_vars (occVal := occVal) f g (.tensor f g) rfl vb yy hlen hr ho
    simp only [StrandCompatibleC] at hc
    rw [loc_take yy vb f g _ hnv, loc_drop yy vb f g _ hnv, et, et2, htop yy hog] at hc
    rw [hnt] at hT
    have hlt : SelWord.letters ss = inLettersC X ws f ++ inLettersC X ws g := hl
    refine ⟨⟨?_, hlf, hrf, hof, by omega, hc.1⟩, ⟨?_, by omega, hrg, hog, by omega, hc.2⟩⟩
    · rw [SelWord.letters_move]
      simp only [SelWord.letters, List.map_take] at hlt ⊢
      rw [hlt, ← hn, List.take_left' rfl]
    · simp only [SelWord.letters, List.map_drop] at hlt ⊢
      rw [hlt, ← hn, List.drop_left' rfl]
  obtain ⟨hf, hg⟩ := split y t σ h
  obtain ⟨hf', hg'⟩ := split y' t' σ' h'
  obtain ⟨hFl, hFl', hC3f, hC4f, hC5f⟩ := IHf _ _ hf hf'
  obtain ⟨hGl, hGl', hC3g, hC4g, hC5g⟩ := IHg _ _ hg hg'
  have eF' : ∀ (yy tt : List (Fin d)) (ss : SelWord R),
      (∀ i, (CExpr.varKinds g)[i]? = some none → yy[vb + nVars f + i]? = some (occVal (vb + nVars f + i))) →
      flowC (laws := laws) code X ws letterCup couponOut (.tensor f g) ((yy.drop vb).take (nVars (CExpr.tensor f g)))
        ((tt.drop tb).take (nTurns X ws letterCup (.tensor f g))) ss =
      flowC (laws := laws) code X ws letterCup couponOut f ((yy.drop vb).take (nVars f))
          ((tt.drop tb).take (nTurns X ws letterCup f))
          (SelWord.move G (ss.take (inLen ws f))) ++
        flowC (laws := laws) code X ws letterCup couponOut g ((yy.drop (vb + nVars f)).take (nVars g))
          ((tt.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g)) (ss.drop (inLen ws f)) := by
    intro yy tt ss hy
    rw [eF, htop yy hy]
  have hogy := hg.2.2.2.1
  have hogy' := hg'.2.2.2.1
  have hlσ : SelWord.letters σ = SelWord.letters σ' := h.1.trans h'.1.symm
  have hσl : σ.length = inLen ws f + inLen ws g := by
    have := congrArg List.length h.1
    simp only [SelWord.letters, List.length_map, inLettersC, List.length_append, length_inLettersC] at this
    exact this
  have hσl' : σ'.length = inLen ws f + inLen ws g := by
    have := congrArg List.length h'.1
    simp only [SelWord.letters, List.length_map, inLettersC, List.length_append, length_inLettersC] at this
    exact this
  have tr_f : ∀ o : PosSrc, (∀ j, o = .inp j → j < inLen ws f) →
      (PosSrc.Agree y t σ y' t' σ' o ↔ PosSrc.Agree y t
        (SelWord.move G (σ.take (inLen ws f))) y' t'
        (SelWord.move G (σ'.take (inLen ws f))) o) := by
    intro o ho
    cases o with
    | inp j =>
        have hj := ho j rfl
        have hj1 : j < (σ.take (inLen ws f)).length := by simp; omega
        have hj2 : j < (σ'.take (inLen ws f)).length := by simp; omega
        have hlet : ((σ.take (inLen ws f))[j]'hj1).1 = ((σ'.take (inLen ws f))[j]'hj2).1 := by
          have e := congrArg (fun L => L[j]?) hlσ
          simp only [SelWord.letters, List.getElem?_map, List.getElem?_eq_getElem (show j < σ.length by omega),
            List.getElem?_eq_getElem (show j < σ'.length by omega), Option.map_some, Option.some.injEq] at e
          simpa using e
        have hp1 : R.posOf (σ.take (inLen ws f)) j = R.posOf σ j := by simp [RecordDatum.posOf, hj]
        have hp2 : R.posOf (σ'.take (inLen ws f)) j = R.posOf σ' j := by simp [RecordDatum.posOf, hj]
        simp only [PosSrc.Agree, PosSrc.val, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        rw [posOf_move_lt _ _ j hj1, posOf_move_lt _ _ j hj2, hp1, hp2, hlet]
        exact ⟨fun e => by rw [e], fun e => (moveAtEquiv _ _).injective e⟩
    | turn i => exact Iff.rfl
    | var i => exact Iff.rfl
    | occOut => exact Iff.rfl
  have tr_g : ∀ o : PosSrc, PosSrc.Agree y t σ y' t' σ' (PosSrc.shiftInp (inLen ws f) o) ↔
      PosSrc.Agree y t (σ.drop (inLen ws f)) y' t' (σ'.drop (inLen ws f)) o := by
    intro o
    cases o with
    | inp j =>
        simp only [PosSrc.Agree, PosSrc.shiftInp, PosSrc.val, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        rw [posOf_drop', posOf_drop']
    | turn i => exact Iff.rfl
    | var i => exact Iff.rfl
    | occOut => exact Iff.rfl
  have hbd : ∀ k j, (outOrigins X ws letterCup tabOrig f vb tb).getD k .occOut = .inp j → j < inLen ws f :=
    fun k j e => hbound j (mem_of_getD_ne e (by simp))
  have hm : (flowC (laws := laws) code X ws letterCup couponOut f ((y.drop vb).take (nVars f))
      ((t.drop tb).take (nTurns X ws letterCup f))
      (SelWord.move G (σ.take (inLen ws f)))).length =
      (outLettersC X ws f).length := by
    rw [← hFl]; simp [SelWord.letters]
  have hm' : (flowC (laws := laws) code X ws letterCup couponOut f ((y'.drop vb).take (nVars f))
      ((t'.drop tb).take (nTurns X ws letterCup f))
      (SelWord.move G (σ'.take (inLen ws f)))).length =
      (outLettersC X ws f).length := by
    rw [← hFl']; simp [SelWord.letters]
  have hO : ∀ k, (outOrigins X ws letterCup tabOrig (.tensor f g) vb tb).getD k .occOut =
      if k < (outLettersC X ws f).length then (outOrigins X ws letterCup tabOrig f vb tb).getD k .occOut
      else PosSrc.shiftInp (inLen ws f)
        ((outOrigins X ws letterCup tabOrig g (vb + nVars f) (tb + nTurns X ws letterCup f)).getD
          (k - (outLettersC X ws f).length) .occOut) := by
    intro k
    simp only [outOrigins]
    rw [getD_append_occOut, hlenf, getD_map_occOut _ rfl]
  refine ⟨?_, ?_, fun k hk ha => ?_, fun k hk hne he => ?_, fun p hp => ?_⟩
  · rw [eF' y t σ hogy, SelWord.letters_append, hFl, hGl]; rfl
  · rw [eF' y' t' σ' hogy', SelWord.letters_append, hFl', hGl']; rfl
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
  · simp only [strandSteps, List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · rw [tr_f _ (hbsteps p hp).1, tr_f _ (hbsteps p hp).2]
      exact hC5f p hp
    · rw [tr_g, tr_g]
      exact hC5g q hq

/-- The output origins have one entry per output letter, when the tables are admissible. -/
theorem length_outOrigins_ok : ∀ (c : CExpr R.signature) (vb tb : ℕ),
    TablesOK code laws X ws letterCup couponOut carries isStrip tabOrig tabSteps c →
    (outOrigins X ws letterCup tabOrig c vb tb).length = (outLettersC X ws c).length
  | .occ _, _, _, _ => by simp [outOrigins, outLettersC]
  | .read _, _, _, _ => rfl
  | .select _, _, _, _ => by simp [outOrigins, outLettersC]
  | .identity _, _, _, _ => by simp [outOrigins, outLettersC]
  | .cup _, _, _, _ => by simp [outOrigins, outLettersC, length_dualWord]
  | .cap _, _, _, _ => rfl
  | .table l s t, _, _, hT => by simp [outOrigins, outLettersC, hT.1]
  | .comp f g, vb, tb, hT => by
      simp only [outOrigins, outLettersC, List.length_map]
      exact length_outOrigins_ok g _ _ hT.2
  | .tensor f g, vb, tb, hT => by
      simp only [outOrigins, outLettersC, List.length_append, List.length_map]
      rw [length_outOrigins_ok f _ _ hT.1, length_outOrigins_ok g _ _ hT.2]

/-- **Two compatible readings agree along the strands of a compressed expression** (Lemmas 14.23 and 14.34): at two
readings with the same occurrence values, reader values in range and compatible turn tuples, the positions at the output
agree exactly where their origins agree (off the outputs of occurrences), and the two origins of every link agree
together. -/
theorem agree_flow (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k) (y t y' t' : List (Fin d)) :
    ∀ (c : CExpr R.signature) (vb tb : ℕ) (σ σ' : SelWord R), LetTyped X ws c →
      TablesOK code laws X ws letterCup couponOut carries isStrip tabOrig tabSteps c →
      FlowHyps code laws X ws letterCup couponOut carries isStrip occVal c vb tb y t σ →
      FlowHyps code laws X ws letterCup couponOut carries isStrip occVal c vb tb y' t' σ' →
      FlowAgree code laws X ws letterCup couponOut carries tabOrig tabSteps c vb tb y t σ y' t' σ'
  | .occ k, vb, tb, σ, σ', _, _, h, h' => flowAgree_occ couponLetters k vb tb y t σ y' t' σ' h h'
  | .read a, vb, tb, σ, σ', _, _, h, h' => flowAgree_read a vb tb y t σ y' t' σ' h h'
  | .select ls, vb, tb, σ, σ', _, _, h, h' => flowAgree_select ls vb tb y t σ y' t' σ' h h'
  | .identity q, vb, tb, σ, σ', _, _, h, h' => flowAgree_identity q vb tb y t σ y' t' σ' h h'
  | .cup q, vb, tb, σ, σ', _, _, h, h' => flowAgree_cup q vb tb y t σ y' t' σ' h h'
  | .cap q, vb, tb, σ, σ', _, _, h, h' => flowAgree_cap q vb tb y t σ y' t' σ' h h'
  | .table l s t₀, vb, tb, σ, σ', _, hT, h, h' => flowAgree_table l s t₀ hT vb tb y t σ y' t' σ' h h'
  | .comp f g, vb, tb, σ, σ', htyp, hT, h, h' => by
      obtain ⟨htf, htg, hfg⟩ := htyp
      by_cases hor : occReadNode carries f g = true
      · obtain ⟨k, ls, rfl, rfl, hnc⟩ := eq_of_occReadNode hor
        exact flowAgree_occRead couponLetters k ls hnc hfg vb tb y t σ y' t' σ' h h'
      · have hor' : occReadNode carries f g = false := by simpa using hor
        by_cases hleg : occReadLeg carries f g = true
        · obtain ⟨k, ls, w, rfl, rfl, -⟩ := eq_of_occReadLeg hleg
          exact flowAgree_occReadLeg couponLetters k ls w hfg vb tb y t σ y' t' σ' h h'
        · have hleg' : occReadLeg carries f g = false := by simpa using hleg
          exact flowAgree_comp f g (by rw [hor', hleg']; rfl) hfg vb tb (length_outOrigins_ok f vb tb hT.1) y t σ
            y' t' σ' h h'
            (fun σ σ' => agree_flow couponLetters y t y' t' f vb tb σ σ' htf hT.1)
            (fun σ σ' => agree_flow couponLetters y t y' t' g _ _ σ σ' htg hT.2)
  | .tensor f g, vb, tb, σ, σ', htyp, hT, h, h' =>
      flowAgree_tensor f g vb tb (length_outOrigins_ok f vb tb hT.1) (inp_lt f vb tb hT.1).1 (inp_lt f vb tb hT.1).2
        y t σ y' t' σ' h h'
        (fun σ σ' => agree_flow couponLetters y t y' t' f vb tb σ σ' htyp.1 hT.1)
        (fun σ σ' => agree_flow couponLetters y t y' t' g _ _ σ σ' htyp.2 hT.2)

end Agree

/-! ## The strand graph of an expression -/

section Graph

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- **The links of the strand graph** of an expression at offsets `0`: the links of the expression between origins, and
every output letter with its origin. -/
def StrandLink (c : CExpr R.signature) : PosSrc ⊕ ℕ → PosSrc ⊕ ℕ → Prop
  | .inl a, .inl b => (a, b) ∈ strandSteps X ws letterCup carries tabOrig tabSteps c 0 0
  | .inr k, .inl o => k < (outLettersC X ws c).length ∧ o ≠ .occOut ∧
      (outOrigins X ws letterCup tabOrig c 0 0).getD k .occOut = o
  | _, _ => False

/-- The agreement of two readings at a node of the strand graph: at an origin, or at an output letter. -/
def AgreeNode {d : ℕ} (y t : List (Fin d)) (σ F : SelWord R) (y' t' : List (Fin d)) (σ' F' : SelWord R) :
    PosSrc ⊕ ℕ → Prop
  | .inl o => PosSrc.Agree y t σ y' t' σ' o
  | .inr k => R.posOf F k = R.posOf F' k

/-- **Agreement propagates along the strand graph**: two readings that agree along the strands of an expression agree
at the two ends of every path of links. -/
theorem agreeNode_eqvGen {d : ℕ} {code : R.Perms ↪ Fin d} {laws : R.Laws}
    {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R} (c : CExpr R.signature)
    {y t y' t' : List (Fin d)} {σ σ' : SelWord R}
    (H : FlowAgree code laws X ws letterCup couponOut carries tabOrig tabSteps c 0 0 y t σ y' t' σ') {a b : PosSrc ⊕ ℕ}
    (hab : Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) a b) :
    AgreeNode y t σ (flowC (laws := laws) code X ws letterCup couponOut c ((y.drop 0).take (nVars c))
        ((t.drop 0).take (nTurns X ws letterCup c)) σ) y' t' σ'
        (flowC (laws := laws) code X ws letterCup couponOut c ((y'.drop 0).take (nVars c))
          ((t'.drop 0).take (nTurns X ws letterCup c)) σ') a ↔
      AgreeNode y t σ (flowC (laws := laws) code X ws letterCup couponOut c ((y.drop 0).take (nVars c))
        ((t.drop 0).take (nTurns X ws letterCup c)) σ) y' t' σ'
        (flowC (laws := laws) code X ws letterCup couponOut c ((y'.drop 0).take (nVars c))
          ((t'.drop 0).take (nTurns X ws letterCup c)) σ') b := by
  obtain ⟨-, -, hC3, hC4, hC5⟩ := H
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

end Graph

end SymPlGH.Record.Direct
