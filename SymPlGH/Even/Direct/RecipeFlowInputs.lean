module

public import SymPlGH.Even.Direct.Lifted.LiftedOwnerFitsTD
public import SymPlGH.Even.Direct.Route.RouteFlowInputsNone
public import SymPlGH.Even.Direct.Cut.CutGraphInputsRead
public import SymPlGH.Even.Direct.Lifted.LiftedFlowAtF
public import SymPlGH.Even.Direct.SelAgreeUnsummed
public import SymPlGH.Even.Direct.NodeReadsFlow

/-!
# The inputs of the transports of an owner recipe at the lifts

Lemma 14.34 (the decorated input words of the transports), read in the
labelled frame of Lemma 14.24. The inputs of the transports of a recipe (`passInputs`) sit
at distinct word nodes of the recipe (`CutGraph.passInputs_keys`, `CutGraph.passInputs_nodup`), so an owner node run on
them has its keys in order (`keysOK_owner`). The values read by a reader at the inputs of a recipe are read arm by
arm (`RecipeInputsL`, `recipeInputsL_comp`, `recipeInputsL_tensor`), and at a transport they are the source of the
coupon read at the lift of its table (`recipeInputsL_transport`).

A recipe flowing off its cut pairs (`RecipeFlowsFL`) carries every word agreeing with its source through its atoms;
when the condition at the transports holds at every atom on the words agreeing with the source of the atom, it holds
for the recipe (`flowInputsL_of_recipeFlowsFL`). It holds at an atom without a transport for every word
(`flowInputsL_atom_noTransport`), and at a transport, whose readers of the read inputs carry the word unchanged, when
the word at the table is the input there: for a word agreeing with the source off the summed letters, when the source
has no summed letter and the input has the letters and the positions of the source (`flowInputsL_atom_transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation}

/-! ## The values read at the inputs -/

section Values

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (outP : CExpr R₀.signature → H) (ws : WordProgram)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (trLabel : ℕ)
  {M : Type} (iv : H → CExpr R₀.signature → DecoSel R₀ M → SelWord RT) (ev : AccTerm → M) (I : ℕ → SelWord RT)

/-- **A reader reads the inputs of a recipe at a right lift**: at every word node of the recipe, its value is the
input of the recipe at the node, read by the reader of the lift of the node. -/
def RecipeInputsL (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm) : Prop :=
  ∀ k, offW ≤ k → k < offW + wordCount (recipeC NT ws ra cutsAt r) →
    I k = wordLiftAtL outP iv ρ (recipeC NT ws ra cutsAt r) (k - offW)
      ((((CutGraph.passInputs NT ws ra cutsAt segs cw cv trLabel r offW offV ms).lookup k).getD (.lit [])).map ev)

/-- The arms of a composite are read at their inputs. -/
theorem recipeInputsL_comp {ρ : H} {f g : Recipe} {offW offV : ℕ} {ms : List AccTerm}
    (h : RecipeInputsL outP ws NT ra cutsAt segs cw cv trLabel iv ev I ρ (.comp f g) offW offV ms) :
    RecipeInputsL outP ws NT ra cutsAt segs cw cv trLabel iv ev I ρ f offW offV ms ∧
      RecipeInputsL outP ws NT ra cutsAt segs cw cv trLabel iv ev I ρ g
        (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
        (memOut NT ws ra cutsAt segs cw cv f offW offV ms) := by
  have wc : wordCount (recipeC NT ws ra cutsAt (.comp f g)) =
      wordCount (recipeC NT ws ra cutsAt f) + wordCount (recipeC NT ws ra cutsAt g) := rfl
  have hc : recipeC NT ws ra cutsAt (.comp f g) =
      .comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
  refine ⟨fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
  · rw [h k h1 (by omega), hc, wordLiftAtL_comp_lt outP iv ρ _ _ (by omega)]
    simp only [CutGraph.passInputs]
    rw [lookup_append_left_of _ _ k fun e he => by
      have := CutGraph.passInputs_keys NT ws ra cutsAt segs cw cv trLabel g _ _ _ e he; omega]
  · rw [h k (by omega) (by omega), hc, wordLiftAtL_comp_ge outP iv ρ _ _ (by omega),
      show k - offW - wordCount (recipeC NT ws ra cutsAt f) = k - (offW + wordCount (recipeC NT ws ra cutsAt f)) by
        omega]
    simp only [CutGraph.passInputs]
    rw [lookup_append_right_of _ _ k fun e he => by
      have := CutGraph.passInputs_keys NT ws ra cutsAt segs cw cv trLabel f _ _ _ e he; omega]

/-- The arms of a tensor product are read at their inputs, the first at the left lift of the output of the second. -/
theorem recipeInputsL_tensor {ρ : H} {f g : Recipe} {offW offV : ℕ} {ms : List AccTerm}
    (h : RecipeInputsL outP ws NT ra cutsAt segs cw cv trLabel iv ev I ρ (.tensor f g) offW offV ms) :
    RecipeInputsL outP ws NT ra cutsAt segs cw cv trLabel iv ev I (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) f
        offW offV (armIn NT ws ra cutsAt segs f g offV ms) ∧
      RecipeInputsL outP ws NT ra cutsAt segs cw cv trLabel iv ev I ρ g
        (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
        (ms.drop (f.segSrc segs ra).length) := by
  have wc : wordCount (recipeC NT ws ra cutsAt (.tensor f g)) =
      wordCount (recipeC NT ws ra cutsAt f) + wordCount (recipeC NT ws ra cutsAt g) := rfl
  have hc : recipeC NT ws ra cutsAt (.tensor f g) =
      .tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
  refine ⟨fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
  · rw [h k h1 (by omega), hc, wordLiftAtL_tensor_lt outP iv ρ _ _ (by omega)]
    simp only [CutGraph.passInputs]
    rw [lookup_append_left_of _ _ k fun e he => by
      have := CutGraph.passInputs_keys NT ws ra cutsAt segs cw cv trLabel g _ _ _ e he; omega]
  · rw [h k (by omega) (by omega), hc, wordLiftAtL_tensor_ge outP iv ρ _ _ (by omega),
      show k - offW - wordCount (recipeC NT ws ra cutsAt f) = k - (offW + wordCount (recipeC NT ws ra cutsAt f)) by
        omega]
    simp only [CutGraph.passInputs]
    rw [lookup_append_right_of _ _ k fun e he => by
      have := CutGraph.passInputs_keys NT ws ra cutsAt segs cw cv trLabel f _ _ _ e he; omega]

/-- **The input of a transport is its source read at the lift of its table** (Lemma 14.34): the segments of its
source under their arriving members. -/
theorem recipeInputsL_transport {ρ : H} {l s t offW offV : ℕ} {ms : List AccTerm} (hL : NT.listOne l = true)
    (hl : l = trLabel)
    (h : RecipeInputsL outP ws NT ra cutsAt segs cw cv trLabel iv ev I ρ (.coupon l s t) offW offV ms) :
    I (offW + inWords NT ws l (ra s) (ra t)) =
      iv ρ (.table l (ra s, false) (ra t, false)) ((segSel (segs (ra s)) ms).map ev) := by
  have hT := one_le_wordCount_tableExpr (NT := NT) (ws := ws) (l := l) (s := ra s) (t := ra t)
  have hw := wordCount_couponExpr_listOne (ws := ws) (s := ra s) (t := ra t) hL
  have hc : recipeC NT ws ra cutsAt (.coupon l s t) = couponExpr NT ws l (ra s) (ra t) := rfl
  rw [h _ (Nat.le_add_right _ _) (by rw [hc]; omega), hc, Nat.add_sub_cancel_left,
    wordLiftAtL_couponExpr_table outP ws NT iv ρ l (ra s) (ra t) hL]
  subst hl
  simp [CutGraph.passInputs, hL]

end Values

/-! ## The condition at the transports along a recipe -/

section Flow

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool) (free : List ℕ)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (mr : MemberReading R₀ RT) (P : DecoProgram) (pl : H → ℕ × Bool → mr.Lift) (ev : AccTerm → mr.M)
  (y : List (Fin d)) (O : ℕ → SelWord RT) (trLabel : ℕ) (inp : ℕ → TSel R₀.readerCount)

/-- **The condition at the transports of an atom on the words agreeing with its source** (Lemma 14.34): every word
agreeing with the source of the atom off the summed letters meets the condition at the transports of the atom. -/
def AtomInputsL (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm) : Prop :=
  ∀ σ : TSel R₀.readerCount, SelAgreeL sm (sideLetters X ws (srcPorts ra r)) σ
      (sideDenL mr P outP pl segs ρ (srcPorts ra r) ms ev) →
    T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ
      (recipeC NT ws ra cutsAt r) ((y.drop offV).take (nVars (recipeC NT ws ra cutsAt r)))
      (oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt r) offW) offW σ

/-- **The condition at the transports along a recipe flowing off its cut pairs** (Lemma 14.34): a recipe carries every
word agreeing with its source through its atoms (`pass_flow_fl`), so the condition at its transports holds on every word
agreeing with its source when it holds so at every atom. -/
theorem flowInputsL_of_recipeFlowsFL : ∀ (ρ : H) (r : Recipe) (offW offV offT : ℕ) (ms : List AccTerm),
    offV + nVars (recipeC NT ws ra cutsAt r) ≤ y.length →
    RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt
      segs cw cv mr P pl ev y O ρ r offW offV offT ms →
    AtAtomsL outP NT ws ra cutsAt segs cw cv
      (AtomInputsL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF sm NT ra cutsAt segs mr P pl
        ev y O trLabel inp) ρ r offW offV ms →
    AtomInputsL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF sm NT ra cutsAt segs mr P pl ev
      y O trLabel inp ρ r offW offV ms
  | ρ, .comp f g, offW, offV, offT, ms, hy, ⟨hf, hg, htl, hlet, hJ⟩, ⟨af, ag⟩ => by
      intro σ hσ
      have hc : recipeC NT ws ra cutsAt (.comp f g) =
          .comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
      have hy' := hy
      rw [hc, nVars_comp_eq] at hy'
      have IHf := flowInputsL_of_recipeFlowsFL ρ f offW offV offT ms (by omega) hf af σ hσ
      have hFf := pass_flow_fl T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra
        cutsAt segs cw cv mr P pl ev y O ρ f offW offV offT ms (by omega) hf σ hσ
      rw [hlet, hJ] at hFf
      have IHg := flowInputsL_of_recipeFlowsFL ρ g _ _ _ _ (by omega) hg ag _ hFf.2
      rw [hc]
      have ey1 : ((y.drop offV).take (nVars (.comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)))).take
          (nVars (recipeC NT ws ra cutsAt f)) = (y.drop offV).take (nVars (recipeC NT ws ra cutsAt f)) := by
        rw [List.take_take, nVars_comp_eq]; congr 1; omega
      have ey2 : ((y.drop offV).take (nVars (.comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)))).drop
          (nVars (recipeC NT ws ra cutsAt f)) =
          (y.drop (offV + nVars (recipeC NT ws ra cutsAt f))).take (nVars (recipeC NT ws ra cutsAt g)) := by
        rw [nVars_comp_eq, List.take_add, List.drop_left' (by rw [List.length_take, List.length_drop]; omega),
          List.drop_drop]
      have et : oracleTurns hr (SelAlg.explicit RT) O
          (.comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)) offW =
          oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt f) offW ++
            oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt g)
              (offW + wordCount (recipeC NT ws ra cutsAt f)) := by
        simp only [oracleTurns, nWord_eq_wordCount]
      unfold LiftedLetters.FlowInputsL
      split_ifs
      rw [ey1, ey2, et, List.take_left' htl, List.drop_left' htl, nWord_eq_wordCount]
      exact ⟨IHf, IHg⟩
  | ρ, .tensor f g, offW, offV, offT, ms, hy, ⟨hf, hg, htl, _, hin, _, hAb, hmove⟩, ⟨af, ag⟩ => by
      intro σ hσ
      have hc : recipeC NT ws ra cutsAt (.tensor f g) =
          .tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
      have hy' := hy
      rw [hc, nVars_tensor_eq] at hy'
      have hsrc : sideDenL mr P outP pl segs ρ (srcPorts ra (.tensor f g)) ms ev =
          sideDenL mr P outP pl segs (permLift (rowPermL outP id (srcPorts ra g)) ρ) (srcPorts ra f)
              (ms.take (f.segSrc segs ra).length) ev ++
            sideDenL mr P outP pl segs ρ (srcPorts ra g) (ms.drop (f.segSrc segs ra).length) ev := by
        rw [show srcPorts ra (.tensor f g) = srcPorts ra f ++ srcPorts ra g from rfl, sideDenL_append,
          ← segSrc_eq_flatMap]
      rw [hsrc, show srcPorts ra (.tensor f g) = srcPorts ra f ++ srcPorts ra g from rfl, sideLetters_append] at hσ
      obtain ⟨h1, h2⟩ := SelAgreeL.split sm hσ
      rw [List.take_left' hAb] at h1
      rw [List.drop_left' hAb] at h2
      have IHf := flowInputsL_of_recipeFlowsFL _ f offW offV offT _ (by omega) hf af _ (hmove _ h1)
      have IHg := flowInputsL_of_recipeFlowsFL ρ g _ _ _ _ (by omega) hg ag _ h2
      rw [hc]
      have ey1 : ((y.drop offV).take (nVars (.tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)))).take
          (nVars (recipeC NT ws ra cutsAt f)) = (y.drop offV).take (nVars (recipeC NT ws ra cutsAt f)) := by
        rw [List.take_take, nVars_tensor_eq]; congr 1; omega
      have ey2 : ((y.drop offV).take (nVars (.tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)))).drop
          (nVars (recipeC NT ws ra cutsAt f)) =
          (y.drop (offV + nVars (recipeC NT ws ra cutsAt f))).take (nVars (recipeC NT ws ra cutsAt g)) := by
        rw [nVars_tensor_eq, List.take_add, List.drop_left' (by rw [List.length_take, List.length_drop]; omega),
          List.drop_drop]
      have et : oracleTurns hr (SelAlg.explicit RT) O
          (.tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)) offW =
          oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt f) offW ++
            oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt g)
              (offW + wordCount (recipeC NT ws ra cutsAt f)) := by
        simp only [oracleTurns, nWord_eq_wordCount]
      unfold LiftedLetters.FlowInputsL
      rw [ey1, ey2, et, List.take_left' htl, List.drop_left' htl, nWord_eq_wordCount, hin]
      exact ⟨IHf, IHg⟩
  | ρ, .coupon l s t, offW, offV, offT, ms, _, _, h => h
  | ρ, .identity w, offW, offV, offT, ms, _, _, h => h
  | ρ, .cup w, offW, offV, offT, ms, _, _, h => h
  | ρ, .cap w, offW, offV, offT, ms, _, _, h => h

end Flow

/-! ## The atoms -/

section Atoms

variable {n : ℕ} {S : CouponSignature n}

/-- **A tree of readers has no transport.** -/
theorem trOffsets_readTree (trLabel : ℕ) : ∀ (c : CExpr S), IsReadTree c → ∀ off, trOffsets trLabel c off = []
  | .identity _, _, _ => rfl
  | .read _, _, _ => rfl
  | .comp f g, h, off => by
      simp only [trOffsets, trOffsets_readTree trLabel f h.1, trOffsets_readTree trLabel g h.2, List.append_nil]
  | .tensor f g, h, off => by
      simp only [trOffsets, trOffsets_readTree trLabel f h.1, trOffsets_readTree trLabel g h.2, List.append_nil]

/-- **A compiled cap has no transport.** -/
theorem trOffsets_cutCap (trLabel : ℕ) (letter : ℕ × Bool → Fin n) (A : ℕ) :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (off : ℕ), trOffsets trLabel (cutCap (S := S) letter A ts) off = []
  | [], _ => rfl
  | t :: ts, off => by
      simp only [cutCap, cutLayer, readPiece, trOffsets, trOffsets_cutCap trLabel letter A ts, List.append_nil]

/-- **The expression of a coupon has no transport** unless it is a table of list `1` at the label of the
transports. -/
theorem trOffsets_couponExpr {R : RecordDatum L} (trLabel : ℕ) (NT : NodeTables R.signature) (ws : WordProgram)
    (l s t : ℕ) (h : ¬(NT.listOne l = true ∧ l = trLabel)) (off : ℕ) :
    trOffsets trLabel (couponExpr NT ws l s t) off = [] := by
  by_cases hL : NT.listOne l = true
  · have hl : l ≠ trLabel := fun e => h ⟨hL, e⟩
    have hT : ∀ off', trOffsets trLabel (tableExpr NT ws l s t) off' = [] := by
      intro off'
      cases hrd : freshReadOf NT ws l s t with
      | none => simp [tableExpr_of_none hrd, trOffsets, hl]
      | some r =>
          rw [tableExpr_of_some hrd]
          simp [trOffsets, hl,
            trOffsets_readTree trLabel r (isReadTree_of_freshLayer (isFreshLayer_freshReadOf hrd))]
    cases hi : inReadOf NT ws l s t with
    | none => rw [couponExpr_of_noIn hL hi]; exact hT off
    | some ri =>
        rw [couponExpr_of_in hL hi]
        simp [trOffsets, hT, trOffsets_readTree trLabel ri (isReadTree_of_freshLayer (isFreshLayer_inReadOf hi))]
  · simp only [couponExpr, hL, Bool.false_eq_true, ↓reduceIte]
    split
    · split
      · simp [decoderExpr, trOffsets]
      · simp [occExpr, trOffsets]
    · rfl

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (mr : MemberReading R₀ RT) (P : DecoProgram) (pl : H → ℕ × Bool → mr.Lift) (ev : AccTerm → mr.M)
  (y : List (Fin d)) (O : ℕ → SelWord RT) (trLabel : ℕ) (inp : ℕ → TSel R₀.readerCount)

/-- **An atom without a transport meets the condition at the transports** on every word. -/
theorem flowInputsL_atom_noTransport {ρ : H} {r : Recipe} {offW offV : ℕ} {ms : List AccTerm}
    (hr0 : ∀ f g, r ≠ .comp f g) (hr1 : ∀ f g, r ≠ .tensor f g)
    (htr : ∀ l s t, r = .coupon l s t → ¬(NT.listOne l = true ∧ l = trLabel)) :
    AtomInputsL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF sm NT ra cutsAt segs mr P pl ev
      y O trLabel inp ρ r offW offV ms := by
  intro σ _
  refine flowInputsL_of_trOffsets_nil T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp
    ρ _ _ _ offW σ ?_
  cases r with
  | comp f g => exact absurd rfl (hr0 f g)
  | tensor f g => exact absurd rfl (hr1 f g)
  | coupon l s t => exact trOffsets_couponExpr trLabel NT ws l (ra s) (ra t) (htr l s t rfl) offW
  | identity w => rfl
  | cup w => rfl
  | cap w => exact trOffsets_cutCap trLabel _ _ _ offW

/-- **A transport meets the condition at the transports on the words agreeing with its source** (Lemma 14.34): the
readers of its read inputs read their letters at the positions of the source, so they carry such a word unchanged to
the table; the source has no summed letter and the input at the table has the letters and the positions of the
source, so the word there is the input. -/
theorem flowInputsL_atom_transport (hact1 : ∀ t, act t 1 = 1) {ρ : H} {l s t offW offV : ℕ} {ms : List AccTerm}
    (hL : NT.listOne l = true) (yi yf : List (Fin d))
    (hy : (y.drop offV).take (nVars (recipeC NT ws ra cutsAt (.coupon l s t))) = yi ++ yf)
    (hri : ∀ ri, inReadOf NT ws l (ra s) (ra t) = some ri → yi.length = nVars ri ∧
      ReadsAtL ws sm ri yi (sideLetters X ws (srcPorts ra (.coupon l s t)))
        (sideDenL mr P outP pl segs ρ (srcPorts ra (.coupon l s t)) ms ev))
    (hsm : l = trLabel → ∀ a ∈ sideLetters X ws (srcPorts ra (.coupon l s t)), sm a = false)
    (hlet : l = trLabel → TSel.letters (inp (offW + inWords NT ws l (ra s) (ra t))) =
      sideLetters X ws (srcPorts ra (.coupon l s t)))
    (hpos : l = trLabel → ∀ k, (inp (offW + inWords NT ws l (ra s) (ra t))).pos k =
      RT.posOf (sideDenL mr P outP pl segs ρ (srcPorts ra (.coupon l s t)) ms ev) k) :
    AtomInputsL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF sm NT ra cutsAt segs mr P pl ev
      y O trLabel inp ρ (.coupon l s t) offW offV ms := by
  intro σ hσ
  have hc : recipeC NT ws ra cutsAt (.coupon l s t) = couponExpr NT ws l (ra s) (ra t) := rfl
  rw [hy, hc]
  have htab : ∀ (yt tt : List (Fin d)) (σ' : TSel R₀.readerCount) (off : ℕ),
      SelAgreeL sm (sideLetters X ws (srcPorts ra (.coupon l s t))) σ'
        (sideDenL mr P outP pl segs ρ (srcPorts ra (.coupon l s t)) ms ev) →
      off = offW + inWords NT ws l (ra s) (ra t) →
      T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ
        (tableExpr NT ws l (ra s) (ra t)) yt tt off σ' := by
    intro yt tt σ' off hσ' hoff
    have hT : ∀ (yt' tt' : List (Fin d)),
        T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ
          (.table l (ra s, false) (ra t, false)) yt' tt' off σ' := by
      intro yt' tt' hl
      subst hoff
      exact eq_of_selAgreeL_unsummed sm hσ' (hsm hl) (hlet hl) (hpos hl)
    cases hrd : freshReadOf NT ws l (ra s) (ra t) with
    | none => rw [tableExpr_of_none hrd]; exact hT _ _
    | some rf =>
        rw [tableExpr_of_some hrd]
        unfold LiftedLetters.FlowInputsL
        split_ifs
        refine ⟨hT _ _, flowInputsL_of_trOffsets_nil T hreaders code act inProgram outP X ws letterCup couponOutL carries
          tabF trLabel inp ρ _ _ _ _ _ ?_⟩
        exact trOffsets_readTree trLabel rf (isReadTree_of_freshLayer (isFreshLayer_freshReadOf hrd)) _
  cases hi : inReadOf NT ws l (ra s) (ra t) with
  | none =>
      rw [couponExpr_of_noIn hL hi]
      exact htab _ _ σ offW hσ (by rw [inWords_of_none hi, Nat.add_zero])
  | some ri =>
      rw [couponExpr_of_in hL hi]
      obtain ⟨hyl, hR⟩ := hri ri hi
      have hRT := isReadTree_of_freshLayer (isFreshLayer_inReadOf hi)
      have e1 : (yi ++ yf).take (nVars ri) = yi := by rw [← hyl, List.take_left' rfl]
      unfold LiftedLetters.FlowInputsL
      split_ifs
      refine ⟨flowInputsL_of_trOffsets_nil T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF
        trLabel inp ρ _ _ _ _ _ (trOffsets_readTree trLabel ri hRT _), ?_⟩
      rw [e1, (readTree_flow T hreaders code act inProgram outP X ws letterCup couponOutL carries
        (fun _ _ _ _ _ _ => True) tabF hact1 ri hRT ρ
        yi _ σ (readsOKL_of_readsAtL ws sm ri yi _ σ _ hσ hR)).2]
      exact htab _ _ σ _ hσ (by rw [nWord_eq_wordCount]; simp [inWords, hi])

end Atoms

/-! ## The read layers of a node -/

section WithReads

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (trLabel : ℕ) (inp : ℕ → TSel R₀.readerCount)
  (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool))
  {Q : H → CExpr R₀.signature → SelWord RT → Prop} (O : ℕ → SelWord RT)

/-- **A read layer has no transport.** -/
theorem trOffsets_readLayer (a : Fin R₀.letters) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) (q0 : ℕ × Bool) :
    ∀ (row' : List (ℕ × Bool)) (off : ℕ),
      trOffsets trLabel (readLayer (S := R₀.signature) e0 addr q0 (readPiece a u) row') off = []
  | [], _ => rfl
  | q :: row', off => by
      simp only [readLayer, trOffsets, trOffsets_readLayer a u q0 row', List.append_nil]
      split_ifs <;> rfl

/-- **The read layers of a node add no condition at the transports** (Lemma 14.34): a node fitting its oracle meets
the condition with its read layers when it meets it without them. -/
theorem flowInputsL_withReads (ρ : H) (σ : TSel R₀.readerCount) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature) (y : List (Fin d)),
    y.length = nVars (withReads letter endOf e0 addr row pieces c) →
    OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) O Q ρ
      (withReads letter endOf e0 addr row pieces c) 0 →
    T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ c
      (y.take (nVars c)) (oracleTurns hr (SelAlg.explicit RT) O c 0) 0 σ →
    T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ
      (withReads letter endOf e0 addr row pieces c) y
      (oracleTurns hr (SelAlg.explicit RT) O (withReads letter endOf e0 addr row pieces c) 0) 0 σ
  | [], c, y, hy, _, h => by
      have hy' : y.length = nVars c := hy
      rw [List.take_of_length_le (le_of_eq hy')] at h
      exact h
  | st :: rest, c, y, hy, hF, h => by
      have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
        simp only [withReads, List.foldl_cons]
      rw [hW] at hy hF ⊢
      by_cases hq : readPort endOf st ∈ row
      · rw [ite_eq_left hq] at hy hF ⊢
        refine flowInputsL_withReads ρ σ rest _ y hy hF ?_
        have hF' := oracleFitsL_of_withReads (outP := outP) (wp := turnCoords X letterCup ws) (A := SelAlg.explicit RT)
          (O := O) (Q := Q) letter endOf e0 addr row ρ rest _ hF
        have hlen : (oracleTurns hr (SelAlg.explicit RT) O c 0).length = nTurns X ws letterCup c := by
          rw [length_oracleTurns_of_fitsL outP ρ c 0 hF'.1, nTurns, length_wordCoords]
        have hle := nVars_le_withReads letter endOf e0 addr row rest
          (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row))
        have et : oracleTurns hr (SelAlg.explicit RT) O
            (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)) 0 =
            oracleTurns hr (SelAlg.explicit RT) O c 0 ++ oracleTurns hr (SelAlg.explicit RT) O
              (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) (0 + nWord c) := rfl
        unfold LiftedLetters.FlowInputsL
        split_ifs
        refine ⟨?_, flowInputsL_of_trOffsets_nil T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF
          trLabel inp ρ _ _ _ _ _ (trOffsets_readLayer trLabel e0 addr _ _ _ _ _)⟩
        rw [List.take_take, Nat.min_eq_left (by rw [nVars_comp_eq]; omega), et, List.take_left' hlen]
        exact h
      · rw [ite_eq_right hq] at hy hF ⊢
        exact flowInputsL_withReads ρ σ rest _ y hy hF h

end WithReads

/-! ## The owner nodes -/

section Owner

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool) (free : List ℕ)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (mr : MemberReading R₀ RT) (P : DecoProgram) (pl : H → ℕ × Bool → mr.Lift) (ev : AccTerm → mr.M)
  (y : List (Fin d)) (O : ℕ → SelWord RT) (trLabel : ℕ)
  (iv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT) (U : SelWord RT → TSel R₀.readerCount)
  (I : ℕ → SelWord RT)

/-- **The facts of a transport of a recipe at its lift** (Lemma 14.34): the readers of its read inputs read
their letters at the positions of its source, its source has no summed letter, and its source read at the lift of
its table by the reader of the inputs has the letters and the positions of the source. -/
def TransportFactsL (ρ : H) (r : Recipe) (_offW offV : ℕ) (ms : List AccTerm) : Prop :=
  ∀ l s t, r = .coupon l s t → NT.listOne l = true → l = trLabel →
    (∃ yi yf : List (Fin d), (y.drop offV).take (nVars (recipeC NT ws ra cutsAt r)) = yi ++ yf ∧
      ∀ ri, inReadOf NT ws l (ra s) (ra t) = some ri → yi.length = nVars ri ∧
        ReadsAtL ws sm ri yi (sideLetters X ws (srcPorts ra r)) (sideDenL mr P outP pl segs ρ (srcPorts ra r) ms ev)) ∧
    (∀ a ∈ sideLetters X ws (srcPorts ra r), sm a = false) ∧
    TSel.letters (U (iv ρ (.table l (ra s, false) (ra t, false)) ((segSel (segs (ra s)) ms).map ev))) =
      sideLetters X ws (srcPorts ra r) ∧
    ∀ k, (U (iv ρ (.table l (ra s, false) (ra t, false)) ((segSel (segs (ra s)) ms).map ev))).pos k =
      RT.posOf (sideDenL mr P outP pl segs ρ (srcPorts ra r) ms ev) k

/-- **The input of a transport of a recipe is its source** (Lemmas 14.34, 14.36 and 14.37): its source has no summed
letter, and its source read at the lift of its table by the reader of the inputs has the letters and the positions of
the source read at the lift of the coupon. -/
def TransportValueL (ρ : H) (r : Recipe) (_offW _offV : ℕ) (ms : List AccTerm) : Prop :=
  ∀ l s t, r = .coupon l s t → NT.listOne l = true → l = trLabel →
    (∀ a ∈ sideLetters X ws (srcPorts ra r), sm a = false) ∧
    TSel.letters (U (iv ρ (.table l (ra s, false) (ra t, false)) ((segSel (segs (ra s)) ms).map ev))) =
      sideLetters X ws (srcPorts ra r) ∧
    ∀ k, (U (iv ρ (.table l (ra s, false) (ra t, false)) ((segSel (segs (ra s)) ms).map ev))).pos k =
      RT.posOf (sideDenL mr P outP pl segs ρ (srcPorts ra r) ms ev) k

/-- **The condition at the transports at every atom of a recipe** read at its inputs (Lemma 14.34): at a transport by
its facts, elsewhere because the atom has no transport. -/
theorem atomInputsL_of_facts (hact1 : ∀ t, act t 1 = 1) : ∀ (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    RecipeInputsL outP ws NT ra cutsAt segs cw cv trLabel iv ev I ρ r offW offV ms →
    AtAtomsL outP NT ws ra cutsAt segs cw cv
      (TransportFactsL outP X ws sm NT ra cutsAt segs mr P pl ev y trLabel iv U) ρ r offW offV ms →
    AtAtomsL outP NT ws ra cutsAt segs cw cv
      (AtomInputsL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF sm NT ra cutsAt segs mr P pl
        ev y O trLabel (fun k => U (I k))) ρ r offW offV ms
  | ρ, .comp f g, offW, offV, ms, hI, hF => by
      obtain ⟨hIf, hIg⟩ := recipeInputsL_comp outP ws NT ra cutsAt segs cw cv trLabel iv ev I hI
      exact ⟨atomInputsL_of_facts hact1 ρ f offW offV ms hIf hF.1, atomInputsL_of_facts hact1 ρ g _ _ _ hIg hF.2⟩
  | ρ, .tensor f g, offW, offV, ms, hI, hF => by
      obtain ⟨hIf, hIg⟩ := recipeInputsL_tensor outP ws NT ra cutsAt segs cw cv trLabel iv ev I hI
      exact ⟨atomInputsL_of_facts hact1 _ f offW offV _ hIf hF.1, atomInputsL_of_facts hact1 ρ g _ _ _ hIg hF.2⟩
  | ρ, .coupon l s t, offW, offV, ms, hI, hF => by
      by_cases htr : NT.listOne l = true ∧ l = trLabel
      · obtain ⟨⟨yi, yf, hy, hri⟩, hsm, hlet, hpos⟩ := hF l s t rfl htr.1 htr.2
        have hval := recipeInputsL_transport outP ws NT ra cutsAt segs cw cv trLabel iv ev I htr.1 htr.2 hI
        exact flowInputsL_atom_transport T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF sm NT ra
          cutsAt segs mr P pl ev y O trLabel (fun k => U (I k)) hact1 htr.1 yi yf hy hri (fun _ => hsm)
          (fun _ => by rw [hval]; exact hlet) (fun _ k => by rw [hval]; exact hpos k)
      · exact flowInputsL_atom_noTransport T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF
          sm NT ra
          cutsAt segs mr P pl ev y O trLabel _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)
          (fun l' s' t' h => by cases h; exact htr)
  | ρ, .identity w, offW, offV, ms, _, _ =>
      flowInputsL_atom_noTransport T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF
          sm NT ra cutsAt
        segs mr P pl ev y O trLabel _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
  | ρ, .cup w, offW, offV, ms, _, _ =>
      flowInputsL_atom_noTransport T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF
          sm NT ra cutsAt
        segs mr P pl ev y O trLabel _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
  | ρ, .cap w, offW, offV, ms, _, _ =>
      flowInputsL_atom_noTransport T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF
          sm NT ra cutsAt
        segs mr P pl ev y O trLabel _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)

variable (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool))
  (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))

/-- **The inputs of an owner node are read by the reader of the inputs at the lifts of its keys** (Lemma 14.34). -/
theorem recipeInputsL_owner (recipe : Recipe) (x : NodeWG R₀.signature R₀)
    (hx1 : x.1 = withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe))
    (hx2 : x.2.2.1 = CutGraph.passInputs NT ws ra cutsAt segs cw cv trLabel recipe 0 0 []) (ρ : H)
    (leaf fr : ℕ → mr.M) :
    RecipeInputsL outP ws NT ra cutsAt segs cw cv trLabel iv (AccTerm.eval leaf fr) (nodeOL mr outP iv ρ leaf fr x) ρ
      recipe 0 0 [] := by
  intro k _ hk
  obtain ⟨c, mss, tu, car⟩ := x
  simp only at hx1 hx2
  subst hx1 hx2
  show wordLiftAtL outP iv ρ _ k _ = _
  rw [Nat.sub_zero, wordLiftAtL_withReads outP iv letter endOf e0 addr row ρ pieces _ k (by omega)]
  rfl

/-- **The keys of the inputs of an owner node are distinct word nodes of the node.** -/
theorem keysOK_owner (recipe : Recipe) (x : NodeWG R₀.signature R₀)
    (hx1 : x.1 = withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe))
    (hx2 : x.2.2.1 = CutGraph.passInputs NT ws ra cutsAt segs cw cv trLabel recipe 0 0 []) : KeysOK x := by
  refine ⟨by rw [hx2]; exact CutGraph.passInputs_nodup NT ws ra cutsAt segs cw cv trLabel recipe 0 0 [],
    fun e he => ?_⟩
  rw [hx2] at he
  have h1 := (CutGraph.passInputs_keys NT ws ra cutsAt segs cw cv trLabel recipe 0 0 [] e he).2
  have h2 := CutGraph.wordCount_withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe)
  rw [hx1]
  omega

/-- **An owner node meets the condition at its transports at the inputs of its run on the inputs** (Lemma 14.34): with
its oracle fitting the node, its recipe flowing off its cut pairs from an empty source, and the facts of its
transports, the carried positions at the input of every transport of the node are its inputs read at the lifts of the
keys. -/
theorem flowInputsL_owner (hact1 : ∀ t, act t 1 = 1) {Q : H → CExpr R₀.signature → SelWord RT → Prop}
    (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT) (recipe : Recipe) (x x' : NodeWG R₀.signature R₀)
    (hx1 : x.1 = withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe)) (hx' : x'.1 = x.1)
    (hx2 : x'.2.2.1 = CutGraph.passInputs NT ws ra cutsAt segs cw cv trLabel recipe 0 0 []) (ρ : H)
    (leaf fr : ℕ → mr.M) (y : List (Fin d)) (hy : y.length = nVars x.1)
    (hfit : OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) Q ρ x.1 0)
    (hflows : RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra
      cutsAt segs cw cv mr P pl (AccTerm.eval leaf fr) y (nodeOL mr outP wv ρ leaf fr x) ρ recipe 0 0 0 [])
    (hsl : sideLetters X ws (srcPorts ra recipe) = [])
    (hsd : sideDenL mr P outP pl segs ρ (srcPorts ra recipe) [] (AccTerm.eval leaf fr) = [])
    (hfacts : AtAtomsL outP NT ws ra cutsAt segs cw cv
      (TransportFactsL outP X ws sm NT ra cutsAt segs mr P pl (AccTerm.eval leaf fr) y trLabel iv U) ρ recipe 0 0 []) :
    T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel
      (fun k => U (nodeOL mr outP iv ρ leaf fr x' k)) ρ x.1 y
      (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0) 0 [] := by
  have hle := nVars_le_withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe)
  have hI := recipeInputsL_owner outP ws NT ra cutsAt segs cw cv mr trLabel iv letter endOf e0 addr row pieces recipe x'
    (hx'.trans hx1) hx2 ρ leaf fr
  have hA := atomInputsL_of_facts T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF sm NT ra
    cutsAt segs cw cv mr P pl (AccTerm.eval leaf fr) y (nodeOL mr outP wv ρ leaf fr x) trLabel iv U
    (nodeOL mr outP iv ρ leaf fr x') hact1 ρ recipe 0 0 [] hI hfacts
  have hR := flowInputsL_of_recipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF
    sm free NT ra cutsAt segs cw cv mr P pl (AccTerm.eval leaf fr) y (nodeOL mr outP wv ρ leaf fr x) trLabel
    (fun k => U (nodeOL mr outP iv ρ leaf fr x' k)) ρ recipe 0 0 0 []
    (by rw [hx1] at hy; omega) hflows hA [] (by rw [hsl, hsd]; exact ⟨rfl, rfl, fun _ _ h => by simp at h⟩)
  rw [List.drop_zero] at hR
  rw [hx1] at hy hfit ⊢
  exact flowInputsL_withReads T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF trLabel _ letter
    endOf e0 addr row _ ρ [] pieces _ y hy hfit hR

end Owner

end SymPlGH.Record.Direct
