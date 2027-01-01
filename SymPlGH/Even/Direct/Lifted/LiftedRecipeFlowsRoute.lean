module

public import SymPlGH.Even.Direct.Lifted.LiftedFlowAtF
public import SymPlGH.Even.Direct.Lifted.LiftedTensorMoveTD
public import SymPlGH.Even.Direct.TD.TDFrameBridges

/-!
# The flow of a recipe off the cut pairs from its atoms, junctions and tensor moves

Lemmas 14.34 and 14.37, read at the lifts.

The clauses of `RecipeFlowsFL` that count letters, turn slots and members hold at every node of a recipe typed by
segments, under its atom conditions, with its oracle fitting at the lifts (`RecipeNodeOKL`); what is left is the flow of
every atom, the equality of the two readings of every junction (`JunctionDenL`) and the move of the first arm of every
tensor product (`TensorMoveFL`), each at the nodes reached by the recursion (`recipeFlowsFL_of_nodes`).

At the typed datum the words of a list of ports read word by word are the selected word of their segments read from
the left lift of the list (`sideDenL_rdTD`), so the two readings of every junction agree (`junctionDenL_rdTD`), and the
tensor moves hold at every tensor product whose second arm has the permutations of its words composed and its leaves at
its right lift (`tensorMoveFL_rdTD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The length of a list of words read at a right lift -/

section LengthL

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] (mr : MemberReading R₀ RT)
  (P : DecoProgram) (outP : CExpr R₀.signature → H) (pl : H → ℕ × Bool → mr.Lift)
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (ev : AccTerm → mr.M)

/-- **A list of words read at a right lift has the length of the decorated word of its segments.** -/
theorem length_sideDenL : ∀ (ρ : H) (qs : List (ℕ × Bool)) (ms : List AccTerm),
    (qs.flatMap (portSegsAt segs id)).length = ms.length →
    (sideDenL mr P outP pl segs ρ qs ms ev).length = (segDecoWord P (qs.flatMap (portSegsAt segs id))).length
  | _, [], _, _ => rfl
  | ρ, q :: qs, ms, hl => by
      rw [List.flatMap_cons, List.length_append] at hl
      rw [sideDenL, List.length_append, mr.length_den_segSel_reading P _ _ _ ev (by rw [List.length_take]; omega),
        length_sideDenL ρ qs _ (by rw [List.length_drop]; omega), List.flatMap_cons, segDecoWord_append,
        List.length_append]

end LengthL

/-! ## The recursion -/

section Nodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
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
  (y : List (Fin d)) (O : ℕ → SelWord RT) (Q : H → CExpr R₀.signature → SelWord RT → Prop)
  {Rt : RecordDatum L} (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel Rt AccTerm))
  (rail : Letter → Bool) (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel Rt AccTerm) → Prop)

/-- **A node of a recipe in order** (Lemma 14.34): the oracle fits its expression at the right lift, it is typed by
segments, its atom conditions hold, and it has one member per source segment. -/
def RecipeNodeOKL (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm) : Prop :=
  OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) O Q ρ (recipeC NT ws ra cutsAt r) offW ∧
    WordsOK NT ws ra cutsAt segs P X carries r ∧ AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW offV ms ∧
    ms.length = (r.segSrc segs ra).length

/-- **The two readings of a junction agree**: the target of the first arm and the source of the second, under the
members of the target of the first arm. -/
def JunctionDenL (ρ : H) (f g : Recipe) (offW offV : ℕ) (ms : List AccTerm) : Prop :=
  sideDenL mr P outP pl segs ρ (tgtPorts ra f) (memOut NT ws ra cutsAt segs cw cv f offW offV ms) ev =
    sideDenL mr P outP pl segs ρ (srcPorts ra g) (memOut NT ws ra cutsAt segs cw cv f offW offV ms) ev

/-- **The move of the first arm of a tensor product** (Lemma 14.37): a selected word agreeing with the source of the
first arm read at the left lift of the source of the second, moved by the top label of the second arm, agrees with the
source of the first arm read under its members at the left lift of the output of the second. -/
def TensorMoveFL (ρ : H) (f g : Recipe) (offV : ℕ) (ms : List AccTerm) : Prop :=
  ∀ τ : TSel R₀.readerCount, SelAgreeL sm (sideLetters X ws (srcPorts ra f)) τ
      (sideDenL mr P outP pl segs (permLift (rowPermL outP id (srcPorts ra g)) ρ) (srcPorts ra f)
        (ms.take (f.segSrc segs ra).length) ev) →
    SelAgreeL sm (sideLetters X ws (srcPorts ra f))
      (T.moveSel R₀.readerCount hreaders
        (topCL code act inProgram outP (recipeC NT ws ra cutsAt g)
          ((y.drop (offV + nVars (recipeC NT ws ra cutsAt f))).take (nVars (recipeC NT ws ra cutsAt g))) ρ)
        (permLift (inProgram (recipeC NT ws ra cutsAt f)) (permLift (outP (recipeC NT ws ra cutsAt g)) ρ)) τ)
      (sideDenL mr P outP pl segs (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) (srcPorts ra f)
        (armIn NT ws ra cutsAt segs f g offV ms) ev)

/-- **The arms of a composite in order are in order**, the second under the members of the target of the first. -/
theorem recipeNodeOKL_comp {ρ : H} {f g : Recipe} {offW offV : ℕ} {ms : List AccTerm}
    (h : RecipeNodeOKL outP X ws letterCup carries NT ra cutsAt segs cw cv P O Q tabV rail TableOK ρ (.comp f g) offW
      offV ms) :
    RecipeNodeOKL outP X ws letterCup carries NT ra cutsAt segs cw cv P O Q tabV rail TableOK ρ f offW offV ms ∧
      RecipeNodeOKL outP X ws letterCup carries NT ra cutsAt segs cw cv P O Q tabV rail TableOK ρ g
        (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
        (memOut NT ws ra cutsAt segs cw cv f offW offV ms) := by
  obtain ⟨hfit, ⟨hWf, hWg, hkey⟩, ⟨hAf, hAg⟩, hl⟩ := h
  have hc : recipeC NT ws ra cutsAt (.comp f g) =
      .comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
  rw [hc] at hfit
  obtain ⟨h1, h2⟩ := hfit
  rw [nWord_eq_wordCount] at h2
  refine ⟨⟨h1, hWf, hAf, hl⟩, ⟨h2, hWg, hAg, ?_⟩⟩
  rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK f offW offV ms hWf hAf hl]
  exact length_eq_of_key hkey

/-- **The arms of a tensor product in order are in order**, the first under the members of its source multiplied
by the list of the second, at the left lift of the output of the second. -/
theorem recipeNodeOKL_tensor {ρ : H} {f g : Recipe} {offW offV : ℕ} {ms : List AccTerm}
    (h : RecipeNodeOKL outP X ws letterCup carries NT ra cutsAt segs cw cv P O Q tabV rail TableOK ρ (.tensor f g)
      offW offV ms) :
    RecipeNodeOKL outP X ws letterCup carries NT ra cutsAt segs cw cv P O Q tabV rail TableOK
        (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) f offW offV (armIn NT ws ra cutsAt segs f g offV ms) ∧
      RecipeNodeOKL outP X ws letterCup carries NT ra cutsAt segs cw cv P O Q tabV rail TableOK ρ g
        (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
        (ms.drop (f.segSrc segs ra).length) := by
  obtain ⟨hfit, ⟨hWf, hWg⟩, ⟨hAf, hAg⟩, hl⟩ := h
  have hc : recipeC NT ws ra cutsAt (.tensor f g) =
      .tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
  rw [hc] at hfit
  obtain ⟨h1, h2⟩ := hfit
  rw [nWord_eq_wordCount] at h2
  have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
    rw [hl]; exact List.length_append
  refine ⟨⟨h1, hWf, hAf, ?_⟩, ⟨h2, hWg, hAg, ?_⟩⟩
  · simp only [armIn, List.length_map, List.length_take]; omega
  · rw [List.length_drop]; omega

variable (σ : Fin R₀.letters → H)

/-- **The letters of a junction agree**: the target words of the first arm of a composite typed by segments and the
source words of the second have the same letters. -/
theorem sideLetters_junction (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a) {f g : Recipe}
    (hkey : (f.segTgt segs ra).map segKey = (g.segSrc segs ra).map segKey) :
    sideLetters X ws (tgtPorts ra f) = sideLetters X ws (srcPorts ra g) := by
  rw [← letters_segDecoWord_ports P segs X ws hPW, ← letters_segDecoWord_ports P segs X ws hPW,
    ← segTgt_eq_flatMap, ← segSrc_eq_flatMap, segDecoWord_congr_key P hkey]

/-- **The flow of a recipe off the cut pairs from its atoms, junctions and tensor moves** (Lemmas 14.34 and 14.37): at
every node of a recipe in order where an invariant `I` holds, passed to the arms as the recursion of `RecipeFlowsFL`
passes its arguments, let every atom flow, every junction have agreeing readings and every tensor product move its first
arm. Then the recipe flows at its right lift off the pairs `free`: the letters, turn slots and
members are counted by the recipe typed by segments. -/
theorem recipeFlowsFL_of_nodes (hout : ∀ c, outP c = wordPerm σ (outLettersC X ws c))
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hrl : ∀ a, NT.readLetter a = X.letterOf a)
    (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a)
    (I : H → Recipe → ℕ → ℕ → ℕ → List AccTerm → Prop)
    (hIc : ∀ ρ f g offW offV offT ms, I ρ (.comp f g) offW offV offT ms →
      I ρ f offW offV offT ms ∧
        I ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) (memOut NT ws ra cutsAt segs cw cv f offW offV ms))
    (hIt : ∀ ρ f g offW offV offT ms, I ρ (.tensor f g) offW offV offT ms →
      I (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) f offW offV offT (armIn NT ws ra cutsAt segs f g offV ms) ∧
        I ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) (ms.drop (f.segSrc segs ra).length))
    (hatom : ∀ ρ r offW offV offT ms, (∀ f g, r ≠ .comp f g) → (∀ f g, r ≠ .tensor f g) →
      RecipeNodeOKL outP X ws letterCup carries NT ra cutsAt segs cw cv P O Q tabV rail TableOK ρ r offW offV ms →
      I ρ r offW offV offT ms →
      RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt
        segs cw cv mr P pl ev y O ρ r offW offV offT ms)
    (hjun : ∀ ρ f g offW offV offT ms,
      RecipeNodeOKL outP X ws letterCup carries NT ra cutsAt segs cw cv P O Q tabV rail TableOK ρ (.comp f g) offW offV
        ms →
      I ρ (.comp f g) offW offV offT ms → JunctionDenL outP ws NT ra cutsAt segs cw cv mr P pl ev ρ f g offW offV ms)
    (hmove : ∀ ρ f g offW offV offT ms,
      RecipeNodeOKL outP X ws letterCup carries NT ra cutsAt segs cw cv P O Q tabV rail TableOK ρ (.tensor f g) offW
        offV ms →
      I ρ (.tensor f g) offW offV offT ms →
      TensorMoveFL T hreaders code act inProgram outP X ws sm NT ra cutsAt segs mr P pl ev y ρ f g offV ms) :
    ∀ (ρ : H) (r : Recipe) (offW offV offT : ℕ) (ms : List AccTerm),
      RecipeNodeOKL outP X ws letterCup carries NT ra cutsAt segs cw cv P O Q tabV rail TableOK ρ r offW offV ms →
      I ρ r offW offV offT ms →
      RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt
        segs cw cv mr P pl ev y O ρ r offW offV offT ms
  | ρ, .comp f g, offW, offV, offT, ms, hN, hI => by
      obtain ⟨hNf, hNg⟩ := recipeNodeOKL_comp outP X ws letterCup carries NT ra cutsAt segs cw cv P O Q tabV rail
        TableOK hN
      obtain ⟨hIf, hIg⟩ := hIc ρ f g offW offV offT ms hI
      have hfit := hNf.1
      have hkey := hN.2.1.2.2
      refine ⟨recipeFlowsFL_of_nodes hout hws hrl hPW I hIc hIt hatom hjun hmove ρ f offW offV offT ms hNf hIf,
        recipeFlowsFL_of_nodes hout hws hrl hPW I hIc hIt hatom hjun hmove ρ g _ _ _ _ hNg hIg, ?_,
        sideLetters_junction X ws ra segs P hPW hkey, hjun ρ f g offW offV offT ms hN hI⟩
      rw [length_oracleTurns_of_fitsL outP ρ _ offW hfit]
      exact (length_wordCoords _ _).symm
  | ρ, .tensor f g, offW, offV, offT, ms, hN, hI => by
      obtain ⟨hNf, hNg⟩ := recipeNodeOKL_tensor outP X ws letterCup carries NT ra cutsAt segs cw cv P O Q tabV rail
        TableOK hN
      obtain ⟨hIf, hIg⟩ := hIt ρ f g offW offV offT ms hI
      obtain ⟨hfit, hWf, hAf, hlf⟩ := hNf
      have hWg := hNg.2.1
      have hl := hN.2.2.2
      have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        rw [hl]; exact List.length_append
      refine ⟨recipeFlowsFL_of_nodes hout hws hrl hPW I hIc hIt hatom hjun hmove _ f offW offV offT _
          ⟨hfit, hWf, hAf, hlf⟩ hIf,
        recipeFlowsFL_of_nodes hout hws hrl hPW I hIc hIt hatom hjun hmove ρ g _ _ _ _ hNg hIg, ?_, ?_, ?_, ?_, ?_,
        hmove ρ f g offW offV offT ms hN hI⟩
      · rw [length_oracleTurns_of_fitsL outP _ _ offW hfit]
        exact (length_wordCoords _ _).symm
      · rw [rowPermL_wordPerm σ outP X ws id hout, hout (recipeC NT ws ra cutsAt g),
          (letters_recipeC_cuts NT ws ra cutsAt segs P X carries hws hrl g hWg).2.1, segTgt_eq_flatMap ra segs g,
          letters_segDecoWord_ports P segs X ws hPW]
        rfl
      · rw [← length_inLettersC, (letters_recipeC_cuts NT ws ra cutsAt segs P X carries hws hrl f hWf).1,
          segSrc_eq_flatMap ra segs f, letters_segDecoWord_ports P segs X ws hPW]
      · rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK f offW offV _ hWf hAf hlf,
          segTgt_eq_flatMap ra segs f]
      · rw [length_sideDenL mr P outP pl segs ev _ _ _ (by rw [← segSrc_eq_flatMap, List.length_take]; omega),
          ← letters_segDecoWord_ports P segs X ws hPW, List.length_map]
  | ρ, .coupon l s t, offW, offV, offT, ms, hN, hI =>
      hatom ρ _ offW offV offT ms (fun _ _ h => by cases h) (fun _ _ h => by cases h) hN hI
  | ρ, .identity w, offW, offV, offT, ms, hN, hI =>
      hatom ρ _ offW offV offT ms (fun _ _ h => by cases h) (fun _ _ h => by cases h) hN hI
  | ρ, .cup w, offW, offV, offT, ms, hN, hI =>
      hatom ρ _ offW offV offT ms (fun _ _ h => by cases h) (fun _ _ h => by cases h) hN hI
  | ρ, .cap w, offW, offV, offT, ms, hN, hI =>
      hatom ρ _ offW offV offT ms (fun _ _ h => by cases h) (fun _ _ h => by cases h) hN hI

end Nodes

/-! ## The junctions and tensor moves at the typed datum -/

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters)
variable [Fintype H] {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H)
  (outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H)

local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

/-- **At the typed datum a list of ports read word by word is the selected word of its segments read from the left
lift of the list**, every word read from the left lift of its right end. -/
theorem sideDenL_rdTD (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (hX : X.letterOf = lo)
    (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a) :
    ∀ (ρ : H) (qs : List (ℕ × Bool)) (ms : List AccTerm), (qs.flatMap (portSegsAt segs id)).length = ms.length →
      sideDenL 𝓡 P outP (fun (lam : H) (q : ℕ × Bool) => (permLift (outP (.identity q)) lam : H)) segs ρ qs ms ev =
        (𝓡).den P (permLift (rowPermL outP id qs) ρ : H)
          ((segSel (R := R₀) (qs.flatMap (portSegsAt segs id)) ms).map ev)
  | ρ, [], ms, hl => by
      have hm : ms = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
      subst hm
      rfl
  | ρ, q :: qs, ms, hl => by
      rw [List.flatMap_cons, List.length_append] at hl
      have hn : (portSegsAt segs id q).length = (ms.take (portSegsAt segs id q).length).length := by
        rw [List.length_take]; omega
      have hletq : ((segDecoWord P (portSegsAt segs id q)).map Prod.fst).map lo =
          (portWordAt ws q).map X.letterOf := by
        have h := letters_segDecoWord_ports P segs X ws hPW [q]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sideLetters] at h
        rw [← h, hX, List.map_map]
        rfl
      have hq : outP (.identity q) = wordPerm T.σ ((portWordAt ws q).map X.letterOf) := by
        rw [hout]
        rfl
      have e1 : permLift (outP (.identity q)) (permLift (rowPermL outP id qs) ρ) =
          permLift (rowPermL outP id (q :: qs)) ρ := by
        simp only [permLift, rowPermL, portPermL, mul_inv_rev, mul_assoc]
        rfl
      have e2 : outP (.identity q) * permLift (rowPermL outP id (q :: qs)) ρ = permLift (rowPermL outP id qs) ρ := by
        rw [← e1, permLift, mul_inv_cancel_left]
      have hsplit := (𝓡).den_segSel_append_reading P (permLift (rowPermL outP id (q :: qs)) ρ : H)
        (portSegsAt segs id q) (qs.flatMap (portSegsAt segs id)) (ms.take (portSegsAt segs id q).length)
        (ms.drop (portSegsAt segs id q).length) ev hn
      have hlo : (𝓡).lo = lo := rfl
      rw [(𝓡).termLetters_segSel P _ _ hn, hlo, hletq, after_rdTD, ← hq, e2] at hsplit
      conv_rhs => rw [List.flatMap_cons, ← List.take_append_drop (portSegsAt segs id q).length ms]
      rw [hsplit]
      simp only [sideDenL]
      rw [sideDenL_rdTD hout hX hPW ρ qs _ (by rw [List.length_drop]; omega)]
      simp only [e1]

variable (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (cw cv : ℕ → List AccTerm)
  (carries : Fin R₀.signature.coupons → Bool)
  {Rt : RecordDatum L} (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel Rt AccTerm))
  (rail : Letter → Bool) (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel Rt AccTerm) → Prop)

/-- **At the typed datum the two readings of every junction agree** (Lemma 14.37): the target segments of the first arm
of a composite typed by segments are the source segments of the second, and both lists of words are read from the left
lift of their letters. -/
theorem junctionDenL_rdTD (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (hX : X.letterOf = lo)
    (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a) (ρ : H) (f g : Expr) (offW offV : ℕ)
    (ms : List AccTerm) (hW : WordsOK NT ws ra cutsAt segs P X carries (.comp f g))
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK f offW offV ms)
    (hl : ms.length = (f.segSrc segs ra).length) :
    JunctionDenL outP ws NT ra cutsAt segs cw cv 𝓡 P
      (fun (lam : H) (q : ℕ × Bool) => (permLift (outP (.identity q)) lam : H)) ev ρ f g offW offV ms := by
  obtain ⟨hWf, -, hkey⟩ := hW
  have hm := length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK f offW offV ms hWf hA hl
  have hkey' : ((tgtPorts ra f).flatMap (portSegsAt segs id)).map segKey =
      ((srcPorts ra g).flatMap (portSegsAt segs id)).map segKey := by
    rw [← segTgt_eq_flatMap, ← segSrc_eq_flatMap, hkey]
  have hrow : rowPermL outP id (tgtPorts ra f) = rowPermL outP id (srcPorts ra g) := by
    rw [rowPermL_wordPerm T.σ outP X ws id hout, rowPermL_wordPerm T.σ outP X ws id hout]
    exact congrArg (wordPerm T.σ) (sideLetters_junction X ws ra segs P hPW hkey)
  unfold JunctionDenL
  rw [sideDenL_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ outP X ws segs ev hout hX hPW ρ _ _
      (by rw [hm, segTgt_eq_flatMap]),
    sideDenL_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ outP X ws segs ev hout hX hPW ρ _ _
      (by rw [hm, ← length_eq_of_key hkey', segTgt_eq_flatMap]),
    hrow, segSel_congr_key hkey']

variable {d : ℕ} (code : RT.Perms ↪ Fin d) (inProgram : CExpr R₀.signature → H) (sm : Fin R₀.letters → Bool)
  (y : List (Fin d))

/-- **At the typed datum every tensor product moves its first arm** (Lemmas 14.34 and 14.37) when its
second arm has the permutations of its words composed and its leaves at its right lift: the members read at the typed
datum, the words read from the left lifts of their words, the variables read at the leaves and the frames. -/
theorem tensorMoveFL_rdTD [RT.PrincipalReaders]
    (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hunlo : ∀ l a, untyped (T.lo l a) = a)
    (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c)) (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hX : X.letterOf = lo) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a) (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a)
    (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (ρ : H) (f g : Expr) (offV : ℕ) (ms : List AccTerm)
    (hW : WordsOK NT ws ra cutsAt segs P X carries (.tensor f g)) (hms : (f.segSrc segs ra).length ≤ ms.length)
    (hperm : PermsL inProgram outP (recipeC NT ws ra cutsAt g))
    (hleaf : LeavesL (actHom hτ.act hτ.mul) code inProgram outP leaf (recipeC NT ws ra cutsAt g)
      (offV + nVars (recipeC NT ws ra cutsAt f))
      ((y.drop (offV + nVars (recipeC NT ws ra cutsAt f))).take (nVars (recipeC NT ws ra cutsAt g))) ρ) :
    TensorMoveFL T hreaders code act inProgram outP X ws sm NT ra cutsAt segs 𝓡 P
      (fun (lam : H) (q : ℕ × Bool) => (permLift (outP (.identity q)) lam : H)) (AccTerm.eval leaf fr) y ρ f g offV
      ms :=
  tensorMoveL_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ code inProgram outP X ws NT ra cutsAt segs sm
    (fun a => segDecoWord P (segs a)) y hlt hunlo hout hX hPW leaf fr f g offV ms ρ hperm hleaf
    (inProgram_recipeC_srcPorts T P outP segs X ws NT ra cutsAt carries inProgram hin hout hws hrl hPW f hW.1)
    (inProgram_recipeC_srcPorts T P outP segs X ws NT ra cutsAt carries inProgram hin hout hws hrl hPW g hW.2)
    (fun _ _ => rfl) hms

end TD

end SymPlGH.Record.Direct
