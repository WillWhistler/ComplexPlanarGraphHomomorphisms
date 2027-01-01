module

public import SymPlGH.Even.Direct.Lifted.LiftedOwnerFlowsTD
public import SymPlGH.Even.Direct.Lifted.LiftedRecipeAtoms2
public import SymPlGH.Even.Direct.Lifted.LiftedSegLettersTD

/-!
# The atoms of an owner recipe flow at the typed datum

Lemmas 14.34 and 14.37, read at the lifts.

At the typed datum a word of a recipe read from the left lift of its right end has the typed word of its letters there
(`segLettersL_rdTD`). A read cup is read by the members from the left lift of its word, which is the lift its target
is read from, so its value is its target read word by word (`oracle_cup_rdTD`), diagonal by the dual laws; it starts
its strands at its target (`recipeFlowsFL_cup_td`). An identity carries its source (`recipeFlowsFL_identity_td`), an
occurrence and a decoder carry their sides when their readers hold the slots of their letters at the lifts of their
words (`recipeFlowsFL_occ_td`, `recipeFlowsFL_dec_td`), and a cap of rail letters without cuts reads nothing
(`recipeFlowsFL_railCap_td`). With the flows of the read caps and of the tables of list `1` given, every atom of an
owner flows (`recipeFlowsFL_atom_td`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The carried positions at the slots of the tuple -/

section Slots

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (NT : NodeTables R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (mr : MemberReading R₀ RT) (P : DecoProgram) (outP : CExpr R₀.signature → H) (pl : H → ℕ × Bool → mr.Lift)
  (ev : AccTerm → mr.M) {d : ℕ} (y : List (Fin d))

/-- **The carried positions of a recipe at a right lift hold the slots of their letters**: the variable of every
carried position holds the slot of its letter selected by its member from the lift of the letter. -/
def CarriedSlotsYL (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm) : Prop :=
  ∀ p ∈ passCarriedLL NT ws ra cutsAt segs cw cv mr P outP pl ρ r offW offV ms, ∃ t',
    (decoWordAt P p.1.2.1.1 p.1.2.1.2.2)[p.1.2.1.2.1]? = some t' ∧
      slotVal y p.1.2.2 = ((mr.sel p.2 (ev p.1.1) t').2 : ℕ)

/-- The carried slots of a composite give those of its two factors. -/
theorem carriedSlotsYL_comp {ρ : H} {f g : Recipe} {offW offV : ℕ} {ms : List AccTerm}
    (h : CarriedSlotsYL NT ws ra cutsAt segs cw cv mr P outP pl ev y ρ (.comp f g) offW offV ms) :
    CarriedSlotsYL NT ws ra cutsAt segs cw cv mr P outP pl ev y ρ f offW offV ms ∧
      CarriedSlotsYL NT ws ra cutsAt segs cw cv mr P outP pl ev y ρ g
        (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
        (memOut NT ws ra cutsAt segs cw cv f offW offV ms) :=
  ⟨fun p hp => h p (List.mem_append_left _ hp), fun p hp => h p (List.mem_append_right _ hp)⟩

/-- The carried slots of a tensor give those of its two factors. -/
theorem carriedSlotsYL_tensor {ρ : H} {f g : Recipe} {offW offV : ℕ} {ms : List AccTerm}
    (h : CarriedSlotsYL NT ws ra cutsAt segs cw cv mr P outP pl ev y ρ (.tensor f g) offW offV ms) :
    CarriedSlotsYL NT ws ra cutsAt segs cw cv mr P outP pl ev y (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) f
        offW offV (armIn NT ws ra cutsAt segs f g offV ms) ∧
      CarriedSlotsYL NT ws ra cutsAt segs cw cv mr P outP pl ev y ρ g
        (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
        (ms.drop (f.segSrc segs ra).length) :=
  ⟨fun p hp => h p (List.mem_append_left _ hp), fun p hp => h p (List.mem_append_right _ hp)⟩

end Slots

/-! ## The atoms at the typed datum -/

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool) (free : List ℕ)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H) → SelWord RT)
  (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (y : List (Fin d)) (O : ℕ → SelWord RT)

local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ
local notation "𝓅𝓁" => fun (lam : H) (q : ℕ × Bool) => (permLift (outP (CExpr.identity q)) lam : H)

/-- **The value of a read cup of a recipe read by the oracle at the typed datum is its target read word by word**:
the read cup is read by the members from the left lift of its word, which is the left lift of its target. -/
theorem oracle_cup_rdTD (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (hX : X.letterOf = lo)
    (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a)
    (hwcup : ∀ lam q σ, wv lam (.cup q) σ = (𝓡).den P (cupCapLift outP lam (.cup q) : H) σ)
    {ρ : H} {w offW offV : ℕ} {ms : List AccTerm}
    (hO : RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O ρ (.cup w) offW offV ms)
    (hA : (cw offW).length = (segs (ra w)).length) :
    O offW = sideDenL 𝓡 P outP 𝓅𝓁 segs ρ [(ra w, false), (ra w, true)] (cw offW ++ (cw offW).reverse) ev := by
  have hc : recipeC NT ws ra cutsAt (.cup w) = .cup (ra w, false) := rfl
  rw [hO offW le_rfl (by simp [recipeC, translateRecipeCut, wordCount])]
  simp only [passTurns, hc, wordLiftAtL, Nat.sub_self, List.lookup, beq_self_eq_true, Option.getD_some]
  rw [hwcup, sideDenL_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ outP X ws segs ev hout hX hPW ρ _ _
    (by simp [portSegsAt, dualSegs, hA])]
  congr 1
  · simp [cupCapLift, rowPermL, portPermL, portAt, permLift, mul_inv_rev, mul_assoc]; rfl
  · simp [portSegsAt]; rfl

/-- **A read cup of a recipe starts its strands at its target at the typed datum** (Section 12): its value
is its target read word by word, with the typed letters of its word at the left lift of its output and diagonal by the
dual laws of the reading. -/
theorem recipeFlowsFL_cup_td (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (hX : X.letterOf = lo)
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a)
    (hD : (𝓡).DualLaw) (hS : (𝓡).StepDual)
    (hwcup : ∀ lam q σ, wv lam (.cup q) σ = (𝓡).den P (cupCapLift outP lam (.cup q) : H) σ)
    {ρ : H} {w offW offV offT : ℕ} {ms : List AccTerm}
    (hO : RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O ρ (.cup w) offW offV ms)
    (hW : segDecoWord P (segs (ra w)) = P.word (ra w)) (hA : (cw offW).length = (segs (ra w)).length) :
    RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt segs
      cw cv 𝓡 P 𝓅𝓁 ev y O ρ (.cup w) offW offV offT ms := by
  have hO' := oracle_cup_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ outP X ws NT ra cutsAt segs cw cv tabV rail wv ev
    O hout hX hPW hwcup hO hA
  have hval : O offW = (𝓡).den P (permLift (outP (.cup (ra w, false))) ρ : H)
      ((segSel (R := R₀) (segs (ra w) ++ dualSegs (segs (ra w))) (cw offW ++ (cw offW).reverse)).map ev) := by
    rw [hO', sideDenL_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ outP X ws segs ev hout hX hPW ρ _ _
      (by simp [portSegsAt, dualSegs, hA])]
    congr 1
    · have e : outP (.cup (ra w, false)) = outP (.identity (ra w, true)) * outP (.identity (ra w, false)) := by
        rw [hout, hout, hout]
        simp [outLettersC, portWordAt, wordPerm_append]
      show (permLift (rowPermL outP id [(ra w, false), (ra w, true)]) ρ : H) = permLift (outP (.cup (ra w, false))) ρ
      rw [e]
      simp [rowPermL, portPermL, portAt, permLift, mul_inv_rev, mul_assoc]
    · simp [portSegsAt]
  have hlet : SelWord.letters (O offW) =
      T.word ((portWordAt ws (ra w, false) ++ WordNode.dualWord (portWordAt ws (ra w, false))).map X.letterOf)
        (permLift (outP (.cup (ra w, false))) ρ) := by
    rw [hval]
    exact turnLettersL_cup_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ hlt inProgram outP X ws letterCup hX hws (ra w)
      (segs (ra w)) hW (cw offW) hA.symm ev ρ _ rfl
  have hlen : (O offW).length =
      (portWordAt ws (ra w, false) ++ WordNode.dualWord (portWordAt ws (ra w, false))).length := by
    have := congrArg List.length hlet
    simpa [SelWord.letters, LiftedLetters.length_word] using this
  refine recipeFlowsFL_of_recipeFlowsL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm
    free NT ra cutsAt segs cw cv 𝓡 P 𝓅𝓁 ev y O ρ (.cup w) (fun _ _ h => by cases h) (fun _ _ h => by cases h) offW offV
    offT ms ?_
  refine recipeFlowsL_cup T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm NT ra cutsAt
    segs cw cv 𝓡 P 𝓅𝓁 ev y O w offW offV ms _ hlet (by rw [← hO']; exact hlen) (fun i _ => by rw [hO']) ?_
  rw [hval]
  refine (𝓡).turnDiag_cup_segs_reading P hD hS (segs (ra w)) (cw offW) ev hA.symm _ _ ?_
  erw [(𝓡).length_den_segSel_reading P _ _ _ _ hA.symm, hW, ← List.length_map Prod.fst, hws]
  simp [portWordAt]

/-- **An identity of a recipe carries its source.** -/
theorem recipeFlowsFL_identity_td {ρ : H} {w offW offV offT : ℕ} {ms : List AccTerm} :
    RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt segs
      cw cv 𝓡 P 𝓅𝓁 ev y O ρ (.identity w) offW offV offT ms :=
  flowAtFL_of_flowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free offT
    (flowAtL_identity _ _ _)

/-- **A cap of rail letters without cuts reads nothing and carries its source to the empty word** (Lemma 14.37):
its cap reads no slot. -/
theorem recipeFlowsFL_railCap_td {ρ : H} {w offW offV offT : ℕ} {ms : List AccTerm} (hcuts : cutsAt w = [])
    (hcr : RecipeCapsRead ws ra rail X letterCup (.cap w)) (hrw : railWord rail (portWordAt ws (ra w, false)) = true) :
    RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt segs
      cw cv 𝓡 P 𝓅𝓁 ev y O ρ (.cap w) offW offV offT ms := by
  have hn : (turnCoords X letterCup ws (.cap (ra w, false))).length = 0 := by
    have h : (turnCoords X letterCup ws (.cap (ra w, false))).length =
        if railWord rail (portWordAt ws (ra w, false)) then 0
        else (portWordAt ws (ra w, false)).length + (portWordAt ws (ra w, false)).length := hcr
    simpa [hrw] using h
  exact recipeFlowsFL_of_recipeFlowsL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm
    free NT ra cutsAt segs cw cv 𝓡 P 𝓅𝓁 ev y O ρ (.cap w) (fun _ _ h => by cases h) (fun _ _ h => by cases h) offW offV
    offT ms (recipeFlowsL_cap_noSlots T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm NT
      ra cutsAt segs cw cv 𝓡 P 𝓅𝓁 ev y O w offW offV ms hcuts (List.eq_nil_of_length_eq_zero hn))

/-- **An occurrence or a decoder of a recipe carries its sides at the typed datum** (Lemmas 14.34 and 14.37): its
readers hold the slots of their letters at the lifts of their words, its input is off the summed letters, the leg of a
decoder is summed, and the coupon outputs of the lifted letters have the letters of the outputs. -/
theorem recipeFlowsFL_occ_td (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hX : X.letterOf = lo)
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    {ρ : H} {l s t offW offV offT : ℕ} {ms : List AccTerm} (hL : NT.listOne l = false)
    (hW : WordsOK NT ws ra cutsAt segs P X carries (.coupon l s t))
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK (.coupon l s t) offW offV ms)
    (hl : ms.length = (segs (ra s)).length)
    (hun : ∀ k, NT.occOf l (ws.word (ra s)) (ws.word (ra t)) = some k → ∀ a ∈ R₀.signature.input k, sm a = false)
    (hsum : ∀ k r, NT.occOf l (ws.word (ra s)) (ws.word (ra t)) = some k → decoderLeg NT ws l (ra t) k = some r →
      ∀ a ∈ (R₀.signature.output k).drop (R₀.signature.output k).dropLast.length, sm a = true)
    (hy : CarriedSlotsYL NT ws ra cutsAt segs cw cv 𝓡 P outP 𝓅𝓁 ev y ρ (.coupon l s t) offW offV ms)
    (hylen : offV + nVars (recipeC NT ws ra cutsAt (.coupon l s t)) ≤ y.length) :
    RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt segs
      cw cv 𝓡 P 𝓅𝓁 ev y O ρ (.coupon l s t) offW offV offT ms := by
  obtain ⟨hs, ht, hocc, -⟩ := hW
  obtain ⟨k, hk, hin, hout, hnc, hdec⟩ := hocc hL
  have hcv : (cv offV).length = (segs (ra t)).length := by
    simpa [AtomsOK, hL] using hA
  have hWL := segLettersL_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ hlt outP X ws hX segs P.word hws
  have hcl : ∀ g (τ : TSel R₀.readerCount), TSel.letters τ = R₀.signature.input k →
      TSel.letters (couponOutL ρ k g τ) = R₀.signature.output k := fun g τ h => couponLettersL ρ k g τ h
  refine recipeFlowsFL_of_recipeFlowsL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm
    free NT ra cutsAt segs cw cv 𝓡 P 𝓅𝓁 ev y O ρ (.coupon l s t) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    offW offV offT ms ?_
  cases hd : decoderLeg NT ws l (ra t) k with
  | none =>
      exact recipeFlowsL_occ T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm NT ra cutsAt
        segs cw cv 𝓡 P 𝓅𝓁 ev y O P.word l s t offW offV ms k hL hk hd hin hout hnc hs ht hl hcv hWL
        (fun g τ h => by
          have := congrArg List.length (hcl g τ h)
          simpa [TSel.letters] using this)
        (hun k hk) hy hylen
  | some r =>
      obtain ⟨sz, sl, hsegs, hsl⟩ := hdec r hd
      have hne : R₀.signature.output k ≠ [] := by
        intro h0
        have := decoderLeg_spec hd
        simp_all [decoderLeg]
      exact recipeFlowsL_dec T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm NT ra cutsAt
        segs cw cv 𝓡 P 𝓅𝓁 ev y O P.word l s t offW offV ms k r hL hk hd hin hout hnc hne hs ht sz sl hsegs hsl hl hcv
        hWL hcl (hun k hk) (hsum k r hk hd) hy hylen

/-- **The atoms of an owner recipe flow at the typed datum** (Lemmas 14.34 and 14.37): an
identity, a read cup, an occurrence, a decoder and a cap of rail letters without cuts flow at an atom in order read by
the oracle, at the slots of its carried positions, its tuple long enough; a table of list `1` and every other cap flow
by `hrest`. -/
theorem recipeFlowsFL_atom_td (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (hX : X.letterOf = lo)
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a)
    (hD : (𝓡).DualLaw) (hS : (𝓡).StepDual)
    (hwcup : ∀ lam q σ, wv lam (.cup q) σ = (𝓡).den P (cupCapLift outP lam (.cup q) : H) σ)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    {ρ : H} {r : Recipe} {offW offV offT : ℕ} {ms : List AccTerm} (hr0 : ∀ f g, r ≠ .comp f g)
    (hr1 : ∀ f g, r ≠ .tensor f g)
    (hN : RecipeNodeOKL outP X ws letterCup carries NT ra cutsAt segs cw cv P O (TurnLettersL T inProgram outP X ws letterCup)
      tabV rail TableOK ρ r offW offV ms)
    (hO : RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O ρ r offW offV ms)
    (hy : CarriedSlotsYL NT ws ra cutsAt segs cw cv 𝓡 P outP 𝓅𝓁 ev y ρ r offW offV ms)
    (hylen : offV + nVars (recipeC NT ws ra cutsAt r) ≤ y.length)
    (hun : ∀ l s t k, r = .coupon l s t → NT.listOne l = false → NT.occOf l (ws.word (ra s)) (ws.word (ra t)) = some k →
      ∀ a ∈ R₀.signature.input k, sm a = false)
    (hsum : ∀ l s t k r', r = .coupon l s t → NT.occOf l (ws.word (ra s)) (ws.word (ra t)) = some k →
      decoderLeg NT ws l (ra t) k = some r' →
      ∀ a ∈ (R₀.signature.output k).drop (R₀.signature.output k).dropLast.length, sm a = true)
    (hcr : RecipeCapsRead ws ra rail X letterCup r)
    (hrest : (∃ l s t, r = .coupon l s t ∧ NT.listOne l = true) ∨
        (∃ w, r = .cap w ∧ (cutsAt w ≠ [] ∨ railWord rail (portWordAt ws (ra w, false)) = false)) →
      RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt
        segs cw cv 𝓡 P 𝓅𝓁 ev y O ρ r offW offV offT ms) :
    RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt segs
      cw cv 𝓡 P 𝓅𝓁 ev y O ρ r offW offV offT ms := by
  obtain ⟨-, hW, hA, hl⟩ := hN
  cases r with
  | comp f g => exact absurd rfl (hr0 f g)
  | tensor f g => exact absurd rfl (hr1 f g)
  | identity w =>
      exact recipeFlowsFL_identity_td T lo tl loT hτ pv D₀ untyped hcount P κ code hr inProgram outP X ws
        letterCup couponOutL carries tabC tabF sm free NT ra cutsAt segs cw cv ev y O
  | cup w =>
      exact recipeFlowsFL_cup_td T lo tl loT hτ pv D₀ untyped hcount P κ code hr inProgram outP X ws letterCup
        couponOutL carries tabC tabF sm free NT ra cutsAt segs cw cv tabV rail wv ev y O hlt hout hX hws hPW hD hS
        hwcup hO hW hA
  | cap w =>
      by_cases hc : cutsAt w = [] ∧ railWord rail (portWordAt ws (ra w, false)) = true
      · exact recipeFlowsFL_railCap_td T lo tl loT hτ pv D₀ untyped hcount P κ code hr inProgram outP X ws letterCup
          couponOutL carries tabC tabF sm free NT ra cutsAt segs cw cv rail ev y O hc.1 hcr hc.2
      · refine hrest (Or.inr ⟨w, rfl, ?_⟩)
        by_cases h0 : cutsAt w = []
        · exact Or.inr (by simpa [h0] using hc)
        · exact Or.inl h0
  | coupon l s t =>
      cases hL : NT.listOne l
      · exact recipeFlowsFL_occ_td T lo tl loT hτ pv D₀ untyped hcount P κ code hr inProgram outP X ws letterCup couponOutL
          carries tabC tabF sm free NT ra cutsAt segs cw cv tabV rail TableOK ev y O hlt hX hws couponLettersL hL hW hA
          hl (fun k hk => hun l s t k rfl hL hk) (fun k r' hk hd => hsum l s t k r' rfl hk hd) hy hylen
      · exact hrest (Or.inl ⟨l, s, t, rfl, hL⟩)

end TD

end SymPlGH.Record.Direct
