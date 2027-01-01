module

public import SymPlGH.Even.Direct.Lifted.LiftedTDLetters
public import SymPlGH.Even.Direct.Lifted.LiftedCupCapRoute
public import SymPlGH.Even.Direct.Lifted.LiftedTableCoupon
public import SymPlGH.Even.Direct.Lifted.LiftedRetOracle

/-!
# The oracle of an owner fits its node at every lift, at the typed datum

Lemmas 14.34 and 14.37, read at the lifts.

A property holds at the atoms of a recipe (`AtAtomsL`) when it holds at every atom at its lift, offsets and members,
passed to the arms as `memOut` passes the members. A table of list `1` of a recipe fits (`TableFitL`) when its value
has as many letters as its turn slots, and flows (`TableFlowAtL`) when the table carries the source of the coupon to its
target at its lift.

The oracle of an owner reads at every word node of its recipe the value of the turns of the recipe at that node by the
reader of the lift of the node (`RecipeOracleL`); the arms of a composite and of a tensor product read their word nodes
so, the first arm of a tensor product at the left lift of the output of the second (`recipeOracleL_comp`,
`recipeOracleL_tensor`). So the oracle fits the recipe when it fits every atom (`oracleFitsL_recipe_atoms`). At the
typed datum, a read cup and a read cap read by the members from the left lifts of their words have the typed letters of
their words (`turnLettersL_cup_rdTD`), a cap of rail letters reads no slot and has no value, the occurrences, decoders
and identities have no value, and a table of list `1` fits by `TableFitL` (`oracleFitsL_atom_td`). With the reads of
the node, which have no values, the oracle fits the node (`oracleFitsL_ownerTD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The atoms of a recipe -/

section Atoms

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]
  (outP : CExpr R₀.signature → H) (NT : NodeTables R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (F : H → Recipe → ℕ → ℕ → List AccTerm → Prop)

/-- **A property at the atoms of a recipe**: `F` at every atom, at its right lift, its word-node and variable offsets
and its source members; a composite passes the members of the target of its first arm to the second, a tensor product
reads its first arm at the left lift of the output of the second under `armIn`. -/
def AtAtomsL : H → Recipe → ℕ → ℕ → List AccTerm → Prop
  | ρ, .comp f g, offW, offV, ms =>
      AtAtomsL ρ f offW offV ms ∧
        AtAtomsL ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
  | ρ, .tensor f g, offW, offV, ms =>
      AtAtomsL (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) f offW offV (armIn NT ws ra cutsAt segs f g offV ms) ∧
        AtAtomsL ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length)
  | ρ, r, offW, offV, ms => F ρ r offW offV ms

end Atoms

/-! ## The tables of list `1` -/

section Tables

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm))
  (mr : MemberReading R₀ RT) (P : DecoProgram) (pl : H → ℕ × Bool → mr.Lift)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT) (ev : AccTerm → mr.M)

/-- **The value of a table of list `1` of a recipe at its lift**: its entry under the source members and the members
of its creator, read by the reader of the lift of the table. -/
def tableValL (ρ : H) (l s t offW : ℕ) (ms : List AccTerm) : SelWord RT :=
  wv ρ (.table l (ra s, false) (ra t, false))
    (((tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t)))).getD (.lit [])).map ev)

/-- **A table of list `1` of a recipe fits** at its lift: its value has as many letters as the table has turn slots. -/
def TableFitL (ρ : H) (r : Recipe) (offW _offV : ℕ) (ms : List AccTerm) : Prop :=
  ∀ l s t, r = .coupon l s t → NT.listOne l = true →
    (tableValL (mr := mr) (ws := ws) (NT := NT) (ra := ra) (cw := cw) (tabV := tabV) (wv := wv) (ev := ev) ρ l s t
      offW ms).length =
      (turnCoords X letterCup ws (.table l (ra s, false) (ra t, false))).length

/-- **A table of list `1` of a recipe flows** at its lift (Lemma 14.34 at the lifts): at the turns of its
value, the table carries the source of the coupon read at the lift to its target under the members of the creator. -/
def TableFlowAtL (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm) : Prop :=
  ∀ l s t, r = .coupon l s t → NT.listOne l = true →
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ
      (.table l (ra s, false) (ra t, false)) []
      (selTurns hr (tableValL (mr := mr) (ws := ws) (NT := NT) (ra := ra) (cw := cw) (tabV := tabV) (wv := wv)
        (ev := ev) ρ l s t offW ms))
      (sideLetters X ws (srcPorts ra r)) (sideLetters X ws (tgtPorts ra r))
      (sideDenL mr P outP pl segs ρ (srcPorts ra r) ms ev)
      (sideDenL mr P outP pl segs ρ (tgtPorts ra r) (memOut NT ws ra cutsAt segs cw cv r offW offV ms) ev)

end Tables

/-! ## The oracle of a recipe at its word nodes -/

section Recursion

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram) (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (P : DecoProgram) (carries : Fin R₀.signature.coupons → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)
  {M : Type} (wv : H → CExpr R₀.signature → DecoSel R₀ M → SelWord RT) (ev : AccTerm → M) (O : ℕ → SelWord RT)

/-- **The oracle reads a recipe at a right lift**: at every word node of the recipe, its value is the value of the turns
of the recipe at the node, read by the reader of the lift of the node. -/
def RecipeOracleL (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm) : Prop :=
  ∀ k, offW ≤ k → k < offW + wordCount (recipeC NT ws ra cutsAt r) →
    O k = wordLiftAtL outP wv ρ (recipeC NT ws ra cutsAt r) (k - offW)
      ((((passTurns NT ws ra cutsAt segs cw cv tabV rail r offW offV ms).lookup k).getD (.lit [])).map ev)

/-- The arms of a composite read by the oracle are read by it. -/
theorem recipeOracleL_comp {ρ : H} {f g : Recipe} {offW offV : ℕ} {ms : List AccTerm}
    (h : RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O ρ (.comp f g) offW offV ms) :
    RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O ρ f offW offV ms ∧
      RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O ρ g
        (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
        (memOut NT ws ra cutsAt segs cw cv f offW offV ms) := by
  have wc : wordCount (recipeC NT ws ra cutsAt (.comp f g)) =
      wordCount (recipeC NT ws ra cutsAt f) + wordCount (recipeC NT ws ra cutsAt g) := rfl
  have hc : recipeC NT ws ra cutsAt (.comp f g) =
      .comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
  refine ⟨fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
  · rw [h k h1 (by omega), hc, wordLiftAtL_comp_lt outP wv ρ _ _ (by omega)]
    simp only [passTurns]
    rw [lookup_append_left_of _ _ k fun e he => by
      have := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail g _ _ _ e he; omega]
  · rw [h k (by omega) (by omega), hc, wordLiftAtL_comp_ge outP wv ρ _ _ (by omega),
      show k - offW - wordCount (recipeC NT ws ra cutsAt f) = k - (offW + wordCount (recipeC NT ws ra cutsAt f)) by
        omega]
    simp only [passTurns]
    rw [lookup_append_right_of _ _ k fun e he => by
      have := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail f _ _ _ e he; omega]

/-- The arms of a tensor product read by the oracle are read by it, the first at the left lift of the output of the
second. -/
theorem recipeOracleL_tensor {ρ : H} {f g : Recipe} {offW offV : ℕ} {ms : List AccTerm}
    (h : RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O ρ (.tensor f g) offW offV ms) :
    RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) f
        offW offV (armIn NT ws ra cutsAt segs f g offV ms) ∧
      RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O ρ g
        (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
        (ms.drop (f.segSrc segs ra).length) := by
  have wc : wordCount (recipeC NT ws ra cutsAt (.tensor f g)) =
      wordCount (recipeC NT ws ra cutsAt f) + wordCount (recipeC NT ws ra cutsAt g) := rfl
  have hc : recipeC NT ws ra cutsAt (.tensor f g) =
      .tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
  refine ⟨fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
  · rw [h k h1 (by omega), hc, wordLiftAtL_tensor_lt outP wv ρ _ _ (by omega)]
    simp only [passTurns]
    rw [lookup_append_left_of _ _ k fun e he => by
      have := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail g _ _ _ e he; omega]
  · rw [h k (by omega) (by omega), hc, wordLiftAtL_tensor_ge outP wv ρ _ _ (by omega),
      show k - offW - wordCount (recipeC NT ws ra cutsAt f) = k - (offW + wordCount (recipeC NT ws ra cutsAt f)) by
        omega]
    simp only [passTurns]
    rw [lookup_append_right_of _ _ k fun e he => by
      have := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail f _ _ _ e he; omega]

/-- **The oracle fits a recipe read by it when it fits every atom read by it** (Lemma 14.37), the members threaded as
`memOut` threads them, under a property `F` at the atoms. -/
theorem oracleFitsL_recipe_atoms (F : H → Recipe → ℕ → ℕ → List AccTerm → Prop)
    (hatom : ∀ (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), (∀ f g, r ≠ .comp f g) →
      (∀ f g, r ≠ .tensor f g) → RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O ρ r offW offV ms →
      ms.length = (r.segSrc segs ra).length → WordsOK NT ws ra cutsAt segs P X carries r →
      AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW offV ms → RecipeCapsRead ws ra rail X letterCup r →
      F ρ r offW offV ms →
      OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) O (TurnLettersL T inProgram outP X ws letterCup) ρ
        (recipeC NT ws ra cutsAt r) offW) :
    ∀ (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
      RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O ρ r offW offV ms →
      ms.length = (r.segSrc segs ra).length → WordsOK NT ws ra cutsAt segs P X carries r →
      AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW offV ms → RecipeCapsRead ws ra rail X letterCup r →
      AtAtomsL outP NT ws ra cutsAt segs cw cv F ρ r offW offV ms →
      OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) O (TurnLettersL T inProgram outP X ws letterCup) ρ
        (recipeC NT ws ra cutsAt r) offW
  | ρ, .comp f g, offW, offV, ms, hO, hl, hW, hA, hcr, hF => by
      obtain ⟨hOf, hOg⟩ := recipeOracleL_comp outP ws NT ra cutsAt segs cw cv tabV rail wv ev O hO
      obtain ⟨hWf, hWg, hkey⟩ := hW
      refine ⟨oracleFitsL_recipe_atoms F hatom ρ f offW offV ms hOf hl hWf hA.1 hcr.1 hF.1, ?_⟩
      rw [nWord_eq_wordCount]
      exact oracleFitsL_recipe_atoms F hatom ρ g _ _ _ hOg
        (by rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK f offW offV ms hWf hA.1 hl,
          length_eq_of_key hkey]) hWg hA.2 hcr.2 hF.2
  | ρ, .tensor f g, offW, offV, ms, hO, hl, hW, hA, hcr, hF => by
      obtain ⟨hOf, hOg⟩ := recipeOracleL_tensor outP ws NT ra cutsAt segs cw cv tabV rail wv ev O hO
      have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        rw [hl]; exact List.length_append
      have hla : (armIn NT ws ra cutsAt segs f g offV ms).length = (f.segSrc segs ra).length := by
        simp only [armIn, List.length_map, List.length_take]; omega
      refine ⟨oracleFitsL_recipe_atoms F hatom _ f offW offV _ hOf hla hW.1 hA.1 hcr.1 hF.1, ?_⟩
      rw [nWord_eq_wordCount]
      exact oracleFitsL_recipe_atoms F hatom ρ g _ _ _ hOg (by rw [List.length_drop]; omega) hW.2 hA.2 hcr.2 hF.2
  | ρ, .coupon l s t, offW, offV, ms, hO, hl, hW, hA, hcr, hF =>
      hatom ρ _ offW offV ms (fun _ _ h => by cases h) (fun _ _ h => by cases h) hO hl hW hA hcr hF
  | ρ, .identity w, offW, offV, ms, hO, hl, hW, hA, hcr, hF =>
      hatom ρ _ offW offV ms (fun _ _ h => by cases h) (fun _ _ h => by cases h) hO hl hW hA hcr hF
  | ρ, .cup w, offW, offV, ms, hO, hl, hW, hA, hcr, hF =>
      hatom ρ _ offW offV ms (fun _ _ h => by cases h) (fun _ _ h => by cases h) hO hl hW hA hcr hF
  | ρ, .cap w, offW, offV, ms, hO, hl, hW, hA, hcr, hF =>
      hatom ρ _ offW offV ms (fun _ _ h => by cases h) (fun _ _ h => by cases h) hO hl hW hA hcr hF

/-- A word node read at an empty value has no value. -/
theorem wordLiftAtL_lit_nil (hw0 : ∀ lam J, wv lam J (.lit []) = []) (ρ : H) (c : CExpr R₀.signature) (k : ℕ) :
    wordLiftAtL outP wv ρ c k ((DecoSel.lit [] : DecoSel R₀ AccTerm).map ev) = [] :=
  wordLiftAtL_forall outP wv (Q := fun f => f (.lit []) = []) hw0 ρ c k

/-- The key of the table of a coupon of list `1` is read at the lift of the coupon. -/
theorem wordLiftAtL_couponExpr_table {Λ : Type} (wl : H → CExpr R₀.signature → Λ) (ρ : H) (l a b : ℕ)
    (hL : NT.listOne l = true) :
    wordLiftAtL outP wl ρ (couponExpr NT ws l a b) (inWords NT ws l a b) = wl ρ (.table l (a, false) (b, false)) := by
  have hT : wordLiftAtL outP wl ρ (tableExpr NT ws l a b) 0 = wl ρ (.table l (a, false) (b, false)) := by
    cases hrd : freshReadOf NT ws l a b with
    | none => rw [tableExpr_of_none hrd]; rfl
    | some r =>
        rw [tableExpr_of_some hrd, wordLiftAtL_comp_lt outP wl ρ _ _ (by simp [wordCount])]
        rfl
  cases hi : inReadOf NT ws l a b with
  | none => rw [couponExpr_of_noIn hL hi, inWords_of_none hi]; exact hT
  | some ri =>
      have hiw : inWords NT ws l a b = wordCount ri := by simp [inWords, hi]
      rw [couponExpr_of_in hL hi, hiw, wordLiftAtL_comp_ge outP wl ρ _ _ le_rfl, Nat.sub_self]
      exact hT

end Recursion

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
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram) (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (carries : Fin R₀.signature.coupons → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H) → SelWord RT)
  (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (O : ℕ → SelWord RT)

local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

/-- **The oracle fits every atom of a recipe read by it at the typed datum** (Lemmas 14.34 and 14.37): the read
cups and read caps are read by the members from the left lifts of their words, the caps read their slots off the rail
words, and the tables of list `1` fit. -/
theorem oracleFitsL_atom_td (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hX : X.letterOf = lo)
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c)) (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hw0 : ∀ lam J, wv lam J (.lit []) = [])
    (hwcup : ∀ lam q σ, wv lam (.cup q) σ = (𝓡).den P (cupCapLift outP lam (.cup q) : H) σ)
    (hwcap : ∀ lam q σ, wv lam (.cap q) σ = (𝓡).den P (cupCapLift outP lam (.cap q) : H) σ) :
    ∀ (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), (∀ f g, r ≠ .comp f g) →
      (∀ f g, r ≠ .tensor f g) → RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O ρ r offW offV ms →
      ms.length = (r.segSrc segs ra).length → WordsOK NT ws ra cutsAt segs P X carries r →
      AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW offV ms → RecipeCapsRead ws ra rail X letterCup r →
      TableFitL (mr := 𝓡) (X := X) (ws := ws) (letterCup := letterCup) (NT := NT) (ra := ra) (cw := cw) (tabV := tabV)
        (wv := wv) (ev := ev) ρ r offW offV ms →
      OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) O (TurnLettersL T inProgram outP X ws letterCup) ρ
        (recipeC NT ws ra cutsAt r) offW
  | _, .comp f g, _, _, _, h, _, _, _, _, _, _, _ => absurd rfl (h f g)
  | _, .tensor f g, _, _, _, _, h, _, _, _, _, _, _ => absurd rfl (h f g)
  | ρ, .identity w, offW, offV, ms, _, _, hO, _, _, _, _, _ => by
      refine oracleFitsL_identity T inProgram outP X ws letterCup O ρ _ offW ?_
      rw [hO offW le_rfl (by simp [recipeC, translateRecipeCut, wordCount])]
      exact wordLiftAtL_lit_nil outP wv ev hw0 ρ _ _
  | ρ, .cup w, offW, offV, ms, _, _, hO, _, hW, hA, _, _ => by
      have hc : recipeC NT ws ra cutsAt (.cup w) = .cup (ra w, false) := rfl
      have hk : O offW = wv ρ (.cup (ra w, false))
          ((segSel (R := R₀) (segs (ra w) ++ dualSegs (segs (ra w))) (cw offW ++ (cw offW).reverse)).map ev) := by
        rw [hO offW le_rfl (by simp [recipeC, translateRecipeCut, wordCount])]
        simp [passTurns, hc, wordLiftAtL]
      rw [hc]
      refine oracleFitsL_cup T inProgram outP X ws letterCup O ρ _ offW ?_
      rw [hk, hwcup]
      exact turnLettersL_cup_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ hlt inProgram outP X ws letterCup hX hws (ra w)
        (segs (ra w)) hW (cw offW) hA.symm ev ρ _ (by rw [cupCapLift_cup_eq T hout, hout]; rfl)
  | ρ, .cap w, offW, offV, ms, _, _, hO, hl, hW, _, hcr, _ => by
      have hc : recipeC NT ws ra cutsAt (.cap w) =
          cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd) := rfl
      have hwc : wordCount (recipeC NT ws ra cutsAt (.cap w)) = 4 * (cutsAt w).length + 1 := by
        simp only [recipeC, translateRecipeCut, wordCount_cutCap, List.length_map]
      rw [hc]
      refine oracleFitsL_cutCap outP (SelAlg.explicit RT) O (fun _ => rfl) (fun _ _ _ => trivial)
        (readLetterAt NT ws) (ra w) ρ _ offW (fun k h1 h2 => ?_) ?_
      · rw [List.length_map] at h2
        show O k = []
        rw [hO k h1 (by omega), lookup_passTurns_cap_lt NT ws ra cutsAt segs cw cv tabV rail w offW offV ms h2]
        exact wordLiftAtL_lit_nil outP wv ev hw0 ρ _ _
      · rw [List.length_map]
        have hk : O (offW + 4 * (cutsAt w).length) = wv ρ (.cap (ra w, false))
            (((if railWord rail (portWordAt ws (ra w, false)) then none
              else some (segSel (R := R₀) (dualSegs (segs (ra w)) ++ segs (ra w)) ms)).getD (.lit [])).map ev) := by
          rw [hO _ (by omega) (by omega), lookup_passTurns_cap NT ws ra cutsAt segs cw cv tabV rail w offW offV ms, hc,
            Nat.add_sub_cancel_left]
          have := wordLiftAtL_cutCap outP wv (readLetterAt NT ws) (ra w) ρ ((cutsAt w).map Prod.snd)
          rw [List.length_map] at this
          rw [this]
        have hn : (turnCoords X letterCup ws (.cap (ra w, false))).length =
            if railWord rail (portWordAt ws (ra w, false)) then 0
            else (portWordAt ws (ra w, false)).length + (portWordAt ws (ra w, false)).length := hcr
        refine oracleFitsL_cap T inProgram outP X ws letterCup O ρ _ _ ?_
        by_cases hrw : railWord rail (portWordAt ws (ra w, false)) = true
        · simp only [hrw, ↓reduceIte] at hn
          refine Or.inl ⟨List.eq_nil_of_length_eq_zero hn, ?_⟩
          rw [hk]
          simp only [hrw, ↓reduceIte]
          exact hw0 _ _
        · have hrf : railWord rail (portWordAt ws (ra w, false)) = false := by simpa using hrw
          simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hn
          refine Or.inr ⟨hn, ?_⟩
          rw [hk]
          simp only [hrf, Bool.false_eq_true, ↓reduceIte]
          rw [hwcap, show cupCapLift outP ρ (.cap (ra w, false)) =
            permLift (inProgram (.cap (ra w, false))) ρ by rw [cupCapLift_cap_eq T hout, hin]; rfl]
          show SelWord.letters ((𝓡).den P _ ((segSel (R := R₀) (dualSegs (segs (ra w)) ++ segs (ra w)) ms).map ev)) = _
          rw [letters_den_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ hlt _ _ _ ev (by rw [hl]; rfl),
            segDecoWord_append, segDecoWord_dualSegs, hW.1, hX]
          congr 1
          simp [portWordAt, WordNode.dualWord, DecoLetter.dual, List.map_reverse, ← hws, Function.comp_def]
  | ρ, .coupon l s t, offW, offV, ms, _, _, hO, _, hW, _, _, htab => by
      have hc : recipeC NT ws ra cutsAt (.coupon l s t) = couponExpr NT ws l (ra s) (ra t) := rfl
      cases hL : NT.listOne l
      · obtain ⟨-, -, hocc, -⟩ := hW
        obtain ⟨k, hk, -⟩ := hocc hL
        cases hd : decoderLeg NT ws l (ra t) k with
        | none =>
            have hc' : recipeC NT ws ra cutsAt (.coupon l s t) = occExpr k := by
              simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
            rw [hc']
            exact oracleFitsL_occExpr T inProgram outP X ws letterCup O ρ k offW
        | some r =>
            have hc' : recipeC NT ws ra cutsAt (.coupon l s t) = decoderExpr k r := by
              simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
            rw [hc']
            refine oracleFitsL_decoderExpr T inProgram outP X ws letterCup O ρ k r offW ?_
            rw [hO offW le_rfl (by rw [hc']; simp [decoderExpr, wordCount])]
            simp only [passTurns, hL, Bool.false_eq_true, ite_false]
            exact wordLiftAtL_lit_nil outP wv ev hw0 ρ _ _
      · rw [hc]
        have hwc := wordCount_couponExpr_listOne (NT := NT) (ws := ws) (l := l) (s := ra s) (t := ra t) hL
        have hwT := one_le_wordCount_tableExpr (NT := NT) (ws := ws) (l := l) (s := ra s) (t := ra t)
        refine oracleFitsL_tableCoupon T inProgram outP X ws letterCup O ρ NT l (ra s) (ra t) hL offW
          (fun k h1 h2 h3 => ?_) ?_
        · rw [hO k h1 (by rw [hc]; exact h2)]
          have hk : (k == offW + inWords NT ws l (ra s) (ra t)) = false := by simpa using h3
          simp only [passTurns, hL, ite_true]
          cases tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t))) <;>
            simp only [Option.map_none, Option.map_some, Option.toList_none, Option.toList_some, List.lookup, hk] <;>
            exact wordLiftAtL_lit_nil outP wv ev hw0 ρ _ _
        · rw [hO _ (by omega) (by rw [hc]; omega), hc, Nat.add_sub_cancel_left,
            wordLiftAtL_couponExpr_table outP ws NT wv ρ l (ra s) (ra t) hL]
          have hv : ((passTurns NT ws ra cutsAt segs cw cv tabV rail (.coupon l s t) offW offV ms).lookup
              (offW + inWords NT ws l (ra s) (ra t))).getD (.lit []) =
              (tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t)))).getD (.lit []) := by
            simp only [passTurns, hL, ite_true]
            cases tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t))) <;> simp
          rw [hv]
          exact htab l s t rfl hL

/-- **The oracle of an owner fits its node at every lift at the typed datum** (Lemmas 14.34 and 14.37): its
expression is its recipe typed by segments from the empty word with the reads of the node, its oracle values are the
turns of the recipe (`passTurns`), read by the reader of the lift of every word node; the atoms fit
(`oracleFitsL_atom_td`) and the reads have no values. -/
theorem oracleFitsL_ownerTD (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hX : X.letterOf = lo)
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c)) (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hw0 : ∀ lam J, wv lam J (.lit []) = [])
    (hwcup : ∀ lam q σ, wv lam (.cup q) σ = (𝓡).den P (cupCapLift outP lam (.cup q) : H) σ)
    (hwcap : ∀ lam q σ, wv lam (.cap q) σ = (𝓡).den P (cupCapLift outP lam (.cap q) : H) σ)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool))
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (recipe : Recipe) (x : NodeWG R₀.signature R₀)
    (hx1 : x.1 = withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe))
    (hx2 : x.2.2.1 = passTurns NT ws ra cutsAt segs cw cv tabV rail recipe 0 0 [])
    (hsrc : recipe.segSrc segs ra = []) (hW : WordsOK NT ws ra cutsAt segs P X carries recipe)
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK recipe 0 0 [])
    (hcr : RecipeCapsRead ws ra rail X letterCup recipe) (ρ : H)
    (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (htab : AtAtomsL outP NT ws ra cutsAt segs cw cv
      (TableFitL (mr := 𝓡) (X := X) (ws := ws) (letterCup := letterCup) (NT := NT) (ra := ra) (cw := cw) (tabV := tabV)
        (wv := wv) (ev := AccTerm.eval leaf fr)) ρ recipe 0 0 []) :
    OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) (nodeOL 𝓡 outP wv ρ leaf fr x)
      (TurnLettersL T inProgram outP X ws letterCup) ρ x.1 0 := by
  obtain ⟨c, mss, tu, car⟩ := x
  simp only at hx1 hx2
  subst hx1 hx2
  have hval : ∀ k, nodeOL 𝓡 outP wv ρ leaf fr (withReads letter endOf e0 addr row pieces
      (recipeC NT ws ra cutsAt recipe), mss, passTurns NT ws ra cutsAt segs cw cv tabV rail recipe 0 0 [], car) k =
      wordLiftAtL outP wv ρ (withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe)) k
        ((((passTurns NT ws ra cutsAt segs cw cv tabV rail recipe 0 0 []).lookup k).getD (.lit [])).map
          (AccTerm.eval leaf fr)) := fun _ => rfl
  refine oracleFitsL_withReads outP (SelAlg.explicit RT) _ (fun _ => rfl) (fun _ _ _ => trivial) letter endOf e0
    addr row ρ pieces _ ?_ fun k hk => ?_
  · refine oracleFitsL_recipe_atoms T inProgram outP X ws letterCup NT ra cutsAt segs cw cv tabV rail P carries TableOK wv
      (AccTerm.eval leaf fr) _ _
      (oracleFitsL_atom_td T lo tl loT hτ pv D₀ untyped hcount P κ inProgram outP X ws letterCup NT ra cutsAt segs cw cv
        tabV rail carries TableOK wv (AccTerm.eval leaf fr) _ hlt hX hws hin hout hw0 hwcup hwcap)
      ρ recipe 0 0 [] (fun k _ hk => ?_) (by rw [hsrc]; rfl) hW hA hcr htab
    rw [hval, Nat.sub_zero, wordLiftAtL_withReads outP wv letter endOf e0 addr row ρ pieces _ k (by omega)]
  · show (nodeOL 𝓡 outP wv ρ leaf fr _ k) = []
    rw [nWord_eq_wordCount] at hk
    rw [hval, lookup_eq_none_of_ne _ k fun e he => by
      have := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail recipe 0 0 [] e he; omega]
    exact wordLiftAtL_lit_nil outP wv _ hw0 ρ _ _

end TD

end SymPlGH.Record.Direct
