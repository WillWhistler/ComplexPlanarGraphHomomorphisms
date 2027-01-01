module

public import SymPlGH.Even.Direct.Lifted.LiftedOwnerTablesTD

/-!
# An owner recipe flows off its cut pairs at the typed datum

Lemmas 14.34 and 14.37, read at the lifts.

The facts of the atoms of an owner recipe at their lifts (`OwnerAtomFactsL`): its occurrences of list `0` read no
summed input and its decoders pass summed legs, its read caps off the rails read no summed letter and the members of
their two halves agree off their cuts, and its tables of list `1` fit, flow and have readers reading their letters.
With the oracle reading the recipe, the carried positions at the slots of the tuple, the tuple long enough and the cut
pairs among the pairs `free` (`OwnerJL`, passed to the arms as the recursion passes its arguments: `ownerJL_comp`,
`ownerJL_tensor`), every atom flows (`ownerAtom_flowsTD`), so the recipe flows off the pairs `free`
(`recipeFlowsFL_owner_td`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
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

/-- **The facts of an atom of an owner recipe at its lift** (Lemmas 14.34 and 14.37): an
occurrence of list `0` reads no summed input and a decoder passes a summed leg; a read cap off the rails reads no
summed letter and the members of its two halves agree off its cuts; a table of list `1` fits and flows, with its
readers reading their letters at the positions of the source and target. -/
def OwnerAtomFactsL (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm) : Prop :=
  (∀ l s t k, r = .coupon l s t → NT.listOne l = false → NT.occOf l (ws.word (ra s)) (ws.word (ra t)) = some k →
    ∀ a ∈ R₀.signature.input k, sm a = false) ∧
  (∀ l s t k r', r = .coupon l s t → NT.occOf l (ws.word (ra s)) (ws.word (ra t)) = some k →
    decoderLeg NT ws l (ra t) k = some r' →
      ∀ a ∈ (R₀.signature.output k).drop (R₀.signature.output k).dropLast.length, sm a = true) ∧
  (∀ w, r = .cap w → (cutsAt w ≠ [] ∨ railWord rail (portWordAt ws (ra w, false)) = false) →
    railWord rail (portWordAt ws (ra w, false)) = false ∧
      (∀ a ∈ (WordNode.dualWord (portWordAt ws (ra w, false)) ++ portWordAt ws (ra w, false)).map X.letterOf,
        sm a = false) ∧
      ∀ i < (segs (ra w)).length, i ∉ (cutsAt w).map Prod.fst →
        ev ((ms.take (segs (ra w)).length).getD ((segs (ra w)).length - 1 - i) .one) =
          ev ((ms.drop (segs (ra w)).length).getD i .one)) ∧
  (∀ l s t, r = .coupon l s t → NT.listOne l = true →
    TableFitL (mr := 𝓡) (X := X) (ws := ws) (letterCup := letterCup) (NT := NT) (ra := ra) (cw := cw)
      (tabV := tabV) (wv := wv) (ev := ev) ρ r offW offV ms ∧
    TableFlowAtL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm NT ra cutsAt
      segs cw cv tabV 𝓡 P 𝓅𝓁 wv ev ρ r offW offV ms ∧
    ∃ yi yf : List (Fin d), (y.drop offV).take (nVars (recipeC NT ws ra cutsAt r)) = yi ++ yf ∧
      (∀ ri, inReadOf NT ws l (ra s) (ra t) = some ri → yi.length = nVars ri ∧
        ReadsAtL ws sm ri yi (sideLetters X ws (srcPorts ra r)) (sideDenL 𝓡 P outP 𝓅𝓁 segs ρ (srcPorts ra r) ms ev)) ∧
      (inReadOf NT ws l (ra s) (ra t) = none → yi = []) ∧
      (∀ rf, freshReadOf NT ws l (ra s) (ra t) = some rf → yf.length = nVars rf ∧
        ReadsAtL ws sm rf yf (sideLetters X ws (tgtPorts ra r))
          (sideDenL 𝓡 P outP 𝓅𝓁 segs ρ (tgtPorts ra r) (memOut NT ws ra cutsAt segs cw cv r offW offV ms) ev)) ∧
      (freshReadOf NT ws l (ra s) (ra t) = none → yf = []))

/-- **The invariant of the flow of an owner recipe at a node**: the oracle reads the node, its carried positions hold
the slots of their letters, the tuple reaches past its variables, its cut pairs are among the pairs `free`, and its
atoms have their facts. -/
def OwnerJL (ρ : H) (r : Recipe) (offW offV offT : ℕ) (ms : List AccTerm) : Prop :=
  RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O ρ r offW offV ms ∧
  CarriedSlotsYL NT ws ra cutsAt segs cw cv 𝓡 P outP 𝓅𝓁 ev y ρ r offW offV ms ∧
  offV + nVars (recipeC NT ws ra cutsAt r) ≤ y.length ∧
  (∀ p ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup r offW offV offT ms, p.2 ∈ free) ∧
  AtAtomsL outP NT ws ra cutsAt segs cw cv
    (OwnerAtomFactsL T lo tl loT hτ pv D₀ untyped hcount P κ code hr inProgram outP X ws letterCup couponOutL carries tabC
      tabF sm NT ra cutsAt segs cw cv tabV rail wv ev y) ρ r offW offV ms

set_option hygiene false in
local notation "𝒥" => OwnerJL T lo tl loT hτ pv D₀ untyped hcount P κ code hr inProgram outP X ws letterCup couponOutL
  carries tabC tabF sm free NT ra cutsAt segs cw cv tabV rail wv

/-- The owner flow of a composite gives those of its two factors with shifted offsets. -/
theorem ownerJL_comp {ρ : H} {f g : Recipe} {offW offV offT : ℕ} {ms : List AccTerm}
    (h : 𝒥 ev y O ρ (.comp f g) offW offV offT ms) :
    𝒥 ev y O ρ f offW offV offT ms ∧
      𝒥 ev y O ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
        (offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
        (memOut NT ws ra cutsAt segs cw cv f offW offV ms) := by
  obtain ⟨hO, hy, hl, hf, hA⟩ := h
  obtain ⟨hOf, hOg⟩ := recipeOracleL_comp outP ws NT ra cutsAt segs cw cv tabV rail wv ev O hO
  obtain ⟨hyf, hyg⟩ := carriedSlotsYL_comp NT ws ra cutsAt segs cw cv 𝓡 P outP 𝓅𝓁 ev y hy
  have hn : nVars (recipeC NT ws ra cutsAt (.comp f g)) =
      nVars (recipeC NT ws ra cutsAt f) + nVars (recipeC NT ws ra cutsAt g) := nVars_comp_eq _ _
  exact ⟨⟨hOf, hyf, by omega, fun p hp => hf p (by simp only [passCuts]; exact List.mem_append_left _ hp), hA.1⟩,
    ⟨hOg, hyg, by omega, fun p hp => hf p (by simp only [passCuts]; exact List.mem_append_right _ hp), hA.2⟩⟩

/-- The owner flow of a tensor gives those of its two factors with the lift of the right factor. -/
theorem ownerJL_tensor {ρ : H} {f g : Recipe} {offW offV offT : ℕ} {ms : List AccTerm}
    (h : 𝒥 ev y O ρ (.tensor f g) offW offV offT ms) :
    𝒥 ev y O (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) f offW offV offT (armIn NT ws ra cutsAt segs f g offV ms) ∧
      𝒥 ev y O ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
        (offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) (ms.drop (f.segSrc segs ra).length) := by
  obtain ⟨hO, hy, hl, hf, hA⟩ := h
  obtain ⟨hOf, hOg⟩ := recipeOracleL_tensor outP ws NT ra cutsAt segs cw cv tabV rail wv ev O hO
  obtain ⟨hyf, hyg⟩ := carriedSlotsYL_tensor NT ws ra cutsAt segs cw cv 𝓡 P outP 𝓅𝓁 ev y hy
  have hn : nVars (recipeC NT ws ra cutsAt (.tensor f g)) =
      nVars (recipeC NT ws ra cutsAt f) + nVars (recipeC NT ws ra cutsAt g) := nVars_tensor_eq _ _
  exact ⟨⟨hOf, hyf, by omega, fun p hp => hf p (by simp only [passCuts]; exact List.mem_append_left _ hp), hA.1⟩,
    ⟨hOg, hyg, by omega, fun p hp => hf p (by simp only [passCuts]; exact List.mem_append_right _ hp), hA.2⟩⟩

/-- **Every atom of an owner recipe in order flows off the pairs `free` at the typed datum** under the invariant
`OwnerJL` (Lemmas 14.34 and 14.37). -/
theorem ownerAtom_flowsTD (hact1 : ∀ t, act t 1 = 1) (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c)) (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hX : X.letterOf = lo) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a) (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a)
    (hD : (𝓡).DualLaw) (hS : (𝓡).StepDual) (hw0 : ∀ lam J, wv lam J (.lit []) = [])
    (hwcup : ∀ lam q σ, wv lam (.cup q) σ = (𝓡).den P (cupCapLift outP lam (.cup q) : H) σ)
    (hwcap : ∀ lam q σ, wv lam (.cap q) σ = (𝓡).den P (cupCapLift outP lam (.cap q) : H) σ)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    {ρ : H} {r : Recipe} {offW offV offT : ℕ} {ms : List AccTerm} (hr0 : ∀ f g, r ≠ .comp f g)
    (hr1 : ∀ f g, r ≠ .tensor f g)
    (hN : RecipeNodeOKL outP X ws letterCup carries NT ra cutsAt segs cw cv P O (TurnLettersL T inProgram outP X ws letterCup)
      tabV rail TableOK ρ r offW offV ms)
    (hcr : RecipeCapsRead ws ra rail X letterCup r)
    (hJ : 𝒥 ev y O ρ r offW offV offT ms) :
    RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt segs
      cw cv 𝓡 P 𝓅𝓁 ev y O ρ r offW offV offT ms := by
  obtain ⟨hO, hy, hylen, hfree, hA⟩ := hJ
  have hF : OwnerAtomFactsL T lo tl loT hτ pv D₀ untyped hcount P κ code hr inProgram outP X ws letterCup couponOutL carries
      tabC tabF sm NT ra cutsAt segs cw cv tabV rail wv ev y ρ r offW offV ms := by
    cases r with
    | comp f g => exact absurd rfl (hr0 f g)
    | tensor f g => exact absurd rfl (hr1 f g)
    | _ => exact hA
  obtain ⟨hun, hsum, hcap, htab⟩ := hF
  refine recipeFlowsFL_atom_td T lo tl loT hτ pv D₀ untyped hcount P κ code hr inProgram outP X ws letterCup couponOutL
    carries tabC tabF sm free NT ra cutsAt segs cw cv tabV rail TableOK wv ev y O hlt hout hX hws hPW hD hS hwcup
    couponLettersL hr0 hr1 hN hO hy hylen hun hsum hcr fun hrest => ?_
  rcases hrest with ⟨l, s, t, rfl, hL⟩ | ⟨w, rfl, hw⟩
  · obtain ⟨hfit, hflow, yi, yf, hsplit, hri, hi0, hfr, hf0⟩ := htab l s t rfl hL
    exact recipeFlowsFL_tableCoupon_td T lo tl loT hτ pv D₀ untyped hcount P κ code hr inProgram outP X ws letterCup
      couponOutL carries tabC tabF sm free NT ra cutsAt segs cw cv tabV rail wv ev y O hact1 hw0 hL hO hfit hflow yi yf
      hsplit hri hi0 hfr hf0
  · obtain ⟨hrw, hu, hmir⟩ := hcap w rfl hw
    refine recipeFlowsFL_readCap_td T lo tl loT hτ pv D₀ untyped hcount P κ code hr inProgram outP X ws letterCup couponOutL
      carries tabC tabF sm free NT ra cutsAt segs cw cv tabV rail wv ev y O hact1 hlt hin hout hX hws hrl hPW hD hS hw0
      hwcap hO hN.2.1 hN.2.2.2 hrw hu hmir (fun c hc => ?_) hy hylen
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
    exact hfree _ (List.mem_map.mpr ⟨(c, i), List.mem_zipIdx_iff_getElem?.mpr hi, rfl⟩)

/-- **An owner recipe flows off the pairs `free` at the typed datum** (Lemmas 14.34 and 14.37): at a node in order with
its permutations composed, its leaves at its lift, its caps reading their slots off the rail words and the invariant
`OwnerJL`. -/
theorem recipeFlowsFL_owner_td (hact1 : ∀ t, act t 1 = 1) (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hunlo : ∀ l a, untyped (T.lo l a) = a)
    (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c)) (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hX : X.letterOf = lo) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a) (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a)
    (hD : (𝓡).DualLaw) (hS : (𝓡).StepDual) (hw0 : ∀ lam J, wv lam J (.lit []) = [])
    (hwcup : ∀ lam q σ, wv lam (.cup q) σ = (𝓡).den P (cupCapLift outP lam (.cup q) : H) σ)
    (hwcap : ∀ lam q σ, wv lam (.cap q) σ = (𝓡).den P (cupCapLift outP lam (.cap q) : H) σ)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (ρ : H) (recipe : Recipe)
    (hN : RecipeNodeOKL outP X ws letterCup carries NT ra cutsAt segs cw cv P O (TurnLettersL T inProgram outP X ws letterCup)
      tabV rail TableOK ρ recipe 0 0 [])
    (hI : OwnerInvL inProgram outP ws NT ra cutsAt code leaf y ρ recipe 0 0 0 [])
    (hcr : RecipeCapsRead ws ra rail X letterCup recipe)
    (hJ : 𝒥 (AccTerm.eval leaf fr) y O ρ recipe 0 0 0 []) :
    RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt segs
      cw cv 𝓡 P 𝓅𝓁 (AccTerm.eval leaf fr) y O ρ recipe 0 0 0 [] := by
  refine recipeFlowsFL_ownerTD T lo tl loT hτ pv D₀ untyped hcount P κ code hr inProgram outP X ws letterCup couponOutL
    carries tabC tabF sm free NT ra cutsAt segs cw cv tabV rail TableOK O hlt hunlo hin hout hX hws hrl hPW leaf fr y
    (fun ρ r offW offV offT ms => 𝒥 (AccTerm.eval leaf fr) y O ρ r offW offV offT ms ∧
      RecipeCapsRead ws ra rail X letterCup r)
    (fun ρ f g offW offV offT ms h => by
      obtain ⟨j1, j2⟩ := ownerJL_comp T lo tl loT hτ pv D₀ untyped hcount P κ code hr inProgram outP X ws letterCup
        couponOutL carries tabC tabF sm free NT ra cutsAt segs cw cv tabV rail wv _ y O h.1
      exact ⟨⟨j1, h.2.1⟩, j2, h.2.2⟩)
    (fun ρ f g offW offV offT ms h => by
      obtain ⟨j1, j2⟩ := ownerJL_tensor T lo tl loT hτ pv D₀ untyped hcount P κ code hr inProgram outP X ws letterCup
        couponOutL carries tabC tabF sm free NT ra cutsAt segs cw cv tabV rail wv _ y O h.1
      exact ⟨⟨j1, h.2.1⟩, j2, h.2.2⟩)
    (fun ρ r offW offV offT ms h0 h1 hN' _ hJ' => ownerAtom_flowsTD T lo tl loT hτ pv D₀ untyped hcount P κ code hr inProgram
      outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt segs cw cv tabV rail TableOK wv _ y O hact1
      hlt hin hout hX hws hrl hPW hD hS hw0 hwcup hwcap couponLettersL h0 h1 hN' hJ'.2 hJ'.1)
    ρ recipe 0 0 0 [] hN hI ⟨hJ, hcr⟩

end TD

end SymPlGH.Record.Direct
