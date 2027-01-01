module

public import SymPlGH.Paper.Section14RecordPlusEntryLiveWitness

/-!
# The positions witnessed along chains of letters (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

A reading witnessed at the interfaces of a closed expression (`PosWit`) gives a masked assignment of positions to the
letters of its leaves (`exists_witFacts`, `witFacts_root`): the position of a letter off the summed letters, nothing
at a summed letter (`maskS`). The letters of the target of a leaf carry the masked witnessed output, the letters of
its source the masked witnessed input moved along the way to the leaf; across a band the masked position moves by the
moves of the composite, across a crossing and across a reader it stays (`WitFacts`). The assignment is glued from its
subtrees: on each subtree it holds for every assignment agreeing with it at the letters of the subtree.

Hence along a chain of letters from the reader of a text variable read unsummed the masked position at every letter
is the slot of the variable moved along the chain (`witVal_chain`), and a family of chains of the turn coordinates
with unsummed starts gives the turn tuple (`flowTurnsC_eq_of_posWit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Masked positions and chains of letters -/

/-- **The mask of a position at a letter**: the position at a letter off the summed letters, nothing at a summed
letter. -/
def maskS {n : ℕ} (sm : Fin n → Bool) (a : Fin n) (m : ℕ) : Option ℕ := if sm a then none else some m

theorem map_maskS {n : ℕ} (sm : Fin n → Bool) (a : Fin n) (m : ℕ) (f : ℕ → ℕ) :
    (maskS sm a m).map f = maskS sm a (f m) := by
  unfold maskS
  split <;> rfl

theorem maskS_congr {n : ℕ} {sm : Fin n → Bool} {a b : Fin n} {m m' : ℕ} (hab : sm a = sm b)
    (hm : sm a = false → m = m') : maskS sm a m = maskS sm b m' := by
  unfold maskS
  rw [← hab]
  cases h : sm a
  · simp [hm h]
  · simp

theorem maskS_eq_some {n : ℕ} {sm : Fin n → Bool} {a : Fin n} {m m' : ℕ} (h : maskS sm a m = some m') :
    sm a = false ∧ m = m' := by
  unfold maskS at h
  cases hs : sm a <;> simp [hs] at h
  exact ⟨rfl, h⟩

theorem getElem_congr_w {α : Type} {l l' : List α} {k k' : ℕ} (h : l[k]? = l'[k']?) (hk : k < l.length)
    (hk' : k' < l'.length) : l[k]'hk = l'[k']'hk' := by
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] at h
  exact Option.some.inj h

/-- A compressed expression that is a leaf. -/
def IsLeafC {n : ℕ} {S : CouponSignature n} (c : CExpr S) : Prop :=
  (∀ f g, c ≠ .comp f g) ∧ ∀ f g, c ≠ .tensor f g

/-- The free selections of an expression are leaves of it. -/
theorem leavesFrom_mem_of_freeSelects {n : ℕ} {S : CouponSignature n} :
    ∀ (c : CExpr S) (o : ℕ) (e : ℕ × CExpr S), e ∈ freeSelects c o → e ∈ leavesFrom c o
  | .comp f g, o, e, h => by
      simp only [freeSelects, List.mem_append] at h
      simp only [leavesFrom, List.mem_append]
      rcases h with h | h
      · exact Or.inl (leavesFrom_mem_of_freeSelects f o e h)
      · split_ifs at h with hx
        · simp at h
        · exact Or.inr (leavesFrom_mem_of_freeSelects g _ e h)
  | .tensor f g, o, e, h => by
      simp only [freeSelects, List.mem_append] at h
      simp only [leavesFrom, List.mem_append]
      rcases h with h | h
      · exact Or.inl (leavesFrom_mem_of_freeSelects f o e h)
      · exact Or.inr (leavesFrom_mem_of_freeSelects g _ e h)
  | .select _, _, _, h => h
  | .occ _, _, _, h => by simp [freeSelects] at h
  | .read _, _, _, h => by simp [freeSelects] at h
  | .identity _, _, _, h => by simp [freeSelects] at h
  | .cup _, _, _, h => by simp [freeSelects] at h
  | .cap _, _, _, h => by simp [freeSelects] at h
  | .table _ _ _, _, _, h => by simp [freeSelects] at h

/-- **A selection reads its input at the slots of its variables.** -/
def SelIn {L : ExactFieldPresentation} {R₀ : RecordDatum L} {d : ℕ} :
    CExpr R₀.signature → ℕ → List (Fin d) → TSel R₀.readerCount → Prop
  | .select ls, vb, y, σ => ∀ j < ls.length, σ.pos j = slotVal y (vb + j)
  | _, _, _, _ => True

section Chain

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **The masked position moves along a chain** (Lemma 14.47): for a masked assignment of positions to the
letters of an expression moving along every step of a chain by the move of the step, a letter with a position passes
it along the chain. -/
theorem chain_some (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) (V : ℕ × ℕ → Option ℕ)
    (hS : ∀ st x x', StepJoins ws passes c st x x' →
      V x' = (V x).map (movesPerm (stepMoves T code act inProgram outP X ws ρ c y st))) :
    ∀ (steps : List (FlowStep × Bool)) (x x' : ℕ × ℕ) (n : ℕ), LetterChainOK ws passes c x steps x' →
      V x = some n → V x' = some (chainTransport T code act inProgram outP X ws ρ c y steps n)
  | [], x, x', n, hc, hv => by
      have e : x = x' := hc
      subst e
      exact hv
  | (st, true) :: rest, x, x', n, hc, hv => by
      obtain ⟨z, hs, hr⟩ := hc
      have hz : V z = some (movesPerm (stepMoves T code act inProgram outP X ws ρ c y st) n) := by
        rw [hS st x z hs, hv]
        rfl
      exact chain_some ρ c y V hS rest z x' _ hr hz
  | (st, false) :: rest, x, x', n, hc, hv => by
      obtain ⟨z, hs, hr⟩ := hc
      have e := hS st z x hs
      rw [hv] at e
      cases hz : V z with
      | none =>
          rw [hz] at e
          simp at e
      | some m =>
          rw [hz] at e
          have em : m = (movesPerm (stepMoves T code act inProgram outP X ws ρ c y st))⁻¹ n := by
            have e' : n = movesPerm (stepMoves T code act inProgram outP X ws ρ c y st) m := Option.some.inj e
            rw [e']
            exact (Equiv.symm_apply_apply _ _).symm
          rw [em] at hz
          exact chain_some ρ c y V hS rest z x' _ hr hz

/-- **The turn tuple read along chains by a masked assignment**: when the masked positions move along every step,
start at the slots of the text variables at the starts of the chains and are the turn slots at the letters carrying
the turn coordinates, the turn tuple is the turn tuple of the chains. -/
theorem flowTurnsC_eq_of_vals (ρ : H) (c : CExpr R₀.signature) (Ch : ℕ → ℕ × List (FlowStep × Bool))
    (hCh : ChainsOK X ws letterCup passes tabTurns c Ch) (y t : List (Fin d))
    (ht : t.length = nTurns X ws letterCup c) (V : ℕ × ℕ → Option ℕ)
    (hS : ∀ st x x', StepJoins ws passes c st x x' →
      V x' = (V x).map (movesPerm (stepMoves T code act inProgram outP X ws ρ c y st)))
    (hvar : ∀ k < nTurns X ws letterCup c, ∀ x, (x, (Ch k).1) ∈ varLetters c 0 0 → V x = some (slotVal y (Ch k).1))
    (hturn : ∀ x k m, (x, k) ∈ turnLetters X ws letterCup tabTurns c 0 0 → V x = some m → m = slotVal t k) :
    flowTurnsC T code act inProgram outP X ws letterCup ρ c Ch y = t := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rcases t with _ | ⟨a, _⟩
    · simp [flowTurnsC]
    · exact a.elim0
  simp only [flowTurnsC, hd, ↓reduceDIte]
  refine List.ext_get (by rw [List.length_map, List.length_range, ht]) fun k h₁ h₂ => Fin.ext ?_
  have hk : k < nTurns X ws letterCup c := by simpa using h₁
  obtain ⟨x₀, x₁, h0, hc, h1⟩ := hCh k hk
  have hv1 := chain_some ρ c y V hS (Ch k).2 x₀ x₁ _ hc (hvar k hk x₀ h0)
  have e := hturn x₁ k _ h1 hv1
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  rw [e]
  have hv : slotVal t k = (t[k]).val := by simp [slotVal, List.getElem?_eq_getElem h₂]
  rw [hv]
  exact Nat.mod_eq_of_lt (t[k]).isLt

end Chain

/-! ## The masked positions witnessed at the letters -/

section WitnessDefs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (sm : Fin R₀.letters → Bool)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
  (occVal : ℕ → Fin d)

/-- **A letter read unsummed at the targets of the leaves** of an expression whose first leaf is `o`. -/
def TgtUnsummed (c : CExpr R₀.signature) (o : ℕ) (x : ℕ × ℕ) : Prop :=
  ∀ e ∈ leavesFrom c o, ∀ k (hk : k < (outLettersC X ws e.2).length),
    ((runTgt ws e.2 e.1).getD k letDflt).1 = x → sm ((outLettersC X ws e.2)[k]'hk) = false

/-- **The tables pass their letters unsummed or summed alike**: a letter of the target of a table that it passes is
summed exactly when the letter of its source that it continues is. -/
def CrossMask : CExpr R₀.signature → Prop
  | .table l s t => ∀ j < (portWordAt ws t).length, passes l s t j →
      ((portWordAt ws t)[j]?).map (fun a => sm (X.letterOf a)) =
        ((portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]?).map (fun a => sm (X.letterOf a))
  | .comp f g => CrossMask f ∧ CrossMask g
  | .tensor f g => CrossMask f ∧ CrossMask g
  | _ => True

/-- **The hypotheses of a witnessed reading** of an expression whose variables start at `vb` and whose turn slots
start at `tb`: its input carries its letters, its occurrence variables hold `occVal`, its reader values are in range,
and the positions `σ`, `σ'` are witnessed at its interfaces at the right lift `ρ`. -/
def WitHyps (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ) (y t : List (Fin d)) (σ σ' : TSel R₀.readerCount) :
    Prop :=
  TSel.letters σ = inLettersC X ws c ∧ vb + nVars c ≤ y.length ∧
    (∀ i a, (CExpr.varKinds c)[i]? = some (some a) → slotVal y (vb + i) < R₀.readerCount a) ∧
    (∀ i, (CExpr.varKinds c)[i]? = some none → y[vb + i]? = some (occVal (vb + i))) ∧
    tb + nTurns X ws letterCup c ≤ t.length ∧
    PosWit T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c
      ((y.drop vb).take (nVars c)) ((t.drop tb).take (nTurns X ws letterCup c)) σ σ'

/-- **The facts of a masked assignment `V` of positions to the letters** of an expression whose first leaf is `o`,
with input positions `σ` and output positions `σ'`: the letters of its target carry the masked output positions,
the letters of its source the masked input positions moved along the way to their leaves; along a band the masked
position moves by the moves of the composite, along a crossing and along a reader it stays; the letters of the
readers of the text variables read unsummed carry their slots, and a letter carrying a turn coordinate carries its
turn slot. -/
def WitFacts (ρ : H) (c : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d)) (σ σ' : TSel R₀.readerCount)
    (V : ℕ × ℕ → Option ℕ) : Prop :=
  (∀ k (hk : k < (outLettersC X ws c).length),
      V ((runTgt ws c o).getD k letDflt).1 = maskS sm ((outLettersC X ws c)[k]'hk) (σ'.pos k)) ∧
    (∀ k (hk : k < (inLettersC X ws c).length),
      V ((runSrc ws c o).getD k letDflt).1 =
        maskS sm ((inLettersC X ws c)[k]'hk) (movesPerm (srcMoves T code act inProgram outP X ws ρ c vb y k) (σ.pos k))) ∧
    (∀ i Tl Sr, (compPairs ws c o)[i]? = some (Tl, Sr) → ∀ k x x', Tl[k]? = some x → Sr[k]? = some x' →
      V x' = (V x).map (movesPerm (((compMoves T code act inProgram outP X ws ρ c vb y).getD i fun _ => []) k))) ∧
    (∀ o' l s t', (o', CExpr.table l s t') ∈ leavesFrom c o → ∀ j < (portWordAt ws t').length, passes l s t' j →
      V (o', (portWordAt ws s).length + j) = V (o', tableCont ws s (portWordAt ws s).length j)) ∧
    (∀ o' a, ((o', CExpr.read a) ∈ leavesFrom c o ∨ (o', CExpr.select [a]) ∈ leavesFrom c o) →
      V (o', 0) = V (o', 1)) ∧
    (∀ x i, (x, i) ∈ varLetters c vb o → TgtUnsummed sm X ws c o x → V x = some (slotVal y i)) ∧
    ∀ x k m, (x, k) ∈ turnLetters X ws letterCup tabTurns c tb o → V x = some m → m = slotVal t k

end WitnessDefs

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

theorem pos_drop_w (σ : TSel R₀.readerCount) (n j : ℕ) : TSel.pos (σ.drop n) j = σ.pos (n + j) := by
  simp [TSel.pos, List.getElem?_drop]

theorem srcMoves_leaf {c : CExpr R₀.signature} (hc : IsLeafC c) (ρ : H) (vb : ℕ) (y : List (Fin d)) (k : ℕ) :
    srcMoves T code act inProgram outP X ws ρ c vb y k = [] := by
  cases c
  all_goals first | exact absurd rfl (hc.1 _ _) | exact absurd rfl (hc.2 _ _) | rfl

/-! ### Splitting the hypotheses -/

theorem witHyps_comp (ρ : H) (f g : CExpr R₀.signature) (vb tb : ℕ) (y t : List (Fin d))
    (σ σ' : TSel R₀.readerCount) (h : WitHyps T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC
        tabF occVal ρ (.comp f g) vb tb y t σ σ') :
    ∃ μ : TSel R₀.readerCount, TSel.letters μ = outLettersC X ws f ∧
      WitHyps T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ f vb tb y t σ μ ∧
      (outLettersC X ws f = inLettersC X ws g →
        WitHyps T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ g (vb + nVars
            f) (tb + nTurns X ws letterCup f) y t μ σ') := by
  have hnv := nVars_comp f g
  have hnt := nTurns_comp X ws letterCup f g
  have et : ((t.drop tb).take (nTurns X ws letterCup (.comp f g))).take
      (nTurns X ws letterCup f) = (t.drop tb).take (nTurns X ws letterCup f) := by rw [hnt, take_loc]
  have et2 : ((t.drop tb).take (nTurns X ws letterCup (.comp f g))).drop
      (nTurns X ws letterCup f) = (t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) := by
    rw [hnt, drop_loc]
  obtain ⟨hl, hlen, hr, ho, hTl, hw⟩ := h
  obtain ⟨⟨hlf, hrf, hof⟩, ⟨-, hrg, hog⟩⟩ :=
    flowHyps_split_vars (occVal := occVal) f g (.comp f g) rfl vb y hlen hr ho
  obtain ⟨μ, hμ, hwf, hwg⟩ := hw
  rw [loc_take y vb f g _ hnv, et] at hwf
  rw [loc_drop y vb f g _ hnv, et2] at hwg
  rw [hnt] at hTl
  rw [hnv] at hlen
  exact ⟨μ, hμ, ⟨hl, hlf, hrf, hof, by omega, hwf⟩, fun hfg => ⟨hμ.trans hfg, by omega, hrg, hog, by omega, hwg⟩⟩

theorem witHyps_tensor (ρ : H) (f g : CExpr R₀.signature) (vb tb : ℕ) (y t : List (Fin d))
    (σ σ' : TSel R₀.readerCount) (h : WitHyps T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC
        tabF occVal ρ (.tensor f g) vb tb y t σ σ') :
    TSel.letters σ = inLettersC X ws f ++ inLettersC X ws g ∧
    WitHyps T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal (permLift (outP g)
        ρ) f vb tb y t
        (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f)))
        (σ'.take (outLettersC X ws f).length) ∧
      WitHyps T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ g (vb + nVars
          f) (tb + nTurns X ws letterCup f) y t (σ.drop (inLen ws f))
        (σ'.drop (outLettersC X ws f).length) := by
  have hnv := nVars_tensor f g
  have hnt := nTurns_tensor X ws letterCup f g
  have hn : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
  have et : ((t.drop tb).take (nTurns X ws letterCup (.tensor f g))).take
      (nTurns X ws letterCup f) = (t.drop tb).take (nTurns X ws letterCup f) := by rw [hnt, take_loc]
  have et2 : ((t.drop tb).take (nTurns X ws letterCup (.tensor f g))).drop
      (nTurns X ws letterCup f) = (t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) := by
    rw [hnt, drop_loc]
  obtain ⟨hl, hlen, hr, ho, hTl, hw⟩ := h
  obtain ⟨⟨hlf, hrf, hof⟩, ⟨-, hrg, hog⟩⟩ :=
    flowHyps_split_vars (occVal := occVal) f g (.tensor f g) rfl vb y hlen hr ho
  obtain ⟨hwf, hwg⟩ := hw
  rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, et] at hwf
  rw [loc_drop y vb f g _ hnv, et2] at hwg
  rw [hnt] at hTl
  rw [hnv] at hlen
  have hlt : TSel.letters σ = inLettersC X ws f ++ inLettersC X ws g := hl
  refine ⟨hlt, ⟨?_, hlf, hrf, hof, by omega, hwf⟩, ⟨?_, by omega, hrg, hog, by omega, hwg⟩⟩
  · rw [T.letters_moveSel R₀.readerCount hreaders, TSel.letters_take, hlt, ← hn, List.take_left' rfl]
  · rw [TSel.letters_drop, hlt, ← hn, List.drop_left' rfl]

theorem witHyps_leaf {c : CExpr R₀.signature} (hc : IsLeafC c) {ρ : H} {vb tb : ℕ} {y t : List (Fin d)}
    {σ σ' : TSel R₀.readerCount} (h : WitHyps T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC
        tabF occVal ρ c vb tb y t σ σ') :
    T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c vb tb y t σ ∧
      (isOccC c = false → AgreeS sm (outLettersC X ws c) σ'.pos (flowAt T hreaders code act inProgram outP X ws letterCup
          couponOutL tabF ρ c vb tb y t σ).pos) := by
  obtain ⟨hl, hlen, hr, ho, hTl, hw⟩ := h
  cases c
  all_goals first
    | exact absurd rfl (hc.1 _ _)
    | exact absurd rfl (hc.2 _ _)
    | (obtain ⟨hw1, hw2⟩ := hw; exact ⟨⟨hl, hlen, hr, ho, hTl, hw1⟩, hw2⟩)

theorem selIn_of_hyps (ρ : H) (ls : List (Fin R₀.letters)) (vb tb : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount) (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
        occVal ρ (.select ls) vb tb y t σ) : SelIn (.select ls) vb y σ := by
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

/-! ### The leaves -/

theorem cupOut_lt (q : ℕ × Bool) {k : ℕ} (h1 : k < (portWordAt ws q).length)
    (hk : k < (outLettersC X ws (CExpr.cup (S := R₀.signature) q)).length) :
    (outLettersC X ws (CExpr.cup (S := R₀.signature) q))[k]'hk = X.letterOf ((portWordAt ws q)[k]'h1) := by
  rw [← Option.some_inj, ← List.getElem?_eq_getElem hk]
  simp only [outLettersC, List.getElem?_map]
  rw [List.getElem?_append_left h1]
  simp [List.getElem?_eq_getElem h1]

theorem cupOut_ge (q : ℕ × Bool) {k : ℕ} (h1 : (portWordAt ws q).length ≤ k)
    (hk : k < (outLettersC X ws (CExpr.cup (S := R₀.signature) q)).length) :
    (outLettersC X ws (CExpr.cup (S := R₀.signature) q))[k]'hk = X.letterOf (dualLetter
      ((portWordAt ws q)[(portWordAt ws q).length + (portWordAt ws q).length - 1 - k]'(by
        simp [outLettersC, length_dualWord] at hk; omega))) := by
  have hk2 : k < (portWordAt ws q).length + (portWordAt ws q).length := by
    simpa [outLettersC, length_dualWord] using hk
  rw [← Option.some_inj, ← List.getElem?_eq_getElem hk]
  simp only [outLettersC, List.getElem?_map]
  rw [List.getElem?_append_right h1]
  simp only [WordNode.dualWord, List.getElem?_map]
  rw [List.getElem?_reverse (by omega)]
  rw [show (portWordAt ws q).length - 1 - (k - (portWordAt ws q).length) =
    (portWordAt ws q).length + (portWordAt ws q).length - 1 - k by omega]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

theorem capIn_lt (q : ℕ × Bool) {k : ℕ} (h1 : k < (portWordAt ws q).length)
    (hk : k < (inLettersC X ws (CExpr.cap (S := R₀.signature) q)).length) :
    (inLettersC X ws (CExpr.cap (S := R₀.signature) q))[k]'hk =
      X.letterOf (dualLetter ((portWordAt ws q)[(portWordAt ws q).length - 1 - k]'(by omega))) := by
  rw [← Option.some_inj, ← List.getElem?_eq_getElem hk]
  simp only [inLettersC, List.getElem?_map]
  rw [List.getElem?_append_left (by simpa [length_dualWord] using h1)]
  simp only [WordNode.dualWord, List.getElem?_map]
  rw [List.getElem?_reverse h1, List.getElem?_eq_getElem (by omega)]
  simp

theorem capIn_ge (q : ℕ × Bool) {k : ℕ} (h1 : (portWordAt ws q).length ≤ k)
    (hk : k < (inLettersC X ws (CExpr.cap (S := R₀.signature) q)).length) :
    (inLettersC X ws (CExpr.cap (S := R₀.signature) q))[k]'hk =
      X.letterOf ((portWordAt ws q)[k - (portWordAt ws q).length]'(by
        simp [inLettersC, length_dualWord] at hk; omega)) := by
  have hk2 : k < (portWordAt ws q).length + (portWordAt ws q).length := by
    simpa [inLettersC, length_dualWord] using hk
  rw [← Option.some_inj, ← List.getElem?_eq_getElem hk]
  simp only [inLettersC, List.getElem?_map]
  rw [List.getElem?_append_right (by simpa [length_dualWord] using h1)]
  rw [List.getElem?_eq_getElem (by simp [length_dualWord]; omega)]
  simp [length_dualWord]

/-- **A leaf whose source letters precede its target letters** carries masked positions at its letters. -/
theorem eqs_shift (c : CExpr R₀.signature) (o m : ℕ) (σ σ' : TSel R₀.readerCount)
    (hs : runSrc ws c o = lettersAt o m false)
    (ht : runTgt ws c o = (List.range (outLettersC X ws c).length).map fun j => ((o, m + j), false))
    (hm : (inLettersC X ws c).length = m) :
    ∃ v : ℕ × ℕ → Option ℕ, ∀ V : ℕ × ℕ → Option ℕ, (∀ x, o ≤ x.1 → x.1 < o + 1 → V x = v x) →
      (∀ k (hk : k < (outLettersC X ws c).length),
        V ((runTgt ws c o).getD k letDflt).1 = maskS sm ((outLettersC X ws c)[k]'hk) (σ'.pos k)) ∧
      ∀ k (hk : k < (inLettersC X ws c).length),
        V ((runSrc ws c o).getD k letDflt).1 = maskS sm ((inLettersC X ws c)[k]'hk) (σ.pos k) := by
  refine ⟨fun x => if x.2 < m then ((inLettersC X ws c)[x.2]?).bind (fun a => maskS sm a (σ.pos x.2))
    else ((outLettersC X ws c)[x.2 - m]?).bind (fun a => maskS sm a (σ'.pos (x.2 - m))),
    fun V hV => ⟨fun k hk => ?_, fun k hk => ?_⟩⟩
  · rw [ht, getD_shift o m _ hk]
    dsimp only
    rw [hV (o, m + k) (le_refl o) (by simp)]
    simp [List.getElem?_eq_getElem hk]
  · rw [hs, getD_lettersAt o m false (by omega)]
    dsimp only
    rw [hV (o, k) (le_refl o) (by simp)]
    simp [show k < m by omega, List.getElem?_eq_getElem hk]

theorem eqs_identity (ρ : H) (q : ℕ × Bool) (vb tb o : ℕ) (y t : List (Fin d)) (σ σ' : TSel R₀.readerCount)
    (hA : AgreeS sm (outLettersC X ws (CExpr.identity (S := R₀.signature) q)) σ'.pos (flowAt T hreaders code act inProgram
        outP X ws letterCup couponOutL tabF ρ (CExpr.identity (S := R₀.signature) q) vb tb y t σ).pos) :
    ∃ v : ℕ × ℕ → Option ℕ, ∀ V : ℕ × ℕ → Option ℕ, (∀ x, o ≤ x.1 → x.1 < o + 1 → V x = v x) →
      (∀ k (hk : k < (outLettersC X ws (CExpr.identity (S := R₀.signature) q)).length),
        V ((runTgt ws (CExpr.identity (S := R₀.signature) q) o).getD k letDflt).1 =
          maskS sm ((outLettersC X ws (CExpr.identity (S := R₀.signature) q))[k]'hk) (σ'.pos k)) ∧
      ∀ k (hk : k < (inLettersC X ws (CExpr.identity (S := R₀.signature) q)).length),
        V ((runSrc ws (CExpr.identity (S := R₀.signature) q) o).getD k letDflt).1 =
          maskS sm ((inLettersC X ws (CExpr.identity (S := R₀.signature) q))[k]'hk) (σ.pos k) := by
  refine ⟨fun x => ((inLettersC X ws (CExpr.identity (S := R₀.signature) q))[x.2]?).bind
    (fun a => maskS sm a (σ.pos x.2)), fun V hV => ⟨fun k hk => ?_, fun k hk => ?_⟩⟩
  · have hk' : k < (portWordAt ws q).length := by simpa [outLettersC] using hk
    have hki : k < (inLettersC X ws (CExpr.identity (S := R₀.signature) q)).length := hk
    rw [show (runTgt ws (.identity (S := R₀.signature) q) o).getD k letDflt = ((o, k), false) from
      getD_lettersAt o _ false hk']
    dsimp only
    rw [hV (o, k) (le_refl o) (by simp)]
    simp only [List.getElem?_eq_getElem hki, Option.bind_some]
    exact maskS_congr rfl fun h => (hA k hk h).symm
  · have hk' : k < (portWordAt ws q).length := by simpa [inLettersC] using hk
    rw [show (runSrc ws (.identity (S := R₀.signature) q) o).getD k letDflt = ((o, k), false) from
      getD_lettersAt o _ false hk']
    dsimp only
    rw [hV (o, k) (le_refl o) (by simp)]
    simp only [List.getElem?_eq_getElem hk, Option.bind_some]

theorem eqs_cup (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a)) (ρ : H) (q : ℕ × Bool)
    (vb tb o : ℕ) (y t : List (Fin d)) (σ σ' : TSel R₀.readerCount) (hLF : LeafFacts T hreaders code act inProgram outP X
        ws letterCup couponOutL tabF passes tabTurns ρ (CExpr.cup (S := R₀.signature) q) vb tb y t σ)
    (hA : AgreeS sm (outLettersC X ws (CExpr.cup (S := R₀.signature) q)) σ'.pos (flowAt T hreaders code act inProgram outP
        X ws letterCup couponOutL tabF ρ (CExpr.cup (S := R₀.signature) q) vb tb y t σ).pos) :
    ∃ v : ℕ × ℕ → Option ℕ, ∀ V : ℕ × ℕ → Option ℕ, (∀ x, o ≤ x.1 → x.1 < o + 1 → V x = v x) →
      (∀ k (hk : k < (outLettersC X ws (CExpr.cup (S := R₀.signature) q)).length),
        V ((runTgt ws (CExpr.cup (S := R₀.signature) q) o).getD k letDflt).1 = maskS sm ((outLettersC X ws (CExpr.cup
            (S := R₀.signature) q))[k]'hk) (σ'.pos k)) ∧
      ∀ k (hk : k < (inLettersC X ws (CExpr.cup (S := R₀.signature) q)).length),
        V ((runSrc ws (CExpr.cup (S := R₀.signature) q) o).getD k letDflt).1 = maskS sm ((inLettersC X ws (CExpr.cup
            (S := R₀.signature) q))[k]'hk) (σ.pos k) := by
  have hL : ∀ i < (portWordAt ws q).length + (portWordAt ws q).length,
      (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (CExpr.cup (S := R₀.signature) q) vb tb y
          t σ).pos i = slotVal t (tb + i) ∧
        slotVal t (tb + i) = slotVal t (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i)) := hLF
  refine ⟨fun x => ((portWordAt ws q)[x.2]?).bind (fun a => maskS sm (X.letterOf a) (σ'.pos x.2)),
    fun V hV => ⟨fun k hk => ?_, fun k hk => ?_⟩⟩
  · have hk2 : k < (portWordAt ws q).length + (portWordAt ws q).length := by
      simpa [outLettersC, length_dualWord] using hk
    rw [show (runTgt ws (.cup (S := R₀.signature) q) o).getD k letDflt = _ from getD_cupTgt o _ hk2]
    split_ifs with h1
    · dsimp only
      rw [hV (o, k) (le_refl o) (by simp)]
      simp only [List.getElem?_eq_getElem h1, Option.bind_some]
      rw [cupOut_lt q h1 hk]
    · have hj : (portWordAt ws q).length + (portWordAt ws q).length - 1 - k < (portWordAt ws q).length := by omega
      have hjo : (portWordAt ws q).length + (portWordAt ws q).length - 1 - k <
          (outLettersC X ws (CExpr.cup (S := R₀.signature) q)).length := by
        simp [outLettersC, length_dualWord]; omega
      dsimp only
      rw [hV (o, _) (le_refl o) (by simp)]
      simp only [List.getElem?_eq_getElem hj, Option.bind_some]
      rw [cupOut_ge q (by omega) hk]
      refine maskS_congr (hsmD _).symm fun h => ?_
      have a1 := hA _ hjo (by rw [cupOut_lt q hj hjo]; exact h)
      have a2 := hA k hk (by rw [cupOut_ge q (by omega) hk, hsmD]; exact h)
      rw [a1, a2, (hL _ (by omega)).1, (hL k hk2).1, (hL k hk2).2]
  · simp [inLettersC] at hk

theorem eqs_cap (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a)) (ρ : H) (q : ℕ × Bool)
    (vb tb o : ℕ) (y t : List (Fin d)) (σ σ' : TSel R₀.readerCount) (hLF : LeafFacts T hreaders code act inProgram outP X
        ws letterCup couponOutL tabF passes tabTurns ρ (CExpr.cap (S := R₀.signature) q) vb tb y t σ) :
    ∃ v : ℕ × ℕ → Option ℕ, ∀ V : ℕ × ℕ → Option ℕ, (∀ x, o ≤ x.1 → x.1 < o + 1 → V x = v x) →
      (∀ k (hk : k < (outLettersC X ws (CExpr.cap (S := R₀.signature) q)).length),
        V ((runTgt ws (CExpr.cap (S := R₀.signature) q) o).getD k letDflt).1 = maskS sm ((outLettersC X ws (CExpr.cap
            (S := R₀.signature) q))[k]'hk) (σ'.pos k)) ∧
      ∀ k (hk : k < (inLettersC X ws (CExpr.cap (S := R₀.signature) q)).length),
        V ((runSrc ws (CExpr.cap (S := R₀.signature) q) o).getD k letDflt).1 = maskS sm ((inLettersC X ws (CExpr.cap
            (S := R₀.signature) q))[k]'hk) (σ.pos k) := by
  have hL : ∀ i < (portWordAt ws q).length + (portWordAt ws q).length,
      σ.pos i = slotVal t (tb + i) ∧
        slotVal t (tb + i) = slotVal t (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i)) := hLF
  refine ⟨fun x => ((portWordAt ws q)[x.2]?).bind
    (fun a => maskS sm (X.letterOf a) (σ.pos ((portWordAt ws q).length + x.2))),
    fun V hV => ⟨fun k hk => ?_, fun k hk => ?_⟩⟩
  · simp [outLettersC] at hk
  · have hk2 : k < (portWordAt ws q).length + (portWordAt ws q).length := by
      simpa [inLettersC, length_dualWord] using hk
    rw [show (runSrc ws (.cap (S := R₀.signature) q) o).getD k letDflt = _ from getD_capSrc o _ hk2]
    split_ifs with h1
    · dsimp only
      rw [hV (o, _) (le_refl o) (by simp)]
      simp only [List.getElem?_eq_getElem (show (portWordAt ws q).length - 1 - k < (portWordAt ws q).length by
        omega), Option.bind_some]
      rw [capIn_lt q h1 hk]
      refine maskS_congr (hsmD _).symm fun _ => ?_
      rw [(hL _ (by omega)).1, (hL k hk2).1, (hL k hk2).2]
      congr 2
      omega
    · dsimp only
      rw [hV (o, _) (le_refl o) (by simp)]
      simp only [List.getElem?_eq_getElem (show k - (portWordAt ws q).length < (portWordAt ws q).length by
        omega), Option.bind_some]
      rw [capIn_ge q (by omega) hk]
      congr 2
      omega

/-- **The facts of a leaf** from the masked positions at its letters. -/
theorem witFacts_of_eqs {c : CExpr R₀.signature} (hc : IsLeafC c) {ρ : H} {vb tb o : ℕ} {y t : List (Fin d)}
    {σ σ' : TSel R₀.readerCount} (hLF : LeafFacts T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes
        tabTurns ρ c vb tb y t σ) (hS : SelIn c vb y σ)
    (hA : isOccC c = false → AgreeS sm (outLettersC X ws c) σ'.pos (flowAt T hreaders code act inProgram outP X ws
        letterCup couponOutL tabF ρ c vb tb y t σ).pos)
    (hX : CrossMask sm X ws passes c) (V : ℕ × ℕ → Option ℕ)
    (E1 : ∀ k (hk : k < (outLettersC X ws c).length),
      V ((runTgt ws c o).getD k letDflt).1 = maskS sm ((outLettersC X ws c)[k]'hk) (σ'.pos k))
    (E2 : ∀ k (hk : k < (inLettersC X ws c).length),
      V ((runSrc ws c o).getD k letDflt).1 = maskS sm ((inLettersC X ws c)[k]'hk) (σ.pos k)) :
    WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ c vb tb o y t σ σ' V := by
  refine ⟨E1, fun k hk => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [srcMoves_leaf hc]
    exact E2 k hk
  · intro i Tl Sr hi
    cases c
    all_goals first | exact absurd rfl (hc.1 _ _) | exact absurd rfl (hc.2 _ _) | simp [compPairs] at hi
  · intro o' l s t' hm j hj hp
    cases c with
    | table l₀ s₀ t₀ =>
        simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        obtain ⟨hL1, -⟩ := hLF
        obtain ⟨hlt, hpos⟩ := hL1 j hj hp
        have hjo : j < (outLettersC X ws (CExpr.table (S := R₀.signature) l s t')).length := by
          simpa [outLettersC] using hj
        have hci : tableCont ws s (portWordAt ws s).length j <
            (inLettersC X ws (CExpr.table (S := R₀.signature) l s t')).length := by
          simpa [inLettersC] using hlt
        have e1 := E1 j hjo
        rw [show (runTgt ws (.table (S := R₀.signature) l s t') o').getD j letDflt =
          ((o', (portWordAt ws s).length + j), false) from getD_shift _ _ _ hj] at e1
        have e2 := E2 _ hci
        rw [show (runSrc ws (.table (S := R₀.signature) l s t') o').getD (tableCont ws s (portWordAt ws s).length j)
          letDflt = ((o', tableCont ws s (portWordAt ws s).length j), false) from getD_lettersAt _ _ _ hlt] at e2
        dsimp only at e1 e2
        rw [e1, e2]
        have hx : ((portWordAt ws t')[j]?).map (fun a => sm (X.letterOf a)) =
            ((portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]?).map (fun a => sm (X.letterOf a)) :=
          hX j hj hp
        rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hlt] at hx
        simp only [Option.map_some, Option.some.injEq] at hx
        have eo : (outLettersC X ws (CExpr.table (S := R₀.signature) l s t'))[j]'hjo =
            X.letterOf ((portWordAt ws t')[j]'hj) := by simp [outLettersC]
        have ei : (inLettersC X ws (CExpr.table (S := R₀.signature) l s t'))[tableCont ws s (portWordAt ws s).length
            j]'hci =
            X.letterOf ((portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]'hlt) := by simp [inLettersC]
        refine maskS_congr (by rw [eo, ei]; exact hx) fun h => ?_
        rw [hA rfl j hjo h, hpos]
    | comp f g => exact absurd rfl (hc.1 f g)
    | tensor f g => exact absurd rfl (hc.2 f g)
    | _ => simp [leavesFrom] at hm
  · intro o' a hm
    cases c with
    | read a₀ =>
        simp [leavesFrom] at hm
        obtain ⟨rfl, rfl⟩ := hm
        have e1 := E1 0 (by simp [outLettersC])
        have e2 := E2 0 (by simp [inLettersC])
        change V (o', 1) = _ at e1
        change V (o', 0) = _ at e2
        rw [e2, e1]
        obtain ⟨h1, h2⟩ := hLF
        exact maskS_congr rfl fun h => by rw [h2, hA rfl 0 (by simp [outLettersC]) h, h1]
    | select ls =>
        simp [leavesFrom] at hm
        obtain ⟨rfl, rfl⟩ := hm
        have e1 := E1 0 (by simp [outLettersC])
        have e2 := E2 0 (by simp [inLettersC])
        change V (o', 1) = _ at e1
        change V (o', 0) = _ at e2
        rw [e2, e1]
        have hL : ∀ j < [a].length, (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.select
            [a]) vb tb y t σ).pos j = slotVal y (vb + j) := hLF
        have hS' : ∀ j < [a].length, σ.pos j = slotVal y (vb + j) := hS
        exact maskS_congr rfl fun h => by rw [hS' 0 (by simp), hA rfl 0 (by simp [outLettersC]) h, hL 0 (by simp)]
    | comp f g => exact absurd rfl (hc.1 f g)
    | tensor f g => exact absurd rfl (hc.2 f g)
    | _ => simp [leavesFrom] at hm
  · intro x i hm hu
    cases c with
    | read a =>
        simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        have hs : sm a = false := hu (o, .read a) (by simp [leavesFrom]) 0 (by simp [outLettersC]) rfl
        have e1 := E1 0 (by simp [outLettersC])
        change V (o, 1) = maskS sm a (σ'.pos 0) at e1
        obtain ⟨h1, -⟩ := hLF
        rw [e1]
        simp [maskS, hs, hA rfl 0 (by simp [outLettersC]) hs, h1]
    | select ls =>
        simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
        obtain ⟨j, hj, rfl, rfl⟩ := hm
        have hjo : j < (outLettersC X ws (CExpr.select (S := R₀.signature) ls)).length := hj
        have hs : sm (ls[j]'hj) = false :=
          hu (o, .select ls) (by simp [leavesFrom]) j hjo (congrArg Prod.fst (getD_shift o ls.length ls.length hj))
        have e1 := E1 j hjo
        rw [show (runTgt ws (.select (S := R₀.signature) ls) o).getD j letDflt = ((o, ls.length + j), false) from
          getD_shift _ _ _ hj] at e1
        change V (o, ls.length + j) = maskS sm (ls[j]'hj) (σ'.pos j) at e1
        have hL : ∀ j < ls.length, (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.select ls)
            vb tb y t σ).pos j = slotVal y (vb + j) := hLF
        rw [e1]
        simp [maskS, hs, hA rfl j hjo hs, hL j hj]
    | comp f g => exact absurd rfl (hc.1 f g)
    | tensor f g => exact absurd rfl (hc.2 f g)
    | _ => simp [varLetters] at hm
  · intro x k m hm hv
    cases c with
    | cup q =>
        simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
        obtain ⟨i, hi, rfl, rfl⟩ := hm
        have hio : i < (outLettersC X ws (CExpr.cup (S := R₀.signature) q)).length := by
          rwa [← length_runTgt_out X ws _ o]
        rw [E1 i hio] at hv
        obtain ⟨hs, rfl⟩ := maskS_eq_some hv
        have hi' : i < (portWordAt ws q).length + (portWordAt ws q).length := by simpa [runTgt, lettersAt] using hi
        have hL : ∀ i < (portWordAt ws q).length + (portWordAt ws q).length,
            (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (CExpr.cup (S := R₀.signature) q)
                vb tb y t σ).pos i = slotVal t (tb + i) ∧
              slotVal t (tb + i) = slotVal t (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i)) :=
          hLF
        rw [hA rfl i hio hs]
        exact (hL i hi').1
    | cap q =>
        simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
        obtain ⟨i, hi, rfl, rfl⟩ := hm
        have hio : i < (inLettersC X ws (CExpr.cap (S := R₀.signature) q)).length := by
          rwa [length_inLettersC, ← length_runSrc (R := R₀) ws _ o]
        rw [E2 i hio] at hv
        obtain ⟨-, rfl⟩ := maskS_eq_some hv
        have hi' : i < (portWordAt ws q).length + (portWordAt ws q).length := by simpa [runSrc, lettersAt] using hi
        have hL : ∀ i < (portWordAt ws q).length + (portWordAt ws q).length,
            σ.pos i = slotVal t (tb + i) ∧
              slotVal t (tb + i) = slotVal t (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i)) :=
          hLF
        exact (hL i hi').1
    | table l s t' =>
        simp only [turnLetters, List.mem_map, Prod.mk.injEq] at hm
        obtain ⟨p, hp, rfl, rfl⟩ := hm
        obtain ⟨-, hL2⟩ := hLF
        obtain ⟨hlt, hpos⟩ := hL2 p hp
        have hpo : p.1 < (outLettersC X ws (CExpr.table (S := R₀.signature) l s t')).length := by
          simpa [outLettersC] using hlt
        have e1 := E1 p.1 hpo
        rw [show (runTgt ws (.table (S := R₀.signature) l s t') o).getD p.1 letDflt =
          ((o, (portWordAt ws s).length + p.1), false) from getD_shift _ _ _ hlt] at e1
        dsimp only at e1
        rw [e1] at hv
        obtain ⟨hs, rfl⟩ := maskS_eq_some hv
        rw [hA rfl p.1 hpo hs]
        exact hpos
    | comp f g => exact absurd rfl (hc.1 f g)
    | tensor f g => exact absurd rfl (hc.2 f g)
    | _ => simp [turnLetters] at hm

/-! ### Composites and tensor products -/

theorem witFacts_comp (ρ : H) (f g : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d))
    (σ μ σ' : TSel R₀.readerCount) (V : ℕ × ℕ → Option ℕ) (hfg : outLettersC X ws f = inLettersC X ws g)
    (Ff : WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ f vb tb o y t σ μ V)
    (Fg : WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ g (vb + nVars f) (tb + nTurns X ws
        letterCup f) (o + leafCount f) y t μ σ' V) :
    WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ (.comp f g) vb tb o y t σ σ' V := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := Ff
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := Fg
  refine ⟨g1, f2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i Tl Sr hi k x x' hx hx'
    cases i with
    | zero =>
        simp only [compPairs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        obtain ⟨hk, ex⟩ := getElem?_map_fst hx
        obtain ⟨hk', ex'⟩ := getElem?_map_fst hx'
        have hkf : k < (outLettersC X ws f).length := by rwa [← length_runTgt_out X ws f o]
        have hkg : k < (inLettersC X ws g).length := by
          rwa [length_inLettersC, ← length_runSrc (R := R₀) ws g (o + leafCount f)]
        have e1 := f1 k hkf
        have e2 := g2 k hkg
        rw [List.getD_eq_getElem _ _ hk, ex] at e1
        rw [List.getD_eq_getElem _ _ hk', ex'] at e2
        rw [e1, e2, map_maskS, List.getElem_of_eq hfg hkf]
        rfl
    | succ i =>
        simp only [compPairs, List.getElem?_cons_succ] at hi
        have hl := length_compMoves T code act inProgram outP X ws ρ f vb y o
        by_cases h1 : i < (compPairs ws f o).length
        · rw [List.getElem?_append_left h1] at hi
          have hm : ((compMoves T code act inProgram outP X ws ρ (.comp f g) vb y).getD (i + 1) fun _ => []) = ((compMoves
              T code act inProgram outP X ws ρ f vb y).getD i fun _ => []) := by
            simp only [compMoves, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
            rw [List.getElem?_append_left (by omega)]
          rw [hm]
          exact f3 i Tl Sr hi k x x' hx hx'
        · rw [List.getElem?_append_right (by omega)] at hi
          have hm : ((compMoves T code act inProgram outP X ws ρ (.comp f g) vb y).getD (i + 1) fun _ => []) =
              ((compMoves T code act inProgram outP X ws ρ g (vb + nVars f) y).getD (i - (compPairs ws f o).length) fun _
                  => []) := by
            simp only [compMoves, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
            rw [List.getElem?_append_right (by omega), hl]
          rw [hm]
          exact g3 _ Tl Sr hi k x x' hx hx'
  · intro o' l s t' hm j hj hp
    simp only [leavesFrom, List.mem_append] at hm
    rcases hm with hm | hm
    · exact f4 o' l s t' hm j hj hp
    · exact g4 o' l s t' hm j hj hp
  · intro o' a hm
    simp only [leavesFrom, List.mem_append] at hm
    rcases hm with (hm | hm) | (hm | hm)
    · exact f5 o' a (Or.inl hm)
    · exact g5 o' a (Or.inl hm)
    · exact f5 o' a (Or.inr hm)
    · exact g5 o' a (Or.inr hm)
  · intro x i hm hu
    simp only [varLetters, List.mem_append] at hm
    rcases hm with hm | hm
    · exact f6 x i hm (by
        intro e he k hk hx
        exact hu e (by simp only [leavesFrom]; exact List.mem_append_left _ he) k hk hx)
    · exact g6 x i hm (by
        intro e he k hk hx
        exact hu e (by simp only [leavesFrom]; exact List.mem_append_right _ he) k hk hx)
  · intro x k m hm hv
    simp only [turnLetters, List.mem_append] at hm
    rcases hm with hm | hm
    · exact f7 x k m hm hv
    · exact g7 x k m hm hv

theorem witFacts_tensor (ρ : H) (f g : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d))
    (σ σ' : TSel R₀.readerCount) (V : ℕ × ℕ → Option ℕ)
    (hl : TSel.letters σ = inLettersC X ws f ++ inLettersC X ws g)
    (Ff : WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns (permLift (outP g) ρ) f vb tb o y t
      (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
        (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f)))
      (σ'.take (outLettersC X ws f).length) V)
    (Fg : WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ g (vb + nVars f) (tb + nTurns X ws
        letterCup f) (o + leafCount f) y t (σ.drop (inLen ws f))
      (σ'.drop (outLettersC X ws f).length) V) :
    WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ (.tensor f g) vb tb o y t σ σ' V := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := Ff
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := Fg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hlen : (outLettersC X ws (.tensor f g)).length =
        (outLettersC X ws f).length + (outLettersC X ws g).length := by simp [outLettersC]
    have hrf := length_runTgt_out X ws f o
    by_cases h1 : k < (outLettersC X ws f).length
    · have hg : (runTgt ws (.tensor f g) o).getD k letDflt = (runTgt ws f o).getD k letDflt := by
        simp only [runTgt, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega)]
      have ho : (outLettersC X ws (.tensor f g))[k]'hk = (outLettersC X ws f)[k]'h1 :=
        getElem_congr_w (by simp only [outLettersC]; rw [List.getElem?_append_left h1]) hk h1
      rw [hg, ho, f1 k h1, TSel.pos_take' σ' h1]
    · have hk' : k - (outLettersC X ws f).length < (outLettersC X ws g).length := by omega
      have hg : (runTgt ws (.tensor f g) o).getD k letDflt =
          (runTgt ws g (o + leafCount f)).getD (k - (outLettersC X ws f).length) letDflt := by
        simp only [runTgt, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), hrf]
      have ho : (outLettersC X ws (.tensor f g))[k]'hk = (outLettersC X ws g)[k - (outLettersC X ws f).length]'hk' :=
        getElem_congr_w (by simp only [outLettersC]; rw [List.getElem?_append_right (by omega)]) hk hk'
      rw [hg, ho, g1 _ hk', pos_drop_w]
      congr 2
      omega
  · intro k hk
    have hn : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
    have hlf := length_runSrc (R := R₀) ws f o
    have hlen : (inLettersC X ws (.tensor f g)).length =
        (inLettersC X ws f).length + (inLettersC X ws g).length := by simp [inLettersC]
    by_cases h1 : k < inLen ws f
    · have e1 : TSel.letters (σ.take (inLen ws f)) = inLettersC X ws f := by
        rw [TSel.letters_take, hl, ← hn, List.take_left' rfl]
      have hkf : k < (inLettersC X ws f).length := by omega
      have ho : (inLettersC X ws (.tensor f g))[k]'hk = (inLettersC X ws f)[k]'hkf :=
        getElem_congr_w (by simp only [inLettersC]; rw [List.getElem?_append_left hkf]) hk hkf
      have hg : (runSrc ws (.tensor f g) o).getD k letDflt = (runSrc ws f o).getD k letDflt := by
        simp only [runSrc, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega)]
      have ih := f2 k hkf
      rw [pos_moveSel_armMove ρ f g vb y σ e1 k h1] at ih
      rw [hg, ho, ih, movesPerm_srcMoves_tensor T code act inProgram outP X ws ρ f g vb y k h1, Equiv.Perm.mul_apply]
    · have hkg : k - inLen ws f < (inLettersC X ws g).length := by omega
      have ho : (inLettersC X ws (.tensor f g))[k]'hk = (inLettersC X ws g)[k - inLen ws f]'hkg :=
        getElem_congr_w (by simp only [inLettersC]; rw [List.getElem?_append_right (by omega), hn]) hk hkg
      have hg : (runSrc ws (.tensor f g) o).getD k letDflt =
          (runSrc ws g (o + leafCount f)).getD (k - inLen ws f) letDflt := by
        simp only [runSrc, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), hlf]
      have hp : TSel.pos (σ.drop (inLen ws f)) (k - inLen ws f) = σ.pos k := by
        rw [pos_drop_w]
        congr 1
        omega
      have ih := g2 _ hkg
      rw [hp] at ih
      rw [hg, ho, ih]
      simp only [srcMoves, h1, ite_false]
  · intro i Tl Sr hi k x x' hx hx'
    simp only [compPairs] at hi
    have hl := length_compMoves T code act inProgram outP X ws (permLift (outP g) ρ) f vb y o
    by_cases h1 : i < (compPairs ws f o).length
    · rw [List.getElem?_append_left h1] at hi
      have hm : ((compMoves T code act inProgram outP X ws ρ (.tensor f g) vb y).getD i fun _ => []) =
          ((compMoves T code act inProgram outP X ws (permLift (outP g) ρ) f vb y).getD i fun _ => []) := by
        simp only [compMoves, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega)]
      rw [hm]
      exact f3 i Tl Sr hi k x x' hx hx'
    · rw [List.getElem?_append_right (by omega)] at hi
      have hm : ((compMoves T code act inProgram outP X ws ρ (.tensor f g) vb y).getD i fun _ => []) =
          ((compMoves T code act inProgram outP X ws ρ g (vb + nVars f) y).getD (i - (compPairs ws f o).length) fun _ =>
              []) := by
        simp only [compMoves, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), hl]
      rw [hm]
      exact g3 _ Tl Sr hi k x x' hx hx'
  · intro o' l s t' hm j hj hp
    simp only [leavesFrom, List.mem_append] at hm
    rcases hm with hm | hm
    · exact f4 o' l s t' hm j hj hp
    · exact g4 o' l s t' hm j hj hp
  · intro o' a hm
    simp only [leavesFrom, List.mem_append] at hm
    rcases hm with (hm | hm) | (hm | hm)
    · exact f5 o' a (Or.inl hm)
    · exact g5 o' a (Or.inl hm)
    · exact f5 o' a (Or.inr hm)
    · exact g5 o' a (Or.inr hm)
  · intro x i hm hu
    simp only [varLetters, List.mem_append] at hm
    rcases hm with hm | hm
    · exact f6 x i hm (by
        intro e he k hk hx
        exact hu e (by simp only [leavesFrom]; exact List.mem_append_left _ he) k hk hx)
    · exact g6 x i hm (by
        intro e he k hk hx
        exact hu e (by simp only [leavesFrom]; exact List.mem_append_right _ he) k hk hx)
  · intro x k m hm hv
    simp only [turnLetters, List.mem_append] at hm
    rcases hm with hm | hm
    · exact f7 x k m hm hv
    · exact g7 x k m hm hv

/-! ### The masked positions witnessed at the letters -/

/-- **A witnessed reading has masked positions at the letters** (Lemma 14.47, from a nonzero selected block):
for an expression typed by letters, whose tables pass their letters and carry their turn slots, whose caps read their
slots and whose tables pass their letters unsummed or summed alike, at a witnessed reading there is a masked assignment
of positions to its letters with the facts of `WitFacts`, for every assignment agreeing with it at the letters of the
expression. -/
theorem exists_witFacts (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    (y t : List (Fin d)) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (vb tb o : ℕ) (σ σ' : TSel R₀.readerCount),
    LetTyped X ws c → TablesPassL X ws letterCup tabC tabF passes tabTurns c → CapsReadC X ws letterCup c →
    CrossMask sm X ws passes c →
    WitHyps T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c vb tb y t σ σ' →
    ∃ v : ℕ × ℕ → Option ℕ, ∀ V : ℕ × ℕ → Option ℕ, (∀ x, o ≤ x.1 → x.1 < o + leafCount c → V x = v x) →
      WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ c vb tb o y t σ σ' V
  | .comp f g, ρ, vb, tb, o, σ, σ', htyp, hP, hC, hX, h => by
      obtain ⟨μ, -, hf, hg⟩ := witHyps_comp ρ f g vb tb y t σ σ' h
      obtain ⟨vf, Hf⟩ := exists_witFacts hsmD y t f ρ vb tb o σ μ htyp.1 hP.1 hC.1 hX.1 hf
      obtain ⟨vg, Hg⟩ := exists_witFacts hsmD y t g ρ _ _ (o + leafCount f) μ σ' htyp.2.1 hP.2 hC.2 hX.2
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
      obtain ⟨vf, Hf⟩ := exists_witFacts hsmD y t f _ vb tb o _ _ htyp.1 hP.1 hC.1 hX.1 hf
      obtain ⟨vg, Hg⟩ := exists_witFacts hsmD y t g ρ _ _ (o + leafCount f) _ _ htyp.2 hP.2 hC.2 hX.2 hg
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
      have hLF := leafFacts_cap (passes := passes) (tabTurns := tabTurns) ρ q vb tb y t σ hC hF
      obtain ⟨v, E⟩ := eqs_cap (σ' := σ') hsmD ρ q vb tb o y t σ hLF
      exact ⟨v, fun V hV => witFacts_of_eqs hc hLF trivial hA hX V (E V hV).1 (E V hV).2⟩

/-! ### At the root -/

/-- **A closed witnessed expression has masked positions at its letters.** -/
theorem witFacts_root (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c)
    (hC : CapsReadC X ws letterCup c) (hX : CrossMask sm X ws passes c) (hin : inLettersC X ws c = []) (ρ : H)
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
  obtain ⟨v, H⟩ := exists_witFacts hsmD y t c ρ 0 0 0 [] [] htyp hP hC hX hH
  exact ⟨v, H v fun _ _ _ => rfl⟩

/-- **The masked positions move along the steps of the chains.** -/
theorem witFacts_step {ρ : H} {c : CExpr R₀.signature} {y t : List (Fin d)} {V : ℕ × ℕ → Option ℕ}
    (h : WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ c 0 0 0 y t [] [] V) :
    ∀ st x x', StepJoins ws passes c st x x' →
      V x' = (V x).map (movesPerm (stepMoves T code act inProgram outP X ws ρ c y st)) := by
  intro st x x' hs
  obtain ⟨-, -, h3, h4, h5, -, -⟩ := h
  cases st with
  | band i k =>
      obtain ⟨Tl, Sr, hi, hx, hx'⟩ := hs
      exact h3 i Tl Sr hi k x x' hx hx'
  | cross o j =>
      obtain ⟨l, s, t', hm, hj, hp, rfl, rfl⟩ := hs
      rw [h4 o l s t' hm j hj hp]
      cases V (o, tableCont ws s (portWordAt ws s).length j) <;> rfl
  | read o =>
      obtain ⟨⟨a, hm⟩, rfl, rfl⟩ := hs
      rw [h5 o a (hm.imp id (leavesFrom_mem_of_freeSelects c 0 _))]
      cases V (o, 1) <;> rfl

/-- **The witnessed position at a letter reached by a chain** (Lemmas 14.46 and 14.47;
Lemma 14.37): for a closed expression typed by letters, whose tables pass their letters and carry their turn slots,
whose caps read their slots and whose tables pass their letters unsummed or summed alike, with summation invariant
under duals, every reading witnessed at the right lift `ρ` from a text tuple in range has masked positions at its
letters with the facts of `WitFacts`, and along every chain from the letter of a reader of a text variable read
unsummed the position at the end is the slot of the variable moved along the chain. -/
theorem witVal_chain (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c)
    (hC : CapsReadC X ws letterCup c) (hX : CrossMask sm X ws passes c) (hin : inLettersC X ws c = []) (ρ : H)
    (y t : List (Fin d)) (hy : ReadsRange c y) (ht : t.length = nTurns X ws letterCup c)
    (hw : PosWit T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [] []) :
    ∃ v : ℕ × ℕ → Option ℕ, WitFacts T sm code act inProgram outP X ws letterCup passes tabTurns ρ c 0 0 0 y t [] [] v ∧
      ∀ (x₀ x : ℕ × ℕ) (i : ℕ) (s : List (FlowStep × Bool)), (x₀, i) ∈ varLetters c 0 0 →
        TgtUnsummed sm X ws c 0 x₀ → LetterChainOK ws passes c x₀ s x →
        v x = some (chainTransport T code act inProgram outP X ws ρ c y s (slotVal y i)) := by
  obtain ⟨v, H⟩ := witFacts_root hsmD c htyp hP hC hX hin ρ y t hy ht hw
  exact ⟨v, H, fun x₀ x i s h0 hu hc => chain_some ρ c y v (witFacts_step H) s x₀ x _ hc (H.2.2.2.2.2.1 x₀ i h0 hu)⟩

/-- **The turn tuple of a witnessed reading along chains**: under the hypotheses of `witVal_chain`, with a family of
chains of the turn coordinates whose starts are read unsummed, the turn tuple is the turn tuple of the chains. -/
theorem flowTurnsC_eq_of_posWit (hsmD : ∀ a : Letter, sm (X.letterOf (dualLetter a)) = sm (X.letterOf a))
    (c : CExpr R₀.signature) (htyp : LetTyped X ws c) (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c)
    (hC : CapsReadC X ws letterCup c) (hX : CrossMask sm X ws passes c) (hin : inLettersC X ws c = []) (ρ : H)
    (Ch : ℕ → ℕ × List (FlowStep × Bool)) (hCh : ChainsOK X ws letterCup passes tabTurns c Ch)
    (hvar : ∀ x i, (x, i) ∈ varLetters c 0 0 → TgtUnsummed sm X ws c 0 x)
    (y t : List (Fin d)) (hy : ReadsRange c y) (ht : t.length = nTurns X ws letterCup c)
    (hw : PosWit T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [] []) :
    flowTurnsC T code act inProgram outP X ws letterCup ρ c Ch y = t := by
  obtain ⟨v, H⟩ := witFacts_root hsmD c htyp hP hC hX hin ρ y t hy ht hw
  exact flowTurnsC_eq_of_vals ρ c Ch hCh y t ht v (witFacts_step H)
    (fun _ _ x h0 => H.2.2.2.2.2.1 x _ h0 (hvar x _ h0)) H.2.2.2.2.2.2

end Witness

end SymPlGH.Paper.Section14Record
