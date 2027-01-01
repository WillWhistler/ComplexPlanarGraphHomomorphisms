module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesStart
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShare

/-!
# The value of a chain of letters with share steps (Section 14.10, Lemma 14.47; Lemma 14.37)

A chain of letters with share steps of an expression (`LetterChainS`) is valued step by step (`chainStepPair`): a band
by its pair, a crossing of a table by the change of lift of its letter from the source letter it continues to its
target letter, a reader and a share step by `1`; inverted backwards. The product of these values (`chainStepsVal`,
the first step applied first) follows the transport of the chain (`pairChainS_steps`): when the crossings pass letters
of equal letters, and a share step joins letters of typed letters of one sort, every chain from a letter with a typed
letter joins its two ends with that value. The expression and its word program are arbitrary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- The leaf `o` of an expression with its right lift at the right lift `1`. -/
def leafAtX (c : CExpr R₀.signature) (o : ℕ) : Option (CExpr R₀.signature × H) :=
  ((leafInfo (outP := outPC T X ws) 1 c 0).find? fun e => e.1 == o).map Prod.snd

theorem leafAtX_of_mem {c : CExpr R₀.signature} {o : ℕ} {ℓ : CExpr R₀.signature} {ρo : H}
    (h : (o, ℓ, ρo) ∈ leafInfo (outP := outPC T X ws) 1 c 0) : leafAtX T X ws c o = some (ℓ, ρo) := by
  unfold leafAtX
  cases hf : (leafInfo (outP := outPC T X ws) 1 c 0).find? (fun e => e.1 == o) with
  | none =>
      exfalso
      have := List.find?_eq_none.mp hf _ h
      simp at this
  | some e =>
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [beq_iff_eq] at hp
      have := leafInfo_unique 1 c 0 e (o, ℓ, ρo) hm h hp
      rw [this]
      rfl

/-- **The value of one step of a chain of letters with share steps** at the text tuple `y`: at a band its pair, at a
crossing of a table the change of lift of its letter `j` from the source letter that it continues, inverted
backwards; at a reader and at a share step `1`. -/
def chainStepPair (c : CExpr R₀.signature) (y : List (Fin d)) :
    Option FlowStep × Bool → RT.Perms ⋊[actHom hτ.act hτ.mul] H
  | (some (.band i k), dir) =>
      let v := bandPair hτ code (inProgram := inPC T X ws) (outP := outPC T X ws) (X := X) (ws := ws) 1 c y i k
      if dir then v else v⁻¹
  | (some (.cross o j), dir) =>
      match leafAtX T X ws c o with
      | some (.table l s t, ρ) =>
          let v := liftPair hτ (wordPerm T.σ ((inLettersC X ws (.table l s t)).take
              (tableCont ws s (portWordAt ws s).length j)) * permLift (inPC T X ws (.table l s t)) ρ)
            (wordPerm T.σ ((outLettersC X ws (.table l s t)).take j) * permLift (outPC T X ws (.table l s t)) ρ)
          if dir then v else v⁻¹
      | _ => 1
  | (some (.read _), _) => 1
  | (none, _) => 1

/-- **The value of a chain of letters with share steps**: the product of the values of its steps, the first applied
first. -/
def chainStepsVal (c : CExpr R₀.signature) (y : List (Fin d)) :
    List (Option FlowStep × Bool) → RT.Perms ⋊[actHom hτ.act hτ.mul] H
  | [] => 1
  | st :: rest => chainStepsVal c y rest * chainStepPair T hτ code X ws c y st

theorem chainStepPair_false (c : CExpr R₀.signature) (y : List (Fin d)) (st : Option FlowStep) :
    chainStepPair T hτ code X ws c y (st, false) = (chainStepPair T hτ code X ws c y (st, true))⁻¹ := by
  rcases st with _ | ⟨i, k⟩ | ⟨o, j⟩ | o
  · simp [chainStepPair]
  · simp [chainStepPair]
  · simp only [chainStepPair]
    split <;> simp
  · simp [chainStepPair]

variable (sm : Fin R₀.letters → Bool)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **A chain of letters with share steps from `x` to `x'` whose transport follows `Φ`**, from a typed letter of `x`
to a typed letter of `x'` of as many slots. -/
def PairChainS (c : CExpr R₀.signature) (y : List (Fin d)) (x x' : ℕ × ℕ)
    (Φ : Equiv.Perm (Σ s, Fin (RT.slots s))) : Prop :=
  ∃ s : List (Option FlowStep × Bool), LetterChainS sm X ws letterCup passes tabTurns c x s x' ∧ ∃ a a',
    LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x a ∧ LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x' a' ∧
    RT.slots (RT.letterSort a) = RT.slots (RT.letterSort a') ∧
    Follows (chainTransportS T code act (inPC T X ws) (outPC T X ws) X ws 1 c y s) Φ a a'

variable {T code X ws sm letterCup passes tabTurns}

theorem PairChainS.of_pairChainOK {c : CExpr R₀.signature} {y : List (Fin d)} {x x' : ℕ × ℕ}
    {Φ : Equiv.Perm (Σ s, Fin (RT.slots s))}
    (h : PairChainOK T code act (inPC T X ws) (outPC T X ws) X ws passes 1 c y x x' Φ) :
    PairChainS T code (act := act) X ws sm letterCup passes tabTurns c y x x' Φ := by
  obtain ⟨s, hs, a, a', ha, ha', hsl, hf⟩ := h
  refine ⟨embedSteps s, letterChainS_embed sm X ws letterCup passes tabTurns c s x x' hs, a, a', ha, ha', hsl, ?_⟩
  rw [chainTransportS_embed]
  exact hf

theorem PairChainS.trans
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b) {c : CExpr R₀.signature} {y : List (Fin d)}
    {x x' x'' : ℕ × ℕ} {Φ Ψ : Equiv.Perm (Σ s, Fin (RT.slots s))}
    (h : PairChainS T code (act := act) X ws sm letterCup passes tabTurns c y x x' Φ)
    (h' : PairChainS T code (act := act) X ws sm letterCup passes tabTurns c y x' x'' Ψ) :
    PairChainS T code (act := act) X ws sm letterCup passes tabTurns c y x x'' (Ψ * Φ) := by
  obtain ⟨s, hs, a, b, ha, hb, hsl, hf⟩ := h
  obtain ⟨s', hs', b', a', hb', ha', hsl', hf'⟩ := h'
  have hbb := leafEntry_sort (fun _ => rfl) (fun _ => rfl) hσ hdualL hds 1 c 0 hb hb'
  refine ⟨s ++ s', letterChainS_append sm X ws letterCup passes tabTurns c s s' x x' x'' hs hs', a, a', ha, ha', ?_, ?_⟩
  · rw [hsl, hbb, hsl']
  · rw [chainTransportS_append]
    exact hf.mul (hf'.congr_sort hbb.symm rfl)

theorem PairChainS.symm_one {c : CExpr R₀.signature} {y : List (Fin d)} {x x' : ℕ × ℕ}
    {Φ : Equiv.Perm (Σ s, Fin (RT.slots s))}
    (h : PairChainOK T code act (inPC T X ws) (outPC T X ws) X ws passes 1 c y x x' Φ) :
    PairChainS T code (act := act) X ws sm letterCup passes tabTurns c y x' x Φ⁻¹ :=
  PairChainS.of_pairChainOK h.symm

/-- **A band step of one letter joins its two letters with the pair of the band.** -/
theorem pairChainOK_bandX [RT.PrincipalReaders] (c : CExpr R₀.signature) (htyp : LetTyped X ws c)
    (y : List (Fin d)) {i k : ℕ} {x z : ℕ × ℕ} (hs : StepJoins ws passes c (.band i k) x z) :
    PairChainOK T code act (inPC T X ws) (outPC T X ws) X ws passes 1 c y x z
      (listHom hτ.act hτ.mul (bandPair hτ code (inProgram := inPC T X ws) (outP := outPC T X ws) (X := X) (ws := ws) 1 c y
        i k)) := by
  have hin : ∀ s, inPC T X ws s = wordPerm T.σ (inLettersC X ws s) := fun _ => rfl
  have hout : ∀ s, outPC T X ws s = wordPerm T.σ (outLettersC X ws s) := fun _ => rfl
  obtain ⟨Tl, Sr, hi, hx, hz⟩ := hs
  have hi' := hi
  rw [compPairs_eq_compInfo (outP := outPC T X ws) 1 c 0 0, List.getElem?_map] at hi'
  obtain ⟨e, he, hTS⟩ := Option.map_eq_some_iff.mp hi'
  simp only [Prod.mk.injEq] at hTS
  obtain ⟨rfl, rfl⟩ := hTS
  have hem : e ∈ compInfo (outP := outPC T X ws) 1 c 0 0 := List.mem_of_getElem? he
  have hty := letTyped_compInfo 1 c 0 0 htyp e hem
  obtain ⟨hsubf, hsubg⟩ := leafInfo_arms_sub 1 c 0 0 e hem
  rw [List.getElem?_map] at hx hz
  have hlen := length_runSrc_inL (X := X) (ws := ws) e.2.2.1 (e.2.2.2.2 + leafCount e.2.1)
  have hkl : k < inLen ws e.2.2.1 := by
    rw [← length_inLettersC X ws, ← hlen]
    obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.mp hz
    exact (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨a, ha⟩ : ∃ a, (inLettersC X ws e.2.2.1)[k]? = some a :=
    ⟨_, List.getElem?_eq_getElem (by rw [length_inLettersC]; exact hkl)⟩
  have hfol := follows_stepPerm_band hτ code hin hout 1 c y i k he hty ha
  have hbp : bandPair hτ code (inProgram := inPC T X ws) (outP := outPC T X ws) (X := X) (ws := ws) 1 c y i k =
      srcPair hτ code (inPC T X ws) (outPC T X ws) X ws e.1 (permLift (inPC T X ws e.2.2.1) e.1) e.2.2.1
        (e.2.2.2.1 + nVars e.2.1) y k := by
    unfold bandPair
    rw [List.getD_eq_getElem?_getD, he]
    rfl
  refine ⟨[(.band i k, true)], ⟨z, ⟨_, _, hi, by rw [List.getElem?_map]; exact hx,
    by rw [List.getElem?_map]; exact hz⟩, rfl⟩,
    T.lo (wordPerm T.σ ((outLettersC X ws e.2.1).take k) * permLift (outPC T X ws e.2.1) e.1) a,
    T.lo (movesEnd (wordPerm T.σ ((inLettersC X ws e.2.2.1).take k) * permLift (inPC T X ws e.2.2.1) e.1)
      (srcMovesL T code act (inPC T X ws) (outPC T X ws) X ws e.1 e.2.2.1 (e.2.2.2.1 + nVars e.2.1) y k)) a,
    ?_, ?_, slots_letterSort_lo hreaders _ _ a, ?_⟩
  · have hta : (outLettersC X ws e.2.1)[k]? = some a := by rw [hty]; exact ha
    refine LeafEntry.mono hsubf (leafEntry_tgt hout e.1 e.2.1 e.2.2.2.2 k hx ?_)
    rw [getElem?_word, hta]
    rfl
  · exact LeafEntry.mono hsubg (leafEntry_src code act hin e.1 e.2.2.1 _ (e.2.2.2.1 + nVars e.2.1) y k hz ha)
  · rw [chainTransport_single, hbp]
    exact hfol

/-- **A reader step of one letter joins its two letters with `1`**: at a reader or at a free selection of one letter. -/
theorem pairChainOK_readX (c : CExpr R₀.signature) (y : List (Fin d)) {o : ℕ} {x z : ℕ × ℕ}
    (hs : StepJoins ws passes c (.read o) x z) :
    PairChainOK T code act (inPC T X ws) (outPC T X ws) X ws passes 1 c y x z 1 := by
  obtain ⟨hm, rfl, rfl⟩ := hs
  have hsj : StepJoins ws passes c (.read o) (o, 1) (o, 0) := ⟨hm, rfl, rfl⟩
  have gen : ∀ (ℓ : CExpr R₀.signature) (a : Fin R₀.letters), (o, ℓ) ∈ leavesFrom c 0 →
      inLettersC X ws ℓ = [a] → outLettersC X ws ℓ = [a] →
      ((runSrc ws ℓ o)[0]?).map Prod.fst = some (o, 0) → ((runTgt ws ℓ o)[0]?).map Prod.fst = some (o, 1) →
      PairChainOK T code act (inPC T X ws) (outPC T X ws) X ws passes 1 c y (o, 1) (o, 0) 1 := by
    intro ℓ a hl hinl houtl hsrc htgt
    have hl' := hl
    rw [leavesFrom_eq_leafInfo (outP := outPC T X ws) 1 c 0] at hl'
    obtain ⟨e, he, he'⟩ := List.mem_map.mp hl'
    obtain ⟨o', ℓ', ρo⟩ := e
    simp only [Prod.mk.injEq] at he'
    obtain ⟨ho, hℓ⟩ := he'
    rw [ho, hℓ] at he
    have hio : inPC T X ws ℓ = outPC T X ws ℓ := by
      show wordPerm T.σ (inLettersC X ws ℓ) = wordPerm T.σ (outLettersC X ws ℓ)
      rw [hinl, houtl]
    have hb : (T.word (outLettersC X ws ℓ) (permLift (outPC T X ws ℓ) ρo))[0]? =
        some (T.lo (wordPerm T.σ [] * permLift (outPC T X ws ℓ) ρo) a) := by
      rw [getElem?_word, houtl]
      rfl
    have hb' : (T.word (inLettersC X ws ℓ) (permLift (inPC T X ws ℓ) ρo))[0]? =
        some (T.lo (wordPerm T.σ [] * permLift (outPC T X ws ℓ) ρo) a) := by
      rw [getElem?_word, hinl, hio]
      rfl
    refine ⟨[(.read o, true)], ⟨(o, 0), hsj, rfl⟩, _, _, ⟨_, he, 0, Or.inr ⟨htgt, hb⟩⟩,
      ⟨_, he, 0, Or.inl ⟨hsrc, hb'⟩⟩, rfl, ?_⟩
    simpa [chainTransport, stepPerm, stepMoves, movesPerm] using Follows.one (T.lo (wordPerm T.σ [] *
      permLift (outPC T X ws ℓ) ρo) a)
  obtain ⟨a, hl | hl⟩ := hm
  · exact gen (.read a) a hl rfl rfl (by simp [runSrc, lettersAt]) rfl
  · exact gen (.select [a]) a (mem_leavesFrom_of_freeSelects c 0 hl) rfl rfl (by simp [runSrc, lettersAt])
      (by simp [runTgt])

/-- **A crossing step of one letter joins its two letters with the change of lift of the letter**, when the crossing
passes a letter equal to the source letter that it continues. -/
theorem pairChainOK_crossX [RT.PrincipalReaders] (c : CExpr R₀.signature) (y : List (Fin d))
    (hcross : ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length → passes l s t j →
      tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        (portWordAt ws t)[j]? = (portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]?)
    {o j : ℕ} {x z : ℕ × ℕ} (hs : StepJoins ws passes c (.cross o j) x z) :
    PairChainOK T code act (inPC T X ws) (outPC T X ws) X ws passes 1 c y x z
      (listHom hτ.act hτ.mul (chainStepPair T hτ code X ws c y (some (.cross o j), true))) := by
  obtain ⟨l, s, t, hl, hj, hp, rfl, rfl⟩ := hs
  have hl' := hl
  rw [leavesFrom_eq_leafInfo (outP := outPC T X ws) 1 c 0] at hl'
  obtain ⟨e, he, he'⟩ := List.mem_map.mp hl'
  obtain ⟨o', ℓ', ρo⟩ := e
  simp only [Prod.mk.injEq] at he'
  obtain ⟨ho, hℓ⟩ := he'
  rw [ho, hℓ] at he
  have hla := leafAtX_of_mem T X ws he
  obtain ⟨hlt, hlet⟩ := hcross o l s t j hl hj hp
  have h := pairChainOK_cross code act passes hτ (inProgram := inPC T X ws) (X := X)
    (js₀ := tableCont ws s (portWordAt ws s).length j) (j₀ := j) 1 c y he
    (show j + 1 ≤ (portWordAt ws t).length by omega) (show _ + 1 ≤ _ by omega)
    (fun q hq => by
      have : q = 0 := by omega
      subst this
      simpa using hlet)
    (fun q hq => by have : q = 0 := by omega
                    subst this; simp)
    (fun q hq => by have : q = 0 := by omega
                    subst this; simpa using hp) (q := 0) (by omega)
  rw [Nat.add_zero, Nat.add_zero] at h
  simp only [chainStepPair, hla, ite_true]
  exact h

/-- **A share step joins its two letters with `1`**, when the typed letters of the two letters have one sort. -/
theorem pairChainS_share {c : CExpr R₀.signature} (y : List (Fin d))
    (hshare : ∀ x x', ShareJoins sm X ws letterCup tabTurns c x x' → ∀ a,
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x a →
        ∃ a', LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x' a' ∧ RT.letterSort a' = RT.letterSort a)
    {x z : ℕ × ℕ} (hs : ShareJoins sm X ws letterCup tabTurns c x z) (b : Bool) {a : Fin RT.letters}
    (ha : LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x a) :
    PairChainS T code (act := act) X ws sm letterCup passes tabTurns c y x z 1 := by
  obtain ⟨a', ha', hsa⟩ := hshare x z hs a ha
  refine ⟨[(none, b)], ⟨z, hs, rfl⟩, a, a', ha, ha', by rw [hsa], ?_⟩
  have h1 : chainTransportS T code act (inPC T X ws) (outPC T X ws) X ws 1 c y [(none, b)] = 1 := rfl
  rw [h1]
  exact (Follows.one a).congr_sort rfl hsa.symm

/-- **The value of a chain of letters with share steps follows its transport** (Lemma 14.47): a chain of
letters with share steps from a letter with a typed letter joins its two ends with the value `chainStepsVal` of its
steps, when the crossings pass equal letters and the share steps join letters of typed letters of one sort. -/
theorem pairChainS_steps [RT.PrincipalReaders] (c : CExpr R₀.signature) (htyp : LetTyped X ws c)
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hcross : ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length → passes l s t j →
      tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        (portWordAt ws t)[j]? = (portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]?)
    (hshare : ∀ x x', ShareJoins sm X ws letterCup tabTurns c x x' → ∀ a,
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x a →
        ∃ a', LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x' a' ∧ RT.letterSort a' = RT.letterSort a)
    (y : List (Fin d)) :
    ∀ (steps : List (Option FlowStep × Bool)) (x x' : ℕ × ℕ),
      LetterChainS sm X ws letterCup passes tabTurns c x steps x' →
      (∃ a, LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x a) →
      PairChainS T code (act := act) X ws sm letterCup passes tabTurns c y x x'
        (listHom hτ.act hτ.mul (chainStepsVal T hτ code X ws c y steps)) := by
  have hone : ∀ (st : FlowStep) (x z : ℕ × ℕ), StepJoins ws passes c st x z →
      PairChainOK T code act (inPC T X ws) (outPC T X ws) X ws passes 1 c y x z
        (listHom hτ.act hτ.mul (chainStepPair T hτ code X ws c y (some st, true))) := by
    intro st x z hs
    cases st with
    | band i k =>
        have := pairChainOK_bandX hτ (code := code) (passes := passes) c htyp y hs
        simpa [chainStepPair] using this
    | cross o j => exact pairChainOK_crossX hτ c y hcross hs
    | read o =>
        have := pairChainOK_readX (act := act) (code := code) (T := T) (X := X) (ws := ws) (passes := passes) c y hs
        simpa [chainStepPair] using this
  intro steps
  induction steps with
  | nil =>
      intro x x' h ha
      have e : x = x' := h
      subst e
      obtain ⟨a, ha⟩ := ha
      exact ⟨[], rfl, a, a, ha, ha, rfl, by simpa [chainStepsVal, chainTransportS] using Follows.one a⟩
  | cons st rest ih =>
      intro x x' h ha
      obtain ⟨st, dir⟩ := st
      cases st with
      | none =>
          obtain ⟨z, hz, hr⟩ := h
          obtain ⟨a, ha⟩ := ha
          have h1 := pairChainS_share (code := code) (act := act) (passes := passes) y hshare hz dir ha
          have h1c := h1
          obtain ⟨-, -, -, a', -, ha', -, -⟩ := h1c
          have h2 := ih z x' hr ⟨a', ha'⟩
          have := h1.trans hσ hdualL hds h2
          simpa [chainStepsVal, chainStepPair] using this
      | some st =>
          cases dir with
          | true =>
              obtain ⟨z, hz, hr⟩ := h
              have h1 := PairChainS.of_pairChainOK (sm := sm) (letterCup := letterCup) (tabTurns := tabTurns)
                (hone st x z hz)
              have h1c := h1
              obtain ⟨-, -, -, a', -, ha', -, -⟩ := h1c
              have h2 := ih z x' hr ⟨a', ha'⟩
              have := h1.trans hσ hdualL hds h2
              simp only [chainStepsVal, map_mul]
              exact this
          | false =>
              obtain ⟨z, hz, hr⟩ := h
              have h1 := PairChainS.symm_one (sm := sm) (letterCup := letterCup) (tabTurns := tabTurns)
                (hone st z x hz)
              have h1c := h1
              obtain ⟨-, -, -, a', -, ha', -, -⟩ := h1c
              have h2 := ih z x' hr ⟨a', ha'⟩
              have := h1.trans hσ hdualL hds h2
              simp only [chainStepsVal, map_mul, chainStepPair_false, map_inv]
              exact this

end SymPlGH.Paper.Section14Record
