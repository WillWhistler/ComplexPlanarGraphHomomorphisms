module

public import SymPlGH.Paper.Section14MovingNamesRecordWords
public import SymPlGH.Paper.Section14RecordPlusEntryValuesStart
public import SymPlGH.Paper.Section14RecordPlusEntryValuesLetterChains
public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterChains
public import SymPlGH.Paper.Section14RecordPlusEntryFlowTables
public import SymPlGH.Paper.Section14DecorationsDatum
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesPlus

/-!
# The transports of the chains of letters are free words at any root (Section 14.10, Lemma 14.55 (b); Lemmas 14.22,
14.37)

At a closed compressed expression `c` whose tables are crossings `Y a → a' Y` of words with letters of permutation one
(`TablesPassC`), every chain of letters of `c` (`LetterChainOK`, with the passes `plusPasses` of the tables) has one
free word `W`, fixed by the chain, such that at every text tuple `y` the transport of the chain follows the value of
`W` at the leaves of the root (`leafSlot`), from every typed letter of its start to every typed letter of its end
(`chainTransport_word`): a band follows the list of its pair, a word in the leaves of the root (`bandPair_word`), and
a crossing and a reader follow `1`. `plusChainTransport_word` is the statement at the lifted letters of `D⁺`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MovingNames

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (c : CExpr R₀.signature)

/-- **The tables of an expression are crossings `Y a → a' Y` of a word with letters of permutation one.** -/
def TablesPassC : Prop :=
  ∀ o l s t, (o, CExpr.table l s t) ∈ leavesFrom c 0 →
    ∃ (Y : Word) (a a' : Letter), portWordAt ws s = Y ++ [a] ∧ portWordAt ws t = a' :: Y ∧
      T.σ (X.letterOf a) = 1 ∧ T.σ (X.letterOf a') = 1

variable {T X ws c}

include hτ

/-- **One step of a chain of letters follows a fixed word in the leaves of the root**, from a typed letter of its
first letter to a typed letter of its second, of as many slots. -/
theorem stepFollows_word [RT.PrincipalReaders] (hpass : TablesPassC T X ws c)
    (hleafU : ∀ c' : CExpr R₀.signature, IsLeafC c' → (∀ k, c' ≠ .occ k) →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c' = some (E, ps) →
        wordPerm T.σ E.1 = wordPerm T.σ E.2.1)
    (hE : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ), CExpr.expandVars X ws c = some (E, ps))
    {st : FlowStep} {x z : ℕ × ℕ} (hs : StepJoins ws (plusPasses ws) c st x z) :
    ∃ W : FreeGroup ℕ, ∀ y : List (Fin d), ∃ a b : Fin RT.letters,
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x a ∧
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 z b ∧
      RT.slots (RT.letterSort a) = RT.slots (RT.letterSort b) ∧
      Follows (stepPerm T code act (inPC T X ws) (outPC T X ws) X ws 1 c y st true)
        (FreeGroup.lift (leafSlot T code X ws c τ y) W) a b := by
  have hin : ∀ s, inPC T X ws s = wordPerm T.σ (inLettersC X ws s) := fun _ => rfl
  have hout : ∀ s, outPC T X ws s = wordPerm T.σ (outLettersC X ws s) := fun _ => rfl
  cases st with
  | band i k =>
      obtain ⟨E₀, ps₀, hE₀⟩ := hE
      have htyp := letTyped_of_expandVars X ws c hE₀
      obtain ⟨Tl, Sr, hi, hx, hz⟩ := hs
      have hi' := hi
      rw [compPairs_eq_compInfo (outP := outPC T X ws) 1 c 0 0, List.getElem?_map] at hi'
      obtain ⟨e, he, hTS⟩ := Option.map_eq_some_iff.mp hi'
      simp only [Prod.mk.injEq] at hTS
      obtain ⟨rfl, rfl⟩ := hTS
      have hilt : i < (compInfo (outP := outPC T X ws) 1 c 0 0).length := (List.getElem?_eq_some_iff.mp he).1
      obtain ⟨V, hV⟩ := bandPair_word hτ code hleafU ⟨E₀, ps₀, hE₀⟩ hilt k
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
      refine ⟨V, fun y => ?_⟩
      have hfol := follows_stepPerm_band hτ code hin hout 1 c y i k he hty ha
      have hbp : bandPair hτ code (inProgram := inPC T X ws) (outP := outPC T X ws) (X := X) (ws := ws) 1 c y i k =
          srcPair hτ code (inPC T X ws) (outPC T X ws) X ws e.1 (permLift (inPC T X ws e.2.2.1) e.1) e.2.2.1
            (e.2.2.2.1 + nVars e.2.1) y k := by
        unfold bandPair
        rw [List.getD_eq_getElem?_getD, he]
        rfl
      refine ⟨T.lo (wordPerm T.σ ((outLettersC X ws e.2.1).take k) * permLift (outPC T X ws e.2.1) e.1) a,
        T.lo (movesEnd (wordPerm T.σ ((inLettersC X ws e.2.2.1).take k) * permLift (inPC T X ws e.2.2.1) e.1)
          (srcMovesL T code act (inPC T X ws) (outPC T X ws) X ws e.1 e.2.2.1 (e.2.2.2.1 + nVars e.2.1) y k)) a,
        ?_, ?_, slots_letterSort_lo hreaders _ _ a, ?_⟩
      · have hta : (outLettersC X ws e.2.1)[k]? = some a := by rw [hty]; exact ha
        refine LeafEntry.mono hsubf (leafEntry_tgt hout e.1 e.2.1 e.2.2.2.2 k hx ?_)
        rw [getElem?_word, hta]
        rfl
      · exact LeafEntry.mono hsubg (leafEntry_src code act hin e.1 e.2.2.1 _ (e.2.2.2.1 + nVars e.2.1) y k hz ha)
      · rw [← hV y, hbp]
        exact hfol
  | cross o j =>
      refine ⟨1, fun y => ?_⟩
      obtain ⟨l, s, t, hl, hj, hp, rfl, rfl⟩ := hs
      obtain ⟨Y, a, a', hsY, htY, ha, ha'⟩ := hpass o l s t hl
      obtain ⟨hj0, hcont⟩ := hp
      have hl' := hl
      rw [leavesFrom_eq_leafInfo (outP := outPC T X ws) 1 c 0] at hl'
      obtain ⟨e, he, he'⟩ := List.mem_map.mp hl'
      obtain ⟨o', ℓ', ρo⟩ := e
      simp only [Prod.mk.injEq] at he'
      obtain ⟨ho, hℓ⟩ := he'
      rw [ho, hℓ] at he
      have hlt : (portWordAt ws t).length = Y.length + 1 := by rw [htY]; simp
      have hls : (portWordAt ws s).length = Y.length + 1 := by rw [hsY]; simp
      have hlet : (portWordAt ws t)[j]? = (portWordAt ws s)[j - 1]? := by
        rw [htY, hsY, List.getElem?_append_left (by omega)]
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simp
      obtain ⟨b, b', hj', hb, hb', hsl, hf⟩ := follows_crossStep hτ code (plusPasses ws) (inProgram := inPC T X ws)
        (X := X) (js₀ := j - 1) (j₀ := j) 1 c y he
        (show j + 1 ≤ (portWordAt ws t).length by omega) (show j - 1 + 1 ≤ (portWordAt ws s).length by omega)
        (fun q hq => by
          have : q = 0 := by omega
          subst this
          simpa using hlet)
        (fun q hq => by
          have : q = 0 := by omega
          subst this
          simpa using hcont)
        (fun q hq => by
          have : q = 0 := by omega
          subst this
          exact ⟨hj0, hcont⟩) (q := 0) (by omega)
      simp only [Nat.add_zero] at hb hb' hf
      rw [hcont]
      refine ⟨b, b', hb, hb', hsl, ?_⟩
      have e := lift_cross_eq T.σ (Y.map X.letterOf) ha ha' j ρo
      have hv : liftPair hτ (wordPerm T.σ ((inLettersC X ws (.table l s t)).take (j - 1)) *
            permLift (inPC T X ws (.table l s t)) ρo)
          (wordPerm T.σ ((outLettersC X ws (.table l s t)).take j) * permLift (outPC T X ws (.table l s t)) ρo) = 1 := by
        change liftPair hτ (wordPerm T.σ (((portWordAt ws s).map X.letterOf).take (j - 1)) *
            permLift (wordPerm T.σ ((portWordAt ws s).map X.letterOf)) ρo)
          (wordPerm T.σ (((portWordAt ws t).map X.letterOf).take j) *
            permLift (wordPerm T.σ ((portWordAt ws t).map X.letterOf)) ρo) = 1
        rw [hsY, htY]
        simp only [List.map_append, List.map_cons, List.map_nil]
        rw [e]
        unfold liftPair
        rw [inv_mul_cancel]
        rfl
      rw [hv, map_one] at hf
      rw [map_one]
      exact hf
  | read o =>
      refine ⟨1, fun y => ?_⟩
      obtain ⟨hm, rfl, rfl⟩ := hs
      have gen : ∀ (ℓ : CExpr R₀.signature) (a : Fin R₀.letters), (o, ℓ) ∈ leavesFrom c 0 →
          inLettersC X ws ℓ = [a] → outLettersC X ws ℓ = [a] →
          ((runSrc ws ℓ o)[0]?).map Prod.fst = some (o, 0) → ((runTgt ws ℓ o)[0]?).map Prod.fst = some (o, 1) →
          ∃ a b : Fin RT.letters, LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 (o, 1) a ∧
            LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 (o, 0) b ∧
            RT.slots (RT.letterSort a) = RT.slots (RT.letterSort b) ∧
            Follows (stepPerm T code act (inPC T X ws) (outPC T X ws) X ws 1 c y (.read o) true)
              (FreeGroup.lift (leafSlot T code X ws c τ y) 1) a b := by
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
        refine ⟨_, _, ⟨_, he, 0, Or.inr ⟨htgt, hb⟩⟩, ⟨_, he, 0, Or.inl ⟨hsrc, hb'⟩⟩, rfl, ?_⟩
        simpa [stepPerm, stepMoves, movesPerm] using Follows.one (T.lo (wordPerm T.σ [] *
          permLift (outPC T X ws ℓ) ρo) a)
      obtain ⟨a, hl | hl⟩ := hm
      · exact gen (.read a) a hl rfl rfl (by simp [runSrc, lettersAt]) rfl
      · exact gen (.select [a]) a (mem_leavesFrom_of_freeSelects c 0 hl) rfl rfl (by simp [runSrc, lettersAt])
          (by simp [runTgt])

/-- **The transport of a chain of letters is a free word at the root** (Lemma 14.55 (b); Lemmas 14.22, 14.37): for a
chain of letters of `c` from `x₀` to `x₁` there is one free word `W` such that at every text tuple `y` the transport of
the chain follows the value of `W` at the leaves of the root, from every typed letter of `x₀` to every typed letter of
`x₁`. -/
theorem chainTransport_word [RT.PrincipalReaders]
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b) (hpass : TablesPassC T X ws c)
    (hleafU : ∀ c' : CExpr R₀.signature, IsLeafC c' → (∀ k, c' ≠ .occ k) →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c' = some (E, ps) →
        wordPerm T.σ E.1 = wordPerm T.σ E.2.1)
    (hE : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ), CExpr.expandVars X ws c = some (E, ps)) :
    ∀ (s : List (FlowStep × Bool)) (x₀ x₁ : ℕ × ℕ), LetterChainOK ws (plusPasses ws) c x₀ s x₁ →
      ∃ W : FreeGroup ℕ, ∀ (y : List (Fin d)) (a a' : Fin RT.letters),
        LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x₀ a →
        LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x₁ a' →
        Follows (chainTransport T code act (inPC T X ws) (outPC T X ws) X ws 1 c y s)
          (FreeGroup.lift (leafSlot T code X ws c τ y) W) a a' := by
  have hsort := fun {x : ℕ × ℕ} {a a' : Fin RT.letters} (h : LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x a)
      (h' : LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x a') =>
    leafEntry_sort (fun _ => rfl) (fun _ => rfl) hσ hdualL hds 1 c 0 h h'
  intro s
  induction s with
  | nil =>
      intro x₀ x₁ h
      have e : x₀ = x₁ := h
      subst e
      refine ⟨1, fun y a a' ha ha' => ?_⟩
      rw [map_one]
      exact (Follows.one a).congr_sort rfl (hsort ha ha')
  | cons st rest ih =>
      intro x₀ x₁ h
      obtain ⟨st, dir⟩ := st
      cases dir with
      | true =>
          obtain ⟨z, hz, hr⟩ := h
          obtain ⟨Ws, hWs⟩ := stepFollows_word hτ code hpass hleafU hE hz
          obtain ⟨Wr, hWr⟩ := ih z x₁ hr
          refine ⟨Wr * Ws, fun y a a' ha ha' => ?_⟩
          obtain ⟨a₁, b, ha₁, hb, -, hf⟩ := hWs y
          have h1 := hf.congr_sort (hsort ha₁ ha) rfl
          have h2 := hWr y b a' hb ha'
          simp only [chainTransport, map_mul]
          exact h1.mul h2
      | false =>
          obtain ⟨z, hz, hr⟩ := h
          obtain ⟨Ws, hWs⟩ := stepFollows_word hτ code hpass hleafU hE hz
          obtain ⟨Wr, hWr⟩ := ih z x₁ hr
          refine ⟨Wr * Ws⁻¹, fun y a a' ha ha' => ?_⟩
          obtain ⟨a₁, b, ha₁, hb, hsl, hf⟩ := hWs y
          have h1 := (hf.inv hsl).congr_sort (hsort hb ha) rfl
          have h2 := hWr y a₁ a' ha₁ ha'
          have hst : stepPerm T code act (inPC T X ws) (outPC T X ws) X ws 1 c y st false =
              (stepPerm T code act (inPC T X ws) (outPC T X ws) X ws 1 c y st true)⁻¹ := by
            simp [stepPerm]
          simp only [chainTransport, map_mul, map_inv, hst]
          exact h1.mul h2

end Generic

section Plus

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)

/-- **The transport of a chain of letters of an expression of `D⁺` is a free word at its root** (Lemma 14.55 (b);
Lemmas 14.22, 14.37): `chainTransport_word` at the lifted letters of the expansion, its twists `plusTau` and its
action `plusAct`. -/
theorem plusChainTransport_word {d : ℕ} (code : (plusTDatum X R ex).Perms ↪ Fin d) {ws : WordProgram}
    {c : CExpr (plusRD X R ex).signature} (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X R ex) ws c)
    (hleafU : ∀ c' : CExpr (plusRD X R ex).signature, IsLeafC c' → (∀ k, c' ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ},
        CExpr.expandVars (plusX X R ex) ws c' = some (E, ps) → wordPerm (𝐓𝐋𝐔).σ E.1 = wordPerm (𝐓𝐋𝐔).σ E.2.1)
    (hE : ∃ (E : Σ u v, OExpr (plusRD X R ex).signature u v) (ps : List ℕ),
      CExpr.expandVars (plusX X R ex) ws c = some (E, ps)) :
    ∀ (s : List (FlowStep × Bool)) (x₀ x₁ : ℕ × ℕ), LetterChainOK ws (plusPasses ws) c x₀ s x₁ →
      ∃ W : FreeGroup ℕ, ∀ (y : List (Fin d)) (a a' : Fin (plusTDatum X R ex).letters),
        LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c 0
          x₀ a →
        LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c 0
          x₁ a' →
        Follows (chainTransport (𝐓𝐋𝐔) code (plusAct X R ex) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
            (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c y s)
          (FreeGroup.lift (leafSlot (𝐓𝐋𝐔) code (plusX X R ex) ws c (plusTau X R ex) y) W) a a' :=
  chainTransport_word (plusSlotTwist X R ex) code (fun x => plusLifts_mate X R ex x)
    (fun l x => plusLifts_dual X R ex l x) (plusTDatum_sort_dual X R ex) hpass hleafU hE

end Plus

end SymPlGH.Paper.MovingNames
