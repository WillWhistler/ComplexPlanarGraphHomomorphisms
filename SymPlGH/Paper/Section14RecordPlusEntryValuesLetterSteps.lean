module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesSorts
public import SymPlGH.Paper.Section14RecordPlusEntryValuesSteps

/-!
# The letters of a block along one step of a chain (Section 14.10, Lemma 14.47; Lemma 14.37)

Along a band of a chain of occurrences of a node, every letter of the block crosses the band at its own
place, and its move follows the list of the pair of the band at the place of the first letter, from a typed letter of
the letter at the first block to a typed letter of the letter at the second (`follows_bandStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ} (code : RT.Perms ↪ Fin d)
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}

/-- **A typed expression is typed at its composites.** -/
theorem letTyped_compInfo : ∀ (ρ : H) (c : CExpr R₀.signature) (vb o : ℕ), LetTyped X ws c →
    ∀ e ∈ compInfo (outP := outP) ρ c vb o, outLettersC X ws e.2.1 = inLettersC X ws e.2.2.1
  | ρ, .comp f g, vb, o, h, e, he => by
      simp only [compInfo, List.mem_cons, List.mem_append] at he
      rcases he with rfl | he | he
      · exact h.2.2
      · exact letTyped_compInfo ρ f vb o h.1 e he
      · exact letTyped_compInfo ρ g _ _ h.2.1 e he
  | ρ, .tensor f g, vb, o, h, e, he => by
      simp only [compInfo, List.mem_append] at he
      rcases he with he | he
      · exact letTyped_compInfo _ f vb o h.1 e he
      · exact letTyped_compInfo ρ g _ _ h.2 e he
  | _, .occ _, _, _, _, e, he => by simp [compInfo] at he
  | _, .read _, _, _, _, e, he => by simp [compInfo] at he
  | _, .select _, _, _, _, e, he => by simp [compInfo] at he
  | _, .identity _, _, _, _, e, he => by simp [compInfo] at he
  | _, .cup _, _, _, _, e, he => by simp [compInfo] at he
  | _, .cap _, _, _, _, e, he => by simp [compInfo] at he
  | _, .table _ _ _, _, _, _, e, he => by simp [compInfo] at he

/-- **The pair of the band at the place `k` of the composite `i`** of an expression read at the right lift `ρ`. -/
def bandPair (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) (i k : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] H :=
  let e := (compInfo (outP := outP) ρ c 0 0).getD i (1, c, c, 0, 0)
  srcPair hτ code inProgram outP X ws e.1 (permLift (inProgram e.2.2.1) e.1) e.2.2.1 (e.2.2.2.1 + nVars e.2.1) y k

/-- **Every letter of a block crossing a band follows the pair of the band** (Lemma 14.47): along a band of a
chain of occurrences of the node `Q`, from `B` to `B'` at the composite `i`, the letter `p` crosses at a place `k'`,
and the move of that step follows the list of the pair of the band at the place `k` of the letter `0`, from a typed
letter of the letter of `B` to a typed letter of the letter of `B'`. -/
theorem follows_bandStep [RT.PrincipalReaders] (hin : ∀ s, inProgram s = wordPerm T.σ (inLettersC X ws s))
    (hout : ∀ s, outP s = wordPerm T.σ (outLettersC X ws s)) (ρ : H) (c : CExpr R₀.signature)
    (htyp : LetTyped X ws c) (y : List (Fin d)) {Q i k : ℕ} {B B' : OccBlock}
    (hs : ∃ Tl Sr, (compPairs ws c 0)[i]? = some (Tl, Sr) ∧
      Tl[k]? = some (blockLetter ws Q B 0) ∧ Sr[k]? = some (blockLetter ws Q B' 0) ∧
      ∀ p < (ws.word Q).length, ∃ kp : ℕ, Tl[kp]? = some (blockLetter ws Q B p) ∧ Sr[kp]? = some (blockLetter ws Q B' p))
    {p : ℕ} (hp : p < (ws.word Q).length) :
    ∃ k' a a', (∃ Tl Sr, (compPairs ws c 0)[i]? = some (Tl, Sr) ∧ Tl[k']? = some (blockLetter ws Q B p) ∧
        Sr[k']? = some (blockLetter ws Q B' p)) ∧
      LeafEntry T inProgram outP X ws ρ c 0 (blockLetter ws Q B p) a ∧
      LeafEntry T inProgram outP X ws ρ c 0 (blockLetter ws Q B' p) a' ∧
      RT.slots (RT.letterSort a) = RT.slots (RT.letterSort a') ∧
      Follows (stepPerm T code act inProgram outP X ws ρ c y (.band i k') true)
        (listHom hτ.act hτ.mul (bandPair hτ code (inProgram := inProgram) (outP := outP) (X := X) (ws := ws) ρ c y i k)) a a' := by
  obtain ⟨Tl, Sr, hi, hk0, hk0', hall⟩ := hs
  obtain ⟨k', hk', hk''⟩ := hall p hp
  rw [compPairs_eq_compInfo (outP := outP) ρ c 0 0, List.getElem?_map] at hi
  obtain ⟨e, he, hTS⟩ := Option.map_eq_some_iff.mp hi
  simp only [Prod.mk.injEq] at hTS
  obtain ⟨rfl, rfl⟩ := hTS
  have hem : e ∈ compInfo (outP := outP) ρ c 0 0 := List.mem_of_getElem? he
  have hty := letTyped_compInfo ρ c 0 0 htyp e hem
  obtain ⟨hsubf, hsubg⟩ := leafInfo_arms_sub ρ c 0 0 e hem
  rw [List.getElem?_map] at hk0' hk'' hk0 hk'
  have hlen := length_runSrc_inL (X := X) (ws := ws) e.2.2.1 (e.2.2.2.2 + leafCount e.2.1)
  have hkl : k < inLen ws e.2.2.1 := by
    rw [← length_inLettersC X ws, ← hlen]
    obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.mp hk0'
    exact (List.getElem?_eq_some_iff.mp hq).1
  have hkl' : k' < inLen ws e.2.2.1 := by
    rw [← length_inLettersC X ws, ← hlen]
    obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.mp hk''
    exact (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨a, ha⟩ : ∃ a, (inLettersC X ws e.2.2.1)[k']? = some a :=
    ⟨_, List.getElem?_eq_getElem (by rw [length_inLettersC]; exact hkl')⟩
  have hleaf : ((runSrc ws e.2.2.1 (e.2.2.2.2 + leafCount e.2.1))[k]?).map (fun p => p.1.1) =
      ((runSrc ws e.2.2.1 (e.2.2.2.2 + leafCount e.2.1))[k']?).map (fun p => p.1.1) := by
    have h1 : ((runSrc ws e.2.2.1 (e.2.2.2.2 + leafCount e.2.1))[k]?).map (fun p => p.1.1) =
        some (blockLetter ws Q B' 0).1 := by
      obtain ⟨q, hq, hq'⟩ := Option.map_eq_some_iff.mp hk0'
      rw [hq, Option.map_some, hq']
    have h2 : ((runSrc ws e.2.2.1 (e.2.2.2.2 + leafCount e.2.1))[k']?).map (fun p => p.1.1) =
        some (blockLetter ws Q B' p).1 := by
      obtain ⟨q, hq, hq'⟩ := Option.map_eq_some_iff.mp hk''
      rw [hq, Option.map_some, hq']
    rw [h1, h2]
    rfl
  have hfol := follows_stepPerm_band_block hτ code hin hout ρ c y i k k' he hty ha hkl hkl' hleaf
  have hbp : bandPair hτ code (inProgram := inProgram) (outP := outP) (X := X) (ws := ws) ρ c y i k =
      srcPair hτ code inProgram outP X ws e.1 (permLift (inProgram e.2.2.1) e.1) e.2.2.1 (e.2.2.2.1 + nVars e.2.1) y k := by
    unfold bandPair
    rw [List.getD_eq_getElem?_getD, he]
    rfl
  refine ⟨k', _, _, ⟨_, _, by rw [compPairs_eq_compInfo (outP := outP) ρ c 0 0, List.getElem?_map, he]; rfl,
    by rw [List.getElem?_map]; exact hk', by rw [List.getElem?_map]; exact hk''⟩, ?_, ?_,
    slots_letterSort_lo hreaders _ _ a, hbp ▸ hfol⟩
  · have hta : (outLettersC X ws e.2.1)[k']? = some a := by rw [hty]; exact ha
    refine LeafEntry.mono hsubf (leafEntry_tgt hout e.1 e.2.1 e.2.2.2.2 k' hk' ?_)
    rw [getElem?_word, hta]
    rfl
  · exact LeafEntry.mono hsubg (leafEntry_src code act hin e.1 e.2.2.1 _ (e.2.2.2.1 + nVars e.2.1) y k' hk'' ha)

/-- **Every letter of a block passed by a crossing follows one change of lift** (Lemma 14.47): at a table leaf
`o` read at its right lift `ρo`, whose target letters `j₀ + q` continue its source letters `js₀ + q` (`q < L`), with the
same letters, the letter at the place `q` crosses by `cross o (j₀ + q)`, and the move (none) follows the list of the
change of lift of the first letter, from its typed letter at the source to its typed letter at the target. -/
theorem follows_crossStep [RT.PrincipalReaders] (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (ρ : H)
    (c : CExpr R₀.signature) (y : List (Fin d)) {o l : ℕ} {s t : ℕ × Bool} {ρo : H}
    (hleaf : (o, CExpr.table l s t, ρo) ∈ leafInfo (outP := outP) ρ c 0) {L js₀ j₀ : ℕ}
    (hj : j₀ + L ≤ (portWordAt ws t).length) (hjs : js₀ + L ≤ (portWordAt ws s).length)
    (hlet : ∀ q < L, (portWordAt ws t)[j₀ + q]? = (portWordAt ws s)[js₀ + q]?)
    (hcont : ∀ q < L, tableCont ws s (portWordAt ws s).length (j₀ + q) = js₀ + q)
    (hpass : ∀ q < L, passes l s t (j₀ + q)) {q : ℕ} (hq : q < L) :
    ∃ a a', StepJoins ws passes c (.cross o (j₀ + q)) (o, js₀ + q) (o, (portWordAt ws s).length + (j₀ + q)) ∧
      LeafEntry T inProgram outP X ws ρ c 0 (o, js₀ + q) a ∧
      LeafEntry T inProgram outP X ws ρ c 0 (o, (portWordAt ws s).length + (j₀ + q)) a' ∧
      RT.slots (RT.letterSort a) = RT.slots (RT.letterSort a') ∧
      Follows (stepPerm T code act inProgram outP X ws ρ c y (.cross o (j₀ + q)) true)
        (listHom hτ.act hτ.mul (liftPair hτ
          (wordPerm T.σ ((inLettersC X ws (.table l s t)).take js₀) * permLift (inProgram (.table l s t)) ρo)
          (wordPerm T.σ ((outLettersC X ws (.table l s t)).take j₀) * permLift (outP (.table l s t)) ρo))) a a' := by
  have hin' : inLettersC X ws (.table l s t) = (portWordAt ws s).map X.letterOf := rfl
  have hout' : outLettersC X ws (.table l s t) = (portWordAt ws t).map X.letterOf := rfl
  obtain ⟨b, hb⟩ : ∃ b, ((portWordAt ws s).map X.letterOf)[js₀ + q]? = some b :=
    ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  have hb' : ((portWordAt ws t).map X.letterOf)[j₀ + q]? = some b := by
    rw [List.getElem?_map, hlet q hq, ← List.getElem?_map]; exact hb
  have hmem : (o, CExpr.table l s t) ∈ leavesFrom c 0 := by
    rw [leavesFrom_eq_leafInfo (outP := outP) ρ c 0]
    exact List.mem_map.mpr ⟨_, hleaf, rfl⟩
  have hshift := liftPair_shift hτ ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf)
    (permLift (inProgram (.table l s t)) ρo) (permLift (outP (.table l s t)) ρo) j₀ js₀ q (fun q' hq' => by
      rw [List.getElem?_map, List.getElem?_map, hlet q' (by omega)])
  refine ⟨T.lo (wordPerm T.σ (((portWordAt ws s).map X.letterOf).take (js₀ + q)) * permLift (inProgram (.table l s t)) ρo) b,
    T.lo (wordPerm T.σ (((portWordAt ws t).map X.letterOf).take (j₀ + q)) * permLift (outP (.table l s t)) ρo) b,
    ⟨l, s, t, hmem, by omega, hpass q hq, by rw [hcont q hq], rfl⟩,
    ⟨_, hleaf, js₀ + q, Or.inl ⟨?_, ?_⟩⟩, ⟨_, hleaf, j₀ + q, Or.inr ⟨?_, ?_⟩⟩,
    slots_letterSort_lo hreaders _ _ b, ?_⟩
  · simp only [runSrc, lettersAt, List.getElem?_map, List.getElem?_range (show js₀ + q < (portWordAt ws s).length by
      omega), Option.map_some]
  · rw [getElem?_word, hin', hb]; rfl
  · simp only [runTgt, List.getElem?_map, List.getElem?_range (show j₀ + q < (portWordAt ws t).length by omega),
      Option.map_some]
  · rw [getElem?_word, hout', hb']; rfl
  · rw [stepPerm_cross, hin', hout', ← hshift]
    exact follows_liftPair hτ _ _ b

end SymPlGH.Paper.Section14Record
