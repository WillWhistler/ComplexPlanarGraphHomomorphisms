module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesBlocks
public import SymPlGH.Paper.Section14RecordPlusEntryValuesDefs
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansLetters
public import SymPlGH.Paper.Section14RecordPlusRunsTaggedTransfer

/-!
# The value of a step of a ribbon of `D⁺` joins its blocks (Section 14.10, Lemma 14.47; Lemma 14.37)

At two adjacent occurrences `B`, `B'` of a flattened node `X` of `D⁺` (`Record.occStepData`), every letter of `B` is
joined to the letter of `B'` at its place by a chain of letters whose transport follows the list of the value of the
step (`Record.stepVal`): at a band the pair of the band (`pairChainOK_band`), at a crossing the change of lift of the
first letter (`pairChainOK_cross`, the crossing continuing the block as one shift, `crossStep_shift`), inverted when
the step is taken backwards (`blockChainOK_stepVal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)

/-- The leaf found at an index is a leaf of the expression with its right lift. -/
theorem mem_of_leafAt {ws : WordProgram} {c : CExpr P.R.signature} {o : ℕ} {ℓ : CExpr P.R.signature} {ρo : G}
    (h : leafAt TL ws c o = some (ℓ, ρo)) : (o, ℓ, ρo) ∈ leafInfo (outP := outPC TL P.X ws) 1 c 0 := by
  unfold leafAt at h
  obtain ⟨e, he, he2⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some he
  have hp := List.find?_some he
  simp only [beq_iff_eq] at hp
  obtain ⟨e1, e2⟩ := e
  simp only at hp he2
  rw [← hp, ← he2]
  exact hm

/-- The leaf at an index is found. -/
theorem leafAt_of_mem {ws : WordProgram} {c : CExpr P.R.signature} {o : ℕ} {ℓ : CExpr P.R.signature} {ρo : G}
    (h : (o, ℓ, ρo) ∈ leafInfo (outP := outPC TL P.X ws) 1 c 0) : leafAt TL ws c o = some (ℓ, ρo) := by
  unfold leafAt
  cases hf : (leafInfo (outP := outPC TL P.X ws) 1 c 0).find? (fun e => e.1 == o) with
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

/-- **The change of lift of a crossing from the block `B₁` at its source to the block `B₂` at its target**, at the
first letter. -/
def crossVal (r : Record) (X o : ℕ) (B₁ B₂ : OccBlock) : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  match leafAt TL (Record.tws Cat K r) (Record.plusD Cat K r) o with
  | some (ℓ, ρ) =>
      liftPair hτ (wordPerm TL.σ ((inLettersC P.X (Record.tws Cat K r) ℓ).take
          (blockLetter (Record.tws Cat K r) X B₁ 0).2) * permLift (inPC TL P.X (Record.tws Cat K r) ℓ) ρ)
        (wordPerm TL.σ ((outLettersC P.X (Record.tws Cat K r) ℓ).take
          ((blockLetter (Record.tws Cat K r) X B₂ 0).2 - (inLettersC P.X (Record.tws Cat K r) ℓ).length)) *
          permLift (outPC TL P.X (Record.tws Cat K r) ℓ) ρ)
  | none => 1

theorem stepVal_band (r : Record) (y : List (Fin d)) {X : ℕ} {B B' : OccBlock} {i k : ℕ} {fwd : Bool}
    (hsd : Record.occStepData Cat K r X B B' = some (.band i k fwd)) :
    Record.stepVal Cat K TL hτ code r y X B B' =
      if fwd then bandPair hτ code (inProgram := inPC TL P.X (Record.tws Cat K r))
        (outP := outPC TL P.X (Record.tws Cat K r)) (X := P.X) (ws := Record.tws Cat K r) 1
        (Record.plusD Cat K r) y i k
      else (bandPair hτ code (inProgram := inPC TL P.X (Record.tws Cat K r))
        (outP := outPC TL P.X (Record.tws Cat K r)) (X := P.X) (ws := Record.tws Cat K r) 1
        (Record.plusD Cat K r) y i k)⁻¹ := by
  simp only [Record.stepVal, hsd]
  rfl

theorem stepVal_cross (r : Record) (y : List (Fin d)) {X : ℕ} {B B' : OccBlock} {o : ℕ} {fwd : Bool}
    (hsd : Record.occStepData Cat K r X B B' = some (.cross o fwd)) :
    Record.stepVal Cat K TL hτ code r y X B B' =
      if fwd then crossVal Cat K TL hτ r X o B B' else (crossVal Cat K TL hτ r X o B' B)⁻¹ := by
  simp only [Record.stepVal, hsd, crossVal]
  cases fwd <;> split <;> rename_i heq <;> simp [heq]

/-- **A crossing joins its two blocks with the change of lift of the first letter.** -/
theorem blockChainOK_cross [RT.PrincipalReaders] (htr : Cat.TransColour) (r : Record) (hcov : r.Covered Cat K)
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧ passes l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    {X : ℕ} (hX : X < Cat.n0 r.program) {B₁ B₂ : OccBlock}
    (hB₁ : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B₁)
    (hB₂ : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B₂) (y : List (Fin d)) {o : ℕ}
    (h : CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B₁ B₂) :
    BlockChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y X B₁ B₂
      (listHom hτ.act hτ.mul (crossVal Cat K TL hτ r X o B₁ B₂)) := by
  obtain ⟨l, s, t, hl, js₀, j₀, rv, h0, hj, hjs, hlet, hpos⟩ := crossStep_shift Cat K htr r hcov hX hB₁ hB₂ h
  obtain ⟨l₂, s₂, t₂, hl₂, hall₂⟩ := hpass hX hB₁ hB₂ h
  obtain ⟨l', s', t', hl', hb1, -, -, -, hall⟩ := h
  have hee := leavesFrom_eq_of_fst hl hl' rfl
  simp only [Prod.mk.injEq, CExpr.table.injEq, true_and] at hee
  obtain ⟨rfl, rfl, rfl⟩ := hee
  have hee₂ := leavesFrom_eq_of_fst hl hl₂ rfl
  simp only [Prod.mk.injEq, CExpr.table.injEq, true_and] at hee₂
  obtain ⟨rfl, rfl, rfl⟩ := hee₂
  have hflen : Record.flen Cat K r X = ((Record.tws Cat K r).word X).length := rfl
  rw [hflen] at hj hjs hlet hpos
  set ws := Record.tws Cat K r with hws
  set c := Record.plusD Cat K r with hc
  set L := (ws.word X).length with hL
  have hlD : (o, CExpr.table l s t) ∈ leavesFrom c 0 := by
    have := table_plusD Cat K r htr hcov hX hB₁ (l := l) (s := s) (t := t) (by rw [hb1]; exact hl)
    rwa [hb1] at this
  intro p hp
  have hqp : ∀ q < L, ∃ p < L, (if rv then L - 1 - p else p) = q := fun q hq =>
    ⟨if rv then L - 1 - q else q, by split <;> omega, by split <;> omega⟩
  have hcont : ∀ q < L, tableCont ws s (portWordAt ws s).length (j₀ + q) = js₀ + q := by
    intro q hq
    obtain ⟨p', hp', rfl⟩ := hqp q hq
    obtain ⟨j, -, hj1, hj2⟩ := hall p' hp'
    obtain ⟨h1, h2⟩ := hpos p' hp'
    rw [h1] at hj1
    rw [h2] at hj2
    simp only [Prod.mk.injEq, true_and] at hj1 hj2
    have hjj : j = j₀ + (if rv then L - 1 - p' else p') := by omega
    rw [← hjj, ← hj2]
  have hpass' : ∀ q < L, passes l s t (j₀ + q) := by
    intro q hq
    obtain ⟨p', hp', rfl⟩ := hqp q hq
    obtain ⟨j, -, hjp, hj1, -⟩ := hall₂ p' hp'
    obtain ⟨h1, -⟩ := hpos p' hp'
    rw [h1] at hj1
    simp only [Prod.mk.injEq, true_and] at hj1
    have hjj : j = j₀ + (if rv then L - 1 - p' else p') := by omega
    rw [← hjj]
    exact hjp
  rw [leavesFrom_eq_leafInfo (outP := outPC TL P.X ws) 1 c 0] at hlD
  obtain ⟨e, he, he'⟩ := List.mem_map.mp hlD
  obtain ⟨o', ℓ', ρo⟩ := e
  simp only [Prod.mk.injEq] at he'
  obtain ⟨ho, hℓ⟩ := he'
  rw [ho, hℓ] at he
  have hla := leafAt_of_mem TL he
  have hq0 : (if rv then L - 1 - 0 else 0) < L := by split <;> omega
  have hval : crossVal Cat K TL hτ r X o B₁ B₂ =
      liftPair hτ (wordPerm TL.σ ((inLettersC P.X ws (.table l s t)).take js₀) *
          permLift (inPC TL P.X ws (.table l s t)) ρo)
        (wordPerm TL.σ ((outLettersC P.X ws (.table l s t)).take j₀) * permLift (outPC TL P.X ws (.table l s t)) ρo) := by
    unfold crossVal
    rw [hla]
    simp only
    obtain ⟨h1, h2⟩ := hpos 0 (by omega)
    rw [h1, h2]
    rw [show inLettersC P.X (Record.tws Cat K r) (.table l s t) = (portWordAt ws s).map P.X.letterOf from rfl,
      show outLettersC P.X (Record.tws Cat K r) (.table l s t) = (portWordAt ws t).map P.X.letterOf from rfl,
      List.length_map, Nat.add_assoc, Nat.add_sub_cancel_left]
    exact liftPair_shift hτ ((portWordAt ws s).map P.X.letterOf) ((portWordAt ws t).map P.X.letterOf) _ _ j₀ js₀
      (if rv then L - 1 - 0 else 0)
      (fun q hq => by
        rw [List.getElem?_map, List.getElem?_map, hlet q (by split at hq <;> omega)])
  rw [hval]
  obtain ⟨h1, h2⟩ := hpos p hp
  rw [h1, h2, Nat.add_assoc]
  exact pairChainOK_cross code act passes hτ 1 c y he hj hjs hlet hcont hpass' (by split <;> omega)

/-- **The value of a step of a ribbon joins its two blocks** (Lemma 14.47): at two occurrences `B`, `B'` of a
flattened node `X` of `D⁺` found adjacent (`Record.occStepData`), every letter of `B` is joined to the letter of `B'`
at its place by a chain whose transport follows the list of `Record.stepVal`. -/
theorem blockChainOK_stepVal [RT.PrincipalReaders] (htr : Cat.TransColour) (r : Record) (hcov : r.Covered Cat K)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧ passes l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    {X : ℕ} (hX : X < Cat.n0 r.program) {B B' : OccBlock}
    (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B)
    (hB' : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B') (y : List (Fin d)) {sd : StepData}
    (hsd : Record.occStepData Cat K r X B B' = some sd) :
    BlockChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y X B B'
      (listHom hτ.act hτ.mul (Record.stepVal Cat K TL hτ code r y X B B')) := by
  have hin : ∀ s, inPC TL P.X (Record.tws Cat K r) s = wordPerm TL.σ (inLettersC P.X (Record.tws Cat K r) s) :=
    fun _ => rfl
  have hout : ∀ s, outPC TL P.X (Record.tws Cat K r) s = wordPerm TL.σ (outLettersC P.X (Record.tws Cat K r) s) :=
    fun _ => rfl
  have hsound := stepData_sound (Record.tws Cat K r) hB hB' hsd
  rcases sd with ⟨i, k, fwd⟩ | ⟨o, fwd⟩
  · rw [stepVal_band Cat K TL hτ code r y hsd]
    cases fwd
    · simp only [Bool.false_eq_true, ite_false, map_inv]
      exact BlockChainOK.symm code act passes (fun p hp => pairChainOK_band code act passes hτ hin hout 1 _ htyp y
        (bandStep_plusD Cat K r htr hcov hX hB' hB hsound) hp)
    · simp only [ite_true]
      exact fun p hp => pairChainOK_band code act passes hτ hin hout 1 _ htyp y
        (bandStep_plusD Cat K r htr hcov hX hB hB' hsound) hp
  · rw [stepVal_cross Cat K TL hτ code r y hsd]
    cases fwd
    · simp only [Bool.false_eq_true, ite_false, map_inv]
      exact BlockChainOK.symm code act passes
        (blockChainOK_cross Cat K TL hτ code passes htr r hcov hpass hX hB' hB y hsound)
    · simp only [ite_true]
      exact blockChainOK_cross Cat K TL hτ code passes htr r hcov hpass hX hB hB' y hsound

end SymPlGH.Paper.Section14Record
