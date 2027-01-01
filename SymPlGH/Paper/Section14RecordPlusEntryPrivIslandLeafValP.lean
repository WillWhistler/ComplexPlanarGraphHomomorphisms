module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandLeafChainP
public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsStepP

/-!
# The value of the chain of a letter of a leaf as a program (Section 14.10, Lemma 14.47; Lemma 14.37)

The value of the chain of the letter `k` of a leaf (`chainStepsVal` of `islLeafChain`) is read off the leaves of the
expression with their regions: the change of lift of its crossing (`crossStepC`, `crossStepC_eq`) and the values of its
two bands (`bandValC`); so it is the product `leafChainValC` of these (`leafChainValC_eq`). Read off the leaves with
their regions and the context of the word program, it is a program (`leafChainValP`, `leafChainValP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC getDP getDP_run isNatProgram isNatProgram_run)
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB ifProgram ifProgram_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run inProgram inProgram_run entProgram entProgram_run wordLens)

section Vals

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

local notation "VV" => RT.Perms ⋊[actHom hτ.act hτ.mul] H

/-- **The change of lift of the crossing of the letter `j` of the leaf `o`**, read off the leaves with their regions:
at a table leaf from the source letter that the letter continues; `1` elsewhere. -/
def crossStepC (lv : List (LeafE H VV)) (o j : ℕ) : VV :=
  match leafOfNum hτ lv o with
  | some (ts, ρ) =>
      match ts with
      | (2, _, s, _) :: _ => crossValC hτ X ws ts ρ (tableCont ws s (portWordAt ws s).length j) j
      | _ => 1
  | none => 1

/-- **The change of lift of a crossing is read off the leaves.** -/
theorem crossStepC_eq (c : CExpr R₀.signature) (y : List (Fin d)) (o j : ℕ) :
    crossStepC hτ X ws (emitT hτ code (inPC T X ws) (outPC T X ws) y 1 0 0 none 1 0 c) o j =
      chainStepPair T hτ code X ws c y (some (FlowStep.cross o j), true) := by
  simp only [crossStepC, chainStepPair, leafAtX, ite_true]
  rw [leafOfNum_emitT]
  cases hf : (leafInfo (outP := outPC T X ws) 1 c 0).find? (fun e => e.1 == o) with
  | none => rfl
  | some e =>
      obtain ⟨o', ℓ, ρ⟩ := e
      have hnb := not_binary_of_mem_leafInfo (outPC T X ws) 1 c 0 _ (List.mem_of_find?_eq_some hf)
      simp only [Option.map_some]
      cases ℓ with
      | table l s t =>
          rw [show ((CExpr.table l s t : CExpr R₀.signature).tokens) = [(2, l, s, t)] from rfl]
          simp only
          rw [show ([(2, l, s, t)] : List CToken) = (CExpr.table l s t : CExpr R₀.signature).tokens from rfl,
            crossValC_leaf hτ X ws _ hnb.1 hnb.2]
      | comp f g => exact absurd rfl (hnb.1 f g)
      | tensor f g => exact absurd rfl (hnb.2 f g)
      | _ => rfl

/-- **The value of the chain of a letter of a leaf from its data**, read off the leaves with their regions: the
change of lift of its crossing, then the band to the source letter of the leaf, then the band from the letter of the
reader of the decoder. -/
def leafChainValC (lv lv₀ : List (LeafE H VV)) (nc o k : ℕ) (dt : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) : VV :=
  crossStepC hτ X ws lv o k * bandValC hτ ws lv lv₀ nc dt.2.2.1 dt.2.2.2 * bandValC hτ ws lv lv₀ nc dt.2.1.1 dt.2.1.2

/-- **The value of the chain of a letter of a leaf is read off the leaves.** -/
theorem leafChainValC_eq (c : CExpr R₀.signature) (y : List (Fin d)) (o k : ℕ) (dt : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) :
    leafChainValC hτ X ws (emitT hτ code (inPC T X ws) (outPC T X ws) y 1 0 0 none 1 0 c)
        (emitT hτ code (inPC T X ws) (outPC T X ws) (y.drop (nVars c)) 1 0 0 none 1 0 c) (nComps c) o k dt =
      chainStepsVal T hτ code X ws c y [(some (FlowStep.band dt.2.1.1 dt.2.1.2), true),
        (some (FlowStep.band dt.2.2.1 dt.2.2.2), true), (some (FlowStep.cross o k), true)] := by
  unfold leafChainValC
  rw [crossStepC_eq hτ code X ws c y o k, bandValC_eq hτ X ws code y c, bandValC_eq hτ X ws code y c]
  simp only [chainStepsVal, chainStepPair, bandPair, ite_true, one_mul]

end Vals

/-! ## The program -/

section Prog

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act R₀.readerCount hreaders τ) (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

local notation "VV" => RT.Perms ⋊[actHom hτ.act hτ.mul] H

/-- The context of the value of a chain: the leaves with their regions, the number of composites, the lengths of the
words, and the context of the word program. -/
abbrev VCtx (H V : Type) := BCtx H V × PCtxV H

/-- The encoding of the context of the value of a chain. -/
abbrev vctxB (H V : Type) [Fintype H] [Fintype V] : BitEncoding (VCtx H V) := prodBitEncoding (bctxB H V) (ppCtxB H)

/-- The input of the value of the chain of a letter of a leaf: the leaf, the letter and the data, in the context. -/
abbrev LVIn (H V : Type) := ((ℕ × ℕ) × (ℕ × (ℕ × ℕ) × (ℕ × ℕ))) × VCtx H V

/-- The encoding of the input. -/
abbrev lvInB (H V : Type) [Fintype H] [Fintype V] : BitEncoding (LVIn H V) :=
  prodBitEncoding (prodBitEncoding NNB LDB) (vctxB H V)

/-- The product of two values, as a program. -/
def mulVP {J V : Type} [Group V] [Fintype V] {eJ : BitEncoding J} (a b : Program J V eJ (valB V)) :
    Program J V eJ (valB V) :=
  (ofFiniteDomain (prodBitEncoding (valB V) (valB V)) (valB V) fun z => z.1 * z.2).comp (a.fanout b)

@[simp] theorem mulVP_run {J V : Type} [Group V] [Fintype V] {eJ : BitEncoding J} (a b : Program J V eJ (valB V))
    (j : J) : (mulVP a b).run j = a.run j * b.run j := by
  simp [mulVP]

/-- **The change of lift of the crossing of a letter of a leaf** (`crossStepC`), as a program on the leaf, the letter
and the context. -/
def crossStepP {J : Type} {eJ : BitEncoding J} (o j : Program J ℕ eJ NB)
    (cx : Program J (VCtx H VV) eJ (vctxB H VV)) : Program J VV eJ (valB VV) :=
  let lv : Program J (List (LeafE H VV)) eJ _ := (projectFirst _ _).comp ((projectFirst _ _).comp ((projectFirst _ _).comp cx))
  let pc : Program J (PCtxV H) eJ (ppCtxB H) := (projectSecond _ _).comp cx
  let le : Program (LeafE H VV × J) (LeafE H VV) _ (leB H VV) := entProgram _
  let ts : Program (LeafE H VV × J) (List CToken) _ TB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp le)))
  let ρ : Program (LeafE H VV × J) H _ (liftBits H) := (projectFirst _ _).comp ((projectSecond _ _).comp le)
  let t := getDP (natProgram 0) ts noTokV
  let s : Program (LeafE H VV × J) (ℕ × Bool) _ PB :=
    (projectFirst PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp t))
  let wsq : Program (LeafE H VV × J) WordProgram _ programBits := (projectFirst _ _).comp (inProgram pc)
  let lens : Program (LeafE H VV × J) (List ℕ) _ LNB := (projectFirst _ _).comp ((projectSecond _ _).comp (inProgram pc))
  let js := tableContCP wsq lens s (getDP ((projectFirst NB BB).comp s) lens 0) (inProgram j)
  optCase (findP lv (eqNatV ((projectFirst NB _).comp le) (inProgram o)) (0, 1, none, 1, []))
    (0, 1, none, 1, [])
    (ifProgram (isNatProgram ((projectFirst NB _).comp t) 2)
      ((crossValP hτ X letterP letter_run).comp (((ts.fanout ρ).fanout (js.fanout (inProgram j))).fanout (inProgram pc)))
      (constant _ (valB VV) 1))
    (constant _ (valB VV) 1)

theorem crossStepP_run {J : Type} {eJ : BitEncoding J} (o j : Program J ℕ eJ NB)
    (cx : Program J (VCtx H VV) eJ (vctxB H VV)) (z : J) (ws : WordProgram)
    (hpc : (cx.run z).2 = (ws, (wordLens ws, wordPermTable T X ws))) :
    (crossStepP hτ X letterP letter_run o j cx).run z = crossStepC hτ X ws (cx.run z).1.1.1 (o.run z) (j.run z) := by
  unfold crossStepP crossStepC leafOfNum
  simp only [optCase_run, findP_run, eqNatV_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run,
    inProgram_run]
  have hf : ∀ l : List (LeafE H VV), (l.find? fun le => le.1 == o.run z) = l.find? fun le => decide (le.1 = o.run z) :=
    fun l => by congr 1
  rw [hf]
  split
  next le heq =>
    erw [heq]
    obtain ⟨o', ρ, b, acc, ts⟩ := le
    simp only [Option.map_some, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
      getDP_run, natProgram_run, entProgram_run]
    cases ts with
    | nil => simp [constant_run, noTokV]
    | cons t rest =>
        obtain ⟨tg, l, s, u⟩ := t
        by_cases h2 : tg = 2
        · subst h2
          simp only [List.getD_cons_zero, decide_true, ↓reduceIte, Program.fanout_run, inProgram_run, tableContCP_run,
            Program.comp_run, projectFirst_run, projectSecond_run, getDP_run, hpc]
          erw [crossValP_run]
          rw [tableCont_eq, lenPortV]
          rfl
        · simp [h2, constant_run]
  next heq =>
    erw [heq]
    simp [constant_run]

/-- **The value of the chain of a letter of a leaf from its data** (`leafChainValC`), as a program. -/
def leafChainValP : Program (LVIn H VV) VV (lvInB H VV) (valB VV) :=
  let cx : Program (LVIn H VV) (VCtx H VV) _ (vctxB H VV) := projectSecond _ _
  let o : Program (LVIn H VV) ℕ _ NB := (projectFirst NB NB).comp ((projectFirst NNB LDB).comp (projectFirst _ _))
  let k : Program (LVIn H VV) ℕ _ NB := (projectSecond NB NB).comp ((projectFirst NNB LDB).comp (projectFirst _ _))
  let dt : Program (LVIn H VV) (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) _ LDB := (projectSecond NNB LDB).comp (projectFirst _ _)
  let b₂ : Program (LVIn H VV) (ℕ × ℕ) _ NNB := (projectFirst NNB NNB).comp ((projectSecond NB _).comp dt)
  let b₁ : Program (LVIn H VV) (ℕ × ℕ) _ NNB := (projectSecond NNB NNB).comp ((projectSecond NB _).comp dt)
  let bc : Program (LVIn H VV) (BCtx H VV) _ (bctxB H VV) := (projectFirst _ _).comp cx
  mulVP (mulVP (crossStepP hτ X letterP letter_run o k cx) ((bandValP (R₀ := R₀)).comp (b₁.fanout bc)))
    ((bandValP (R₀ := R₀)).comp (b₂.fanout bc))

theorem leafChainValP_run (ws : WordProgram) (o k : ℕ) (dt : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) (lv lv₀ : List (LeafE H VV))
    (nc : ℕ) :
    (leafChainValP hτ X letterP letter_run).run (((o, k), dt),
        (((lv, lv₀), (nc, wordLens ws)), (ws, (wordLens ws, wordPermTable T X ws)))) =
      leafChainValC hτ X ws lv lv₀ nc o k dt := by
  unfold leafChainValP leafChainValC
  rw [mulVP_run, mulVP_run, crossStepP_run hτ X letterP letter_run _ _ _ _ ws rfl]
  obtain ⟨v, ⟨i₂, k₂⟩, ⟨i₁, k₁⟩⟩ := dt
  simp [bandValP_run (R₀ := R₀), bandValC, selRegionL_eq hτ ws]

end Prog

end SymPlGH.Paper.Section14Record
