module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreTopLabels
public import SymPlGH.Evaluation.Odd.Record.StripLeftLiftP

/-!
# The label of the top label of a word subdivision read off its key, as a program

Lemma 14.36 (the decoration clause: the fibre `{τ = k}` of the top label of the
second arm), Lemma 14.36, in the labelled frame of Lemma 13.25.

The labels of the top labels follow the labels of the readings and the descriptors read inside the blocks
(`withTops`). The place of the top label of a word subdivision is that of the first descriptor of the top labels with
its root token and its right lift (`topPosTR`, `topPosTR_spec`), and the label there is the label of the descriptor
whenever the labels of the top labels depend only on the token and the lift (`withTops_labelsLab_tok`). The program
`unionLabProgram` returns this place read off a key, the root token found at the offset of the key (`unionLabProgram_run`,
`unionLabP_strip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open EvenProg (SubAt rootAt)

/-! ## The place of a top label at a token and a lift -/

section Place

variable {H : Type} [DecidableEq H]

/-- **The place of the top label at the token `t` and the right lift `ρ`**: the first descriptor with them. -/
def topPosTR (l : List (ℕ × ℕ × H)) (t : ℕ) (ρ : H) : ℕ :=
  (l.map fun d => if d.2.1 = t ∧ d.2.2 = ρ then 1 else 0).idxOf 1

/-- **At the place of a listed descriptor lies a descriptor with its token and its lift.** -/
theorem topPosTR_spec {l : List (ℕ × ℕ × H)} {p t : ℕ} {ρ : H} (hd : (p, t, ρ) ∈ l) :
    ∃ h : topPosTR l t ρ < l.length, l[topPosTR l t ρ].2.1 = t ∧ l[topPosTR l t ρ].2.2 = ρ := by
  have hmem : 1 ∈ l.map fun d => if d.2.1 = t ∧ d.2.2 = ρ then 1 else 0 :=
    List.mem_map.mpr ⟨_, hd, by simp⟩
  have hlt : topPosTR l t ρ < (l.map fun d => if d.2.1 = t ∧ d.2.2 = ρ then 1 else 0).length :=
    List.idxOf_lt_length_of_mem hmem
  have hg : (l.map fun d => if d.2.1 = t ∧ d.2.2 = ρ then 1 else 0)[topPosTR l t ρ] = 1 :=
    List.getElem_idxOf hlt
  rw [List.getElem_map] at hg
  rw [List.length_map] at hlt
  refine ⟨hlt, ?_⟩
  split_ifs at hg with hc
  exact hc

end Place

/-! ## The label at the place of a top label -/

section TopLabels

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ} {Δ Θ : Type}
  {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ} {H : Type} [DecidableEq H] {eH : BitEncoding (ℕ × ℕ × H)}

end TopLabels

/-! ## The program -/

section Program

variable {H : Type} [Group H] [Fintype H] [DecidableEq H] {E A G Ctx : Type} {eE : BitEncoding E}
  {eA : BitEncoding A} {bits : BitEncoding Ctx} (eG : BitEncoding G)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (kindP offAtP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (ctxP : Program E Ctx eE bits)
  (BaseP : Program Ctx ℕ bits NB) (tP : Program Ctx (List (ℕ × ℕ × H)) bits (listBitEncoding (topDescBits H)))

/-- **The label of the top label of the word subdivision of a key, as a program**: the base of the labels of the top
labels and the place of the descriptor at the root token at the offset of the key and its right lift. -/
def unionLabProgram : Program ((ℕ × H × G × ℕ) × E) ℕ (prodBitEncoding (stripSiteBits eG) eE) NB :=
  let J := prodBitEncoding (stripSiteBits (H := H) eG) eE
  let eP : Program ((ℕ × H × G × ℕ) × E) E J eE := projectSecond _ _
  let oP : Program ((ℕ × H × G × ℕ) × E) ℕ J NB := (projectFirst _ _).comp (projectFirst _ _)
  let ρP : Program ((ℕ × H × G × ℕ) × E) H J (liftBits H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
  let tokP : Program ((ℕ × H × G × ℕ) × E) ℕ J NB :=
    SymPlGH.Record.Direct.CoreProg.idxOfProgram (EvenProg.addP oP (constant _ NB 1))
      ((stripOffsProgram toksP kindP offAtP).comp eP)
  let D := prodBitEncoding (topDescBits H) J
  let dP : Program ((ℕ × ℕ × H) × ((ℕ × H × G × ℕ) × E)) (ℕ × ℕ × H) D (topDescBits H) := projectFirst _ _
  let xP : Program ((ℕ × ℕ × H) × ((ℕ × H × G × ℕ) × E)) ((ℕ × H × G × ℕ) × E) D J := projectSecond _ _
  let testP : Program ((ℕ × ℕ × H) × ((ℕ × H × G × ℕ) × E)) Bool D BB :=
    (ofFiniteDomain (prodBitEncoding (liftBits H) (liftBits H)) BB fun u : H × H => decide (u.1 = u.2)).comp
      (((projectSecond _ _).comp ((projectSecond _ _).comp dP)).fanout (ρP.comp xP))
  let bodyP : Program ((ℕ × ℕ × H) × ((ℕ × H × G × ℕ) × E)) ℕ D NB :=
    ifProgram (EvenProg.andBP (equal.comp (((projectFirst _ _).comp ((projectSecond _ _).comp dP)).fanout (tokP.comp xP)))
        testP)
      (constant _ NB 1) (constant _ NB 0)
  EvenProg.addP (BaseP.comp (ctxP.comp eP))
    (SymPlGH.Record.Direct.CoreProg.idxOfProgram (constant _ NB 1)
      (SymPlGH.Record.Direct.CoreProg.mapWithProgram (tP.comp (ctxP.comp eP)) bodyP))

omit [Group H] in
/-- **The program of the label reads the place of the top label at the root token at the offset of the key and its
right lift.** -/
theorem unionLabProgram_run (s : ℕ × H × G × ℕ) (e : E) :
    (unionLabProgram eG toksP kindP offAtP ctxP BaseP tP).run (s, e) =
      BaseP.run (ctxP.run e) + topPosTR (tP.run (ctxP.run e)) (stripRootOf (toksP.run e).length
        (fun t => kindP.run (e, t)) (fun t => offAtP.run (e, t)) s.1) s.2.1 := by
  simp only [unionLabProgram, EvenProg.addP_run, Program.comp_run, SymPlGH.Record.Direct.CoreProg.idxOfProgram_run,
    SymPlGH.Record.Direct.CoreProg.mapWithProgram_run, constant_run, projectSecond_run]
  congr 1
  unfold topPosTR
  congr 1
  refine List.map_congr_left fun d _ => ?_
  simp only [ifProgram_run, EvenProg.andBP_run, equal_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, ofFiniteDomain_run, stripOffsProgram_run, EvenProg.addP_run, constant_run,
    SymPlGH.Record.Direct.CoreProg.idxOfProgram_run, stripRootOf]
  by_cases h₁ : d.2.1 = ((List.range (toksP.run e).length).map fun t =>
      if kindP.run (e, t) = 2 then offAtP.run (e, t) + 1 else 0).idxOf (s.1 + 1)
  · by_cases h₂ : d.2.2 = s.2.1 <;> simp [h₁, h₂]
  · simp [h₁]

end Program

end SymPlGH.Evaluation.Odd.Record
