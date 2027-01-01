module

public import SymPlGH.Paper.Section14PlusC1EntryJs
public import SymPlGH.Paper.Section14PlusC1CodeKey

/-!
# The variables of the expansion read at the variables of an entry, with no key beyond them (proof of Lemma 14.36)

At every variable index of an entry of Rule 1 the program `c1EntJsTP` prints the variable of the expansion with the key
of that variable of the disc, and the number of the variables of the expansion where there is none: the variables
`c1VarIdxT` (`c1EntJsTP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB TB)
open SymPlGH.Paper.MovingNames
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram mapWithProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (optCaseE optCaseE_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false
/-- The stations. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The inputs of the programs of an entry. -/
local notation "𝐉" => (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D
/-- The encoding of the inputs of the programs of an entry. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod

variable (jsD : Program (Input D × List Step) (List ℕ) (prodBitEncoding (InputBits D) stepsBits)
    (listBitEncoding natBitEncoding))
  (kD : Program (Input D) (List CToken) (InputBits D) TB)

/-- The number of the keys of the expansion of the record of the outcome, as a program. -/
def c1KeysTLenP : Program (Input D) ℕ (InputBits D) NB :=
  lengthProgram ((keysTP 𝐂 𝐊 𝐂𝐏 𝐊𝐏 (𝐊.arity + 1)).comp (plusRecP X H.concrete))

/-- **The variables of the expansion read at the variables of the local tensor of an entry**, as a program: at every
variable index of the entry, the variable of the expansion with the same key, and the number of the keys of the
expansion where there is none. -/
def c1EntJsTP : Program 𝐉 (List ℕ) 𝐈𝐁 (listBitEncoding NB) :=
  mapWithProgram (jsD.comp (c1EntXPosP X))
    (optCaseE ((plusHidKappaVP X H.concrete kD).comp
        (((projectSecond _ (InputBits D)).comp (projectSecond NB 𝐈𝐁)).fanout (projectFirst NB 𝐈𝐁)))
      (projectFirst NB _) ((c1KeysTLenP X H).comp ((projectSecond _ (InputBits D)).comp (projectSecond NB 𝐈𝐁))))

/-- The variables printed at an entry are as many as its variable indices. -/
theorem c1EntJsTP_length (k : ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) (x : Input D) :
    ((c1EntJsTP X H jsD kD).run (k, x)).length = (jsD.run (x, k.2.1.2.2.1)).length := by
  simp [c1EntJsTP, mapWithProgram_run, Program.comp_run, c1EntXPosP_run]

set_option maxHeartbeats 4000000 in
/-- **The program prints the variables `c1VarIdxT` at the variable indices of an entry** (the form of the further
variables of the key of `c1KeyT`): at an outcome of the run, with the tokens of the keys of the disc with seams of the
root printed by `kD` and the keys of the expansion naming its variables. -/
theorem c1EntJsTP_run
    (hjs : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      ∀ p, jsD.run (x, p) = entryVarIds (entryVarCounts tD.Δ.family) p)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tT : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    (hD : kD.run x = (Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r rotD root).map keyTok)
    (hlen : (Record.textKeys 𝐂 𝐊 (rotTextKeys 𝐂 r.program (r.exprLegs 𝐊)) r).length = tT.ps.length)
    (k : ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) :
    (c1EntJsTP X H jsD kD).run (k, x) =
      (entryVarIds (entryVarCounts tD.Δ.family) k.2.1.2.2.1).map
        (c1VarIdxT (Record.textKeys 𝐂 𝐊 (rotTextKeys 𝐂 r.program (r.exprLegs 𝐊)) r)
          (Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r rotD root) tT.ps.length) := by
  obtain ⟨hcl, -, -, -, hinv, -⟩ := H.concrete.pieces.outcome_spec h
  have hbelow := below_nodup_outcome X Cp.tagPeriod hinv hcl
  obtain ⟨hv, _, hs⟩ := c1HidTurns_root_facts X H h tD hΔ
  have he : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (𝐂.plusProgram r.program)
      (flatten 𝐂 r.program (tD.Δ.term (plusKinds 𝐂 r.program))) = some (⟨[], [], tD.E⟩, tD.ps) := tD.hE
  have hsum : ((entryVarCounts tD.Δ.family).map Prod.snd).sum = tD.ps.length := by
    have h1 := CExpr.length_varKinds _ _ _ he
    rw [varKinds_disc 𝐂 r.program tD.Δ hv hs, discPrunedFamily_nopr, List.length_flatMap] at h1
    rw [← h1, entryVarCounts, List.map_map]
    rfl
  have hT : ((keysTP 𝐂 𝐊 𝐂𝐏 𝐊𝐏 (𝐊.arity + 1)).comp (plusRecP X H.concrete)).run x =
      (Record.textKeys 𝐂 𝐊 (rotTextKeys 𝐂 r.program (r.exprLegs 𝐊)) r).map keyTok := by
    rw [Program.comp_run, plusRecP_run X H.concrete h, keysTP_run 𝐂 𝐊 𝐂𝐏 𝐊𝐏 r hinv hbelow]
  have hlenP : (c1KeysTLenP X H).run x = tT.ps.length := by
    rw [c1KeysTLenP, lengthProgram_run, hT, List.length_map, hlen]
  simp only [c1EntJsTP, mapWithProgram_run, Program.comp_run, c1EntXPosP_run]
  rw [hjs x r root h tD hΔ]
  refine List.map_congr_left fun w hw => ?_
  have hwl : w < tD.ps.length := by
    have := entryVar_end_le (entryVarCounts tD.Δ.family) k.2.1.2.2.1
    simp only [entryVarIds, List.mem_range'_1] at hw
    omega
  have hk := kappaP_run 𝐂 𝐊 𝐂𝐏 𝐊𝐏 ((plusRecP X H.concrete).comp (projectFirst (InputBits D) NB))
    (kD.comp (projectFirst (InputBits D) NB)) (projectSecond (InputBits D) NB) (psT := tT.ps)
    (Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r rotD root) (x, w)
    (by rw [Program.comp_run, projectFirst_run, plusRecP_run X H.concrete h]) hinv hbelow hlen
    (by rw [Program.comp_run, projectFirst_run, hD]) (⟨w, hwl⟩ : Fin tD.ps.length) (by rw [projectSecond_run])
  rw [optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  have hkv : (plusHidKappaVP X H.concrete kD).run (x, w) =
      (keyVarMap (psT := tT.ps) (Record.textKeys 𝐂 𝐊 (rotTextKeys 𝐂 r.program (r.exprLegs 𝐊)) r)
        (Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r rotD root) ⟨w, hwl⟩).map Fin.val := hk
  rw [hkv]
  refine Eq.trans ?_ (c1VarIdxT_eq (Record.textKeys 𝐂 𝐊 (rotTextKeys 𝐂 r.program (r.exprLegs 𝐊)) r)
    (Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r rotD root) (psT := tT.ps) (⟨w, hwl⟩ : Fin tD.ps.length)).symm
  cases keyVarMap (psT := tT.ps) (Record.textKeys 𝐂 𝐊 (rotTextKeys 𝐂 r.program (r.exprLegs 𝐊)) r)
      (Record.discKeys' 𝐂 𝐊 (plusSeamCands X) r rotD root) ⟨w, hwl⟩ with
  | none => simp [hlenP]
  | some v => simp

end SymPlGH.Paper.Section14Record
