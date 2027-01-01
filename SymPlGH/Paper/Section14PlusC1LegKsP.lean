module

public import SymPlGH.Paper.Section14PlusC1LegDesc
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoLabels
public import SymPlGH.Paper.Section14RecordPlusDecoRunChainRoots

/-! # Printing the ranks and start sorts of the representative legs -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run)

open SymPlGH.Paper.StepsDiscs

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The multiplication lines of the expansion. -/
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
/-- The class variants. -/
local notation "𝐕" => ClassVariant D DL DR C
/-- The untyped datum of the expansion. -/
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
/-- The signature with mirrors. -/
local notation "𝐄" => (𝐔).withMirrors.signature
/-- The readers. -/
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)

open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run idxOfProgram idxOfProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run)

variable {I : Type} {eI : BitEncoding I}
  (legPosP : Program I (List ℕ) eI (listBitEncoding NB))
  (fvP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB)

/-- Search only in the list of legs. The whole front need never be written out. -/
def c1LegRepP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB :=
  let y := projectFirst eI NB
  let a := projectFirst NB (prodBitEncoding eI NB)
  let p := projectSecond NB (prodBitEncoding eI NB)
  (optionGetD NB 0).comp (findP (legPosP.comp y)
    (eqNatP (fvP.comp ((y.comp p).fanout a)) (fvP.comp p)) 0)

private theorem c1Find_congr {p q : ℕ → Bool} (l : List ℕ) (h : ∀ a ∈ l, p a = q a) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.find?_cons, h _ List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem c1LegRepP_run (i : I) (fv : List ℕ) (hf : ∀ m ∈ legPosP.run i, fvP.run (i,m) = fv.getD m 0)
    (m : ℕ) (hm : m ∈ legPosP.run i) :
    (c1LegRepP legPosP fvP).run (i,m) = c1LegRep fv (legPosP.run i) (fv.getD m 0) := by
  simp only [c1LegRepP, Program.comp_run, Program.fanout_run, optionGetD_run, findP_run, eqNatP_run,
    projectFirst_run, projectSecond_run, c1LegRep]
  refine congrArg (fun b : Option ℕ => b.getD 0) (c1Find_congr _ ?_)
  intro a ha
  apply Bool.eq_iff_iff.mpr
  simp [hf _ hm, hf _ ha]

variable (nbP : Program I ℕ eI NB)
  (sortP : Program (I × ℕ) (𝐓𝐃).sorts (prodBitEncoding eI NB) (finTypeBits _))

def c1LegKsP :
    Program I (List (ℕ × (𝐓𝐃).sorts)) eI (listBitEncoding (prodBitEncoding NB (finTypeBits _))) :=
  let y := projectSecond NB eI
  let m := projectFirst NB eI
  let rep := (c1LegRepP legPosP fvP).comp (y.fanout m)
  mapWithProgram legPosP ((addP (nbP.comp y) (idxOfProgram rep (legPosP.comp y))).fanout
    (sortP.comp (y.fanout rep)))

variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)
  (ℓf : ℕ → ℕ × ℕ) {r : Record} (t : PlusClosedText X Cp r) (s₀ : (𝐓𝐃).sorts) (x : Input D)

theorem c1LegKsP_run (i : I) (fv : List ℕ) (hf : ∀ m ∈ legPosP.run i, fvP.run (i,m) = fv.getD m 0)
    (hs : ∀ m ∈ legPosP.run i, sortP.run (i,m) =
      c1StartSort X t s₀ ((c1Q1DescP X S).run (x, ℓf m)).2) :
    (c1LegKsP X legPosP fvP nbP sortP).run i =
      c1LegKs X S ℓf t s₀ x (nbP.run i) fv (legPosP.run i) := by
  simp only [c1LegKsP, mapWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, addP_run, idxOfProgram_run, c1LegKs]
  exact List.map_congr_left fun m hm => by
    rw [c1LegRepP_run legPosP fvP i fv hf m hm, hs _ (c1LegRep_spec fv _ hm).1]

theorem c1LegKs_bounds (nb : ℕ) (fv ps : List ℕ) :
    (c1LegKs X S ℓf t s₀ x nb fv ps).length = ps.length ∧
    ∀ u ∈ c1LegKs X S ℓf t s₀ x nb fv ps, u.1 ≤ nb + ps.length := by
  refine ⟨List.length_map _, fun u hu => ?_⟩
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hu
  exact Nat.add_le_add_left (Nat.le_of_lt (List.idxOf_lt_length_of_mem (c1LegRep_spec fv _ hm).1)) nb


end SymPlGH.Paper.Section14Record
