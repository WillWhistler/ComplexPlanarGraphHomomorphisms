module

public import SymPlGH.Paper.Section14PlusC1ItemsQ
public import SymPlGH.Paper.Section14PlusC1KeyNums

/-! # Printing the bounded data of the occurrence decoder -/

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

open SymPlGH.Paper.MovingNames
open SymPlGH.Record.Direct.CoreProg (lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP_run)

variable (Dn Kp M : ℕ)

local notation "𝐊𝐁" => listBitEncoding (prodBitEncoding NB (finTypeBits (𝐓𝐃).sorts))
local notation "𝐓𝐁" => prodBitEncoding (𝐊𝐁) (prodBitEncoding NB (prodBitEncoding NB NB))

/-- Read a bounded table of occurrences with sorts and the three offsets. -/
def c1LegExQReadP :
    Program (List (ℕ × (𝐓𝐃).sorts) × ℕ × ℕ × ℕ) (C1LegExQ X Dn Kp M) (𝐓𝐁) (finTypeBits _) :=
  exactFiniteTagLookupProgram (𝐓𝐁) (finTypeBits _)
    (Finset.univ : Finset (C1LegExQ X Dn Kp M)).toList (c1LegExQ_val X) (⟨[], Nat.zero_le _⟩, 0, 0, 0)

theorem c1LegExQReadP_run {ks : List (ℕ × (𝐓𝐃).sorts)} {nA nN P1 : ℕ}
    (hl : ks.length ≤ Dn) (hk : ∀ k ∈ ks, k.1 ≤ M) (ha : nA ≤ Kp) (hn : nN ≤ M) (hp : P1 ≤ M) :
    c1LegExQ_val X ((c1LegExQReadP X Dn Kp M).run (ks, nA, nN, P1)) = (ks, nA, nN, P1) := by
  let ks' : List (Fin (M + 1) × (𝐓𝐃).sorts) :=
    ks.attach.map fun u => (⟨u.val.1, Nat.lt_succ_of_le (hk _ u.property)⟩, u.val.2)
  have hl' : ks'.length ≤ Dn := by simpa only [ks', List.length_map, List.length_attach] using hl
  let e : C1LegExQ X Dn Kp M := (⟨ks', hl'⟩, ⟨_, Nat.lt_succ_of_le ha⟩, ⟨_, Nat.lt_succ_of_le hn⟩,
    ⟨_, Nat.lt_succ_of_le hp⟩)
  refine exactFiniteTagLookupProgram_value (𝐓𝐁) (finTypeBits _)
    (Finset.univ : Finset (C1LegExQ X Dn Kp M)).toList (c1LegExQ_val X) (⟨[], Nat.zero_le _⟩, 0, 0, 0)
    _ (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩)
  simp only [c1LegExQ_val, e, ks', List.map_map, Function.comp_def]
  exact congrArg (fun t => (t, nA, nN, P1)) (List.attach_map_subtype_val ks)

variable {I : Type} {eI : BitEncoding I}
  (ksP : Program I (List (ℕ × (𝐓𝐃).sorts)) eI (𝐊𝐁))
  (q1P : Program I (List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) eI (listBitEncoding (prodBitEncoding OccB NB)))
  (tiP jsP : Program I (List ℕ) eI (listBitEncoding NB))

/-- The finite data program at the occurrence list, pair indices and further variables of the key. -/
def c1LegExQP : Program I (C1LegExQ X Dn Kp M) eI (finTypeBits _) :=
  (c1LegExQReadP X Dn Kp M).comp
    (ksP.fanout ((c1NAP X q1P).fanout ((c1NNP q1P tiP jsP).fanout (c1P1P tiP jsP))))

theorem c1LegExQP_run (y : I)
    (hl : (ksP.run y).length ≤ Dn) (hk : ∀ k ∈ ksP.run y, k.1 ≤ (q1P.run y).length)
    (ha : (c1Q1Atoms X (q1P.run y)).length ≤ Kp)
    (hn : (c1KeyT X (c1Q1Atoms X (q1P.run y)) (tiP.run y)
      (jsP.run y ++ (q1P.run y).map Prod.snd)).2.length ≤ M) :
    c1LegExQ_val X ((c1LegExQP X Dn Kp M ksP q1P tiP jsP).run y) =
      (ksP.run y, (c1Q1Atoms X (q1P.run y)).length,
        (c1KeyT X (c1Q1Atoms X (q1P.run y)) (tiP.run y) (jsP.run y ++ (q1P.run y).map Prod.snd)).2.length,
        ((tiP.run y).filter fun i => i % 2 == 0).length +
          ((tiP.run y).filter fun i => i % 2 == 1).length + (jsP.run y).length) := by
  have hn' := hn
  rw [← c1NNP_run, c1NNP, addP_run, lengthProgram_run, c1P1P_run, c1P0P_run] at hn'
  simp only [c1LegExQP, Program.comp_run, Program.fanout_run, c1NAP_run, c1NNP_run X, c1P1P_run, c1P0P_run]
  exact c1LegExQReadP_run X Dn Kp M hl (fun k h => (hk k h).trans (by omega)) ha hn (by omega)


end SymPlGH.Paper.Section14Record
