module

public import SymPlGH.Even.Direct.RetireRunCap
public import SymPlGH.Even.Direct.Replay.ReplayAssembly
public import SymPlGH.Even.Direct.Core.CoreTag0Move
public import SymPlGH.Even.Direct.Core.CoreTag1Prog
public import SymPlGH.Even.Direct.Core.CoreTag3ReadProg
public import SymPlGH.Even.Direct.Route.RouteReplayLedger

/-!
# The design of the direct replay from its programs

See Section 14.

The design of the direct replay (`replayDesign`) is put together from its programs: a seed program with its outside
factor (Section 14), the five tag writers, those of the tags 0, 1 and 3 by their programs (`CoreProg.tag0Program`,
`CoreProg.tag1CP`, `CoreProg.tag3CP`) and those of the tags 2 and 4 given, the retirement by the program of the
retirement run (`CoreProg.retireProgram`, Lemma 14.22), and the allowance (Lemma 14.23): its coefficient and its degree
bound the size
bound of the replay states, which is polynomial in the size of the input (`replaySizeBound_polynomial`). The tag
writers of the tags 0, 1 and 3 run as their moves (`replayDesign_core0`, `replayDesign_core1`, `replayDesign_core3`),
the retirement runs as `ReplayTable.retireAll` at every state that writes a coloured live map with its detached trees
and has at most one nesting entry per port, the vacua chosen by the ray tables of the two shores
(`replayDesign_retire`), and the size bound of the replay is within the allowance (`replayDesign_fits`). At the route
(`routeDesign`) these are the hypotheses of `routePrefixMoves` on the tag writer of tag 1, the retirement and the
allowance (`routeDesign_core1`, `routeDesign_retire`, `routeDesign_fits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record SymPlGH.NativeOwner SymPlGH.Record.Direct.CoreProg

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

section Design

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The size bound of the replay is polynomial** in the size of the input (Lemma 14.23): the measure and the name bits
of the seed state, the length of the schedule and the darts of the input are. -/
theorem replaySizeBound_polynomial
    (seed : Program (Input D) (DirectState MacroState G k) (InputBits D) (directStateBits macroStateBits G k))
    (Λ c : ℕ) (shoreBit : Input D → ℕ → Bool) :
    PolynomiallyBoundedBy (fun x => T.replaySizeBound Λ c (inputMeasure shoreBit x) (2 * (trace D x).length)
      (seed.run x)) (InputBits D).size := by
  obtain ⟨hS, hN⟩ := polynomiallyBounded_seed seed
  exact polynomiallyBounded_replaySizeBound (InputBits D).size Λ c _ _ _
    ((polynomiallyBoundedBy_refl _).add (polynomiallyBounded_inputDarts shoreBit))
    ((PolynomiallyBoundedBy.const 2).mul polynomiallyBounded_traceLength) hS hN

/-- **The five tag writers** (for Lemma 14.13): the programs of the moves of the tags 0, 1 and 3 on the table, with the
ledgers of the scales and the tables of the fusion, and the given writers of the tags 2 and 4. -/
def replayCores (lt : ScaleLedgers G k) (tab : FuseTables)
    (core₂ core₄ : Program (CoreI G k) (DirectState MacroState G k) (coreIB G k) (directStateBits macroStateBits G k)) :
    Fin 5 → Program (CoreI G k) (DirectState MacroState G k) (coreIB G k) (directStateBits macroStateBits G k) :=
  ![tag0Program (ofTable T), tag1CP (ofTable T) lt, core₂, tag3CP tab lt (ofTable T) (CompileProg.physList T), core₄]

/-- **The design of the direct replay from its programs** (Lemma 14.38): the seed and the outside factor, the five tag
writers, the retirement run with the tables of the retirement and the ray tables `A` of the two shores, and the
allowance of the size bound of the replay; the entry and frame writers of the design are not read. -/
def replayDesign
    (seed : Program (Input D) (DirectState MacroState G k) (InputBits D) (directStateBits macroStateBits G k))
    (lt : ScaleLedgers G k) (tab : FuseTables)
    (core₂ core₄ : Program (CoreI G k) (DirectState MacroState G k) (coreIB G k) (directStateBits macroStateBits G k))
    (Xf : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion Xf b) (A : Bool → RayTabs) (Λ c : ℕ)
    (shoreBit : Input D → ℕ → Bool) (d : ℕ)
    (factor : Program (Input D) (Fld D d) (InputBits D) (Base D d).bitEncoding) :
    DirectDesign D (G := G) (k := k) d MacroState macroStateBits :=
  DirectDesign.ofParts seed (replayCores T lt tab core₂ core₄)
    (retireProgram (ofTable T) (retireTabsOf T Xf I) A (T.retireCap Xf)) (default, 1)
    (replaySizeBound_polynomial T seed Λ c shoreBit).choose
    (replaySizeBound_polynomial T seed Λ c shoreBit).choose_spec.choose (fun _ => 0) factor
    (constant (recordEntryQueryBits macroStateBits) (optionBitEncoding (scalarLedgerBits G k)) none)
    (constant macroStateBits (recordFrameCodeBits d) default)

variable (seed : Program (Input D) (DirectState MacroState G k) (InputBits D) (directStateBits macroStateBits G k))
  (lt : ScaleLedgers G k) (tab : FuseTables)
  (core₂ core₄ : Program (CoreI G k) (DirectState MacroState G k) (coreIB G k) (directStateBits macroStateBits G k))
  (Xf : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion Xf b) (A : Bool → RayTabs) (Λ c : ℕ)
  (shoreBit : Input D → ℕ → Bool) (d : ℕ) (factor : Program (Input D) (Fld D d) (InputBits D) (Base D d).bitEncoding)

/-- The seed of the replay design is the given seed. -/
@[simp] theorem replayDesign_seed : (replayDesign T seed lt tab core₂ core₄ Xf I A Λ c shoreBit d factor).seed = seed :=
  rfl

/-- The factor of the replay design is the given factor. -/
@[simp] theorem replayDesign_factor :
    (replayDesign T seed lt tab core₂ core₄ Xf I A Λ c shoreBit d factor).factor = factor :=
  rfl

/-- **The tag writer of tag 0 runs as the move of tag 0** (for Lemma 14.13). -/
theorem replayDesign_core0 (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    ((replayDesign T seed lt tab core₂ core₄ Xf I A Λ c shoreBit d factor).core 0).run (s, step) = tag0Core T s step :=
  tag0Program_run T s step

/-- **The tag writer of tag 1 runs as the move of tag 1** (Lemma 14.9). -/
theorem replayDesign_core1 (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    ((replayDesign T seed lt tab core₂ core₄ Xf I A Λ c shoreBit d factor).core 1).run (s, step) =
      tag1Core T lt s step :=
  tag1CP_run T lt s step

/-- **The tag writer of tag 3 runs as the move of tag 3** (Theorem 14.10). -/
theorem replayDesign_core3 (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    ((replayDesign T seed lt tab core₂ core₄ Xf I A Λ c shoreBit d factor).core 3).run (s, step) =
      tag3Core T tab lt s step :=
  tag3CP_run tab lt T s step

/-- **The retirement of the design runs as the retirement of the table** (for Lemma 14.13) at every state that writes a
coloured live map with its detached trees and has at most one nesting entry per port, the vacua chosen by the ray
tables of the two shores; the ledger is kept. -/
theorem replayDesign_retire [DecidableEq K] (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (cand : ∀ b, T.IslandCandidates Xf b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {Act : Bool → Set (GramMsg T.q K)}
    (F : ∀ b, T.RayFamily b (Act b)) (typeWord : Bool → ℕ → Word)
    (offType : ∀ b, ∀ dec ∈ T.decoders b, ∀ Z : Word, Z ≠ typeWord b dec → T.decoderRay b dec Z = none)
    (M : LiveMap) (col : M.Coloured) (entrance : MacroState) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) (hs : StateWithDetached T entrance M s.1)
    (nested : s.1.nesting.length ≤ (portList s.1.1.2.2).length) :
    (replayDesign T seed lt tab core₂ core₄ Xf I (fun b => (F b).rayTabs I (typeWord b)) Λ c shoreBit d
      factor).retire.run (s, step) = (T.retireAll Xf I s.1, s.2) := by
  obtain ⟨hostIn, legs, detached, physical, old, shape⟩ := hs
  exact retireProgram_run ι hι I cand cubes apart col F typeWord offType s step shape nested

/-- **The size bound of the replay is within the allowance of the design** (Lemma 14.23). -/
theorem replayDesign_fits (x : Input D) :
    T.replaySizeBound Λ c (inputMeasure shoreBit x) (2 * (trace D x).length)
        ((replayDesign T seed lt tab core₂ core₄ Xf I A Λ c shoreBit d factor).seed.run x) ≤
      (replayDesign T seed lt tab core₂ core₄ Xf I A Λ c shoreBit d factor).coefficient *
        ((InputBits D).size x + 1) ^ (replayDesign T seed lt tab core₂ core₄ Xf I A Λ c shoreBit d factor).degree :=
  (replaySizeBound_polynomial T seed Λ c shoreBit).choose_spec.choose_spec x

end Design

/-! ## The design at the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle

variable {period phasePeriod : ℕ} [Nonempty (Fin q)] {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D₀ : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D₀.presentation) D₀.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D₀.presentation.field.complexEmbedding}
  {T₀ : NativeUniformCodeModel (P := D₀.presentation) D₀.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D₀.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T₀}
  {C : D₀.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D₀ DL DR C) [Fintype (ClassVariant D₀ DL DR C)] [DecidableEq (ClassVariant D₀ DL DR C)]

/-- **The design of the direct replay at the route** (Lemma 14.38): `replayDesign` on the replay table of the route, the
folded extraction of its table and the shores of the darts of the input. -/
abbrev routeDesign
    (seed : Program (Input D₀) (DirectState MacroState G k) (InputBits D₀) (directStateBits macroStateBits G k))
    (lt : ScaleLedgers G k) (tab : FuseTables)
    (core₂ core₄ : Program (CoreI G k) (DirectState MacroState G k) (coreIB G k) (directStateBits macroStateBits G k))
    (I : ∀ b, (routeTable X (routeTyping X)).IslandCompletion (routeExtraction X) b) (A : Bool → RayTabs) (Λ c d : ℕ)
    (factor : Program (Input D₀) (Fld D₀ d) (InputBits D₀) (Base D₀ d).bitEncoding) :
    DirectDesign D₀ (G := G) (k := k) d MacroState macroStateBits :=
  replayDesign (routeTable X (routeTyping X)) seed lt tab core₂ core₄ (routeExtraction X) I A Λ c
    (fun x => dartShore x) d factor

variable (seed : Program (Input D₀) (DirectState MacroState G k) (InputBits D₀) (directStateBits macroStateBits G k))
  (lt : ScaleLedgers G k) (tab : FuseTables)
  (core₂ core₄ : Program (CoreI G k) (DirectState MacroState G k) (coreIB G k) (directStateBits macroStateBits G k))
  (I : ∀ b, (routeTable X (routeTyping X)).IslandCompletion (routeExtraction X) b) (A : Bool → RayTabs) (Λ c d : ℕ)
  (factor : Program (Input D₀) (Fld D₀ d) (InputBits D₀) (Base D₀ d).bitEncoding)

/-- **The tag writer of tag 1 of the design at the route runs as the move of tag 1** (the hypothesis `hcore₁` of
`routePrefixMoves`). -/
theorem routeDesign_core1 : ∀ s step, ((routeDesign X seed lt tab core₂ core₄ I A Λ c d factor).core 1).run (s, step) =
    tag1Core (routeTable X (routeTyping X)) lt s step :=
  fun s step => replayDesign_core1 _ seed lt tab core₂ core₄ _ I A Λ c _ d factor s step

/-- **The retirement of the design at the route runs as the retirement of its table** at every state that writes a
coloured live map with its detached trees and has at most one nesting entry per port (the hypothesis `hretire` of
`routePrefixMoves`), the vacua chosen by the ray tables of the two shores. -/
theorem routeDesign_retire [DecidableEq (routeLetters X).K.K] (ιC : (routeLetters X).K.K →+* ℂ)
    (hιC : ∀ a, ιC (star a) = star (ιC a))
    (cand : ∀ b, (routeTable X (routeTyping X)).IslandCandidates (routeExtraction X) b (I b))
    (cubes : (routeTable X (routeTyping X)).OldWordCubes)
    (apart : ∀ l ∈ (routeTable X (routeTyping X)).decoders true, l ∉ (routeTable X (routeTyping X)).decoders false)
    {Act : Bool → Set (GramMsg (routeTable X (routeTyping X)).q (routeLetters X).K.K)}
    (F : ∀ b, (routeTable X (routeTyping X)).RayFamily b (Act b)) (typeWord : Bool → ℕ → Word)
    (offType : ∀ b, ∀ dec ∈ (routeTable X (routeTyping X)).decoders b, ∀ Z : Word, Z ≠ typeWord b dec →
      (routeTable X (routeTyping X)).decoderRay b dec Z = none) :
    ∀ M : LiveMap, M.Coloured → ∀ (entrance : MacroState) (s : DirectState MacroState G k) step,
      StateWithDetached (routeTable X (routeTyping X)) entrance M s.1 →
      s.1.nesting.length ≤ (portList s.1.1.2.2).length →
      (routeDesign X seed lt tab core₂ core₄ I (fun b => (F b).rayTabs I (typeWord b)) Λ c d factor).retire.run
        (s, step) = ((routeTable X (routeTyping X)).retireAll (routeExtraction X) I s.1, s.2) :=
  fun M col entrance s step hs nested => replayDesign_retire _ seed lt tab core₂ core₄ _ I Λ c _ d factor ιC hιC
    cand cubes apart F typeWord offType M col entrance s step hs nested

/-- **The size bound of the replay at the route is within the allowance of the design** (the hypothesis `hfits` of
`routePrefixMoves`). -/
theorem routeDesign_fits : ∀ x, (routeTable X (routeTyping X)).replaySizeBound Λ c
      (inputMeasure (fun x => dartShore x) x) (2 * (trace D₀ x).length)
      ((routeDesign X seed lt tab core₂ core₄ I A Λ c d factor).seed.run x) ≤
    (routeDesign X seed lt tab core₂ core₄ I A Λ c d factor).coefficient *
      ((InputBits D₀).size x + 1) ^ (routeDesign X seed lt tab core₂ core₄ I A Λ c d factor).degree :=
  fun x => replayDesign_fits _ seed lt tab core₂ core₄ _ I A Λ c _ d factor x

end Route

end SymPlGH.Record.Direct
