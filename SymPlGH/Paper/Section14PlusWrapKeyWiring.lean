module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPosOn
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapFeedRootOn
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapWireAt
public import SymPlGH.Paper.Section14PlusSeamRootFacts
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapLiveAtOn
public import SymPlGH.Paper.Section14DiscP2Live
public import SymPlGH.Paper.Section14PlusColourRule3Key
public import SymPlGH.Paper.Section14PlusRootSuppColourOn
public import SymPlGH.Paper.Section14PlusKeyFrontVarsOn
public import SymPlGH.Paper.Section14PlusWrapPosition
public import SymPlGH.Paper.Section14RecordPlusRunsChainColourBit
public import SymPlGH.Paper.Section14RecordPlusDecoRunSearchSeeds
public import SymPlGH.Paper.Section14DiscBitsDetached
public import SymPlGH.Paper.Section14PlusDiscFamilyStartRoot
public import SymPlGH.Paper.Section14DiscP2SeamRun

/-!
# The wiring of a key of the list of the fold at a closed text (proof of Lemma 14.36)

Facts at a key of the list of the fold of a disc `Δ` read at a closed text `t` of its flattened term, shared by the
slots of the wraps by one letter and by strings:

* `plusHidOn_eq_plusRouteHidOn`: the names of the runs of the text are those read from the turns of the chains;
* `plusKey_discAt_keyLift`: a disc standing at the position of a key, read at the right lift `leftLift σ W 1`, stands
  there at the lift of the key;
* `plusKey_frZ_getD`: front numbers at the front variables of the key are the numbers `plusPresNum` at the front
  coordinates;
* `PlusTurnsLinkedOn`, `plusTurn_chainAt_isSome`, `plusTurn_chain_of_linked`: every turn letter off the colour wires
  linked to a variable; then at a turn coordinate carried by such a letter `plusChainAt` finds a chain, and a chain of
  letters from the reader of a variable ends at the carrier;
* `plusCup_not_colourTurnC`: the letter of the cup of a wrap by one old letter is off the colour wires;
* `plusDiscText_root_facts`: at the closed text of the disc of the root with the seams of an outcome of the run, the
  disc is valid, with empty front, its parts denote values, its pairings are closings or rotations, its expansion has
  one label per run and its turn letters off the colour wires are linked to variables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.WalkTransport
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
set_option maxHeartbeats 4000000 in
/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
set_option maxHeartbeats 4000000 in
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
set_option maxHeartbeats 4000000 in
/-- The discs of the keys. -/
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
    (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))

set_option maxHeartbeats 4000000 in
/-- **The names of the runs of a closed text are those read from the turns of the chains.** -/
theorem plusHidOn_eq_plusRouteHidOn : plusHidOn X = plusRouteHidOn X := rfl

set_option maxHeartbeats 4000000 in
/-- **A disc at the position of a key stands there at the lift of the key** (Lemmas 13.17, 14.43): read at the right
lift `leftLift σ W 1`, a disc standing at the position of a key of the list of the fold of `Δ` (with a front of old
letters) stands at the lift `k.2.2.1` of the key. -/
theorem plusKey_discAt_keyLift {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
    {t : ClosedTextOn X ws c} {k : PlusDiscKey X} (hws : ws = (concreteCat X).plusProgram r₀.program)
    (hid : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) {Δ : 𝔻} {leaf : 𝔻 → Bool} {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hR : CExpr.expandVars (𝐗) ws (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    {u v : List (Fin (𝐔).letters)} {e : Expr (𝐔).signature u v} {lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) e}
    {W : List (Fin (𝐔).letters)} {o : ℕ}
    (hD : DiscAt (𝐓𝐋𝐔).σ e lab 1 t.E (plusRootLab ws t.hE hid) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1)) :
    DiscAt (𝐓𝐋𝐔).σ e lab 1 t.E (plusRootLab ws t.hE hid) k.2.1 W o k.2.2.1 :=
  (plusKey_discAt_lift_front_on X hws hid h hv hd hR hmem hfold hD).1 ▸ hD

set_option maxHeartbeats 4000000 in
/-- **The front numbers of a key at its front variables** are the numbers `plusPresNum` at its front coordinates. -/
theorem plusKey_frZ_getD {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature} {t : ClosedTextOn X ws c}
    {k : PlusDiscKey X} (hid : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) {fv : List ℕ}
    (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} →
      (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
    {z : t.Tuple} (hfr : frZ r₀ t k z = plusFrontVarNumsOn X r₀ t hid fv z) (m : ℕ) (a : Fin (𝐔).letters) :
    frZ r₀ t k z m a = plusPresNum ws t.hE hid z (fv.getD m 0) a := by
  rw [hfr]; rfl

set_option maxHeartbeats 4000000 in
/-- **Every turn letter off the colour wires is linked to a variable** (Lemma 14.55), in a compressed expression `c`
over the program `ws`, with the colour wires of the program of `r₀`. -/
def PlusTurnsLinkedOn (r₀ : Record) (ws : WordProgram) (c : CExpr (𝐔).signature) : Prop :=
  ∀ x₁ m, (x₁, m) ∈ turnLetters (𝐗) ws (𝐜𝐮) plusTabTurns c 0 0 →
    ¬ ColourTurnC (concreteCat X) r₀.program c x₁ → VarLinked (P := plusDataAt X (routeTyping X) (concExtra X)) ws c x₁

set_option maxHeartbeats 4000000 in
/-- **At a turn coordinate carried by a letter off the colour wires `plusChainAt` finds a chain.** -/
theorem plusTurn_chainAt_isSome {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
    (hlink : PlusTurnsLinkedOn X r₀ ws c) {u : ℕ × ℕ} {m : ℕ}
    (hu : (u, m) ∈ turnLetters (𝐗) ws (𝐜𝐮) plusTabTurns c 0 0) (hnc : ¬ ColourTurnC (concreteCat X) r₀.program c u) :
    (plusChainAt X (routeTyping X) (concExtra X) ws c m).isSome :=
  plusChainAt_isSome hu (hlink u m hu hnc)

set_option maxHeartbeats 4000000 in
/-- **A chain of letters from the reader of a variable ends at a turn letter off the colour wires** of a closed text:
the letter carrying a turn coordinate of the text is the end of a chain from the letter of the reader of a variable. -/
theorem plusTurn_chain_of_linked {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
    (t : ClosedTextOn X ws c) (hlink : PlusTurnsLinkedOn X r₀ ws c) {u : ℕ × ℕ} {m : ℕ}
    (hu : (u, m) ∈ turnLetters (𝐗) ws (𝐜𝐮) plusTabTurns c 0 0) (hnc : ¬ ColourTurnC (concreteCat X) r₀.program c u) :
    ∃ (a : ℕ × ℕ) (v : ℕ) (s : List (FlowStep × Bool)), (a, v) ∈ varLetters c 0 0 ∧
      LetterChainOK ws (plusPasses ws) c a s u := by
  obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.mp (plusTurn_chainAt_isSome X hlink hu hnc)
  obtain ⟨x₀, x₁, hx₀, hch, hx₁⟩ := plusChainAt_spec hpc
  have hlt : m < (wordCoords ws (𝐗) (plusWp X (routeTyping X) (concExtra X) ws) c).length := by
    obtain ⟨hc1, hc2⟩ := turnLetters_carriers c 0 0 t.hE
    have hu' := hu
    rw [hc1, List.mem_mapIdx] at hu'
    obtain ⟨i, hi, he⟩ := hu'
    have hm : 0 + i = m := (Prod.mk.inj he).2
    have hn : (wordCoords ws (𝐗) (plusWp X (routeTyping X) (concExtra X) ws) c).length = nTurns (𝐗) ws (𝐜𝐮) c := rfl
    omega
  have hj := List.getElem?_eq_getElem hlt
  obtain ⟨-, -, -, -, huniq⟩ := plusTurnSlot_of_get_on X t hj hx₁
  obtain rfl := huniq u hu
  exact ⟨x₀, pc.1, pc.2, hx₀, hch⟩

set_option maxHeartbeats 4000000 in
/-- **The letter of the cup of a wrap by one old letter is off the colour wires**: at a position `p` of a compressed
expression over the program of `r₀` holding `(e₀ ⊗ cup x) ; g`, the letter `(o + 1, 0)` of the cup is no colour turn
letter. -/
theorem plusCup_not_colourTurnC {r₀ : Record} {c g : CExpr (𝐔).signature} {p : List Step} {e₀ : ℕ × Bool}
    {x : Letter} (hold : x.1 ∈ (concreteCat X).oldNames) (hx : x ∈ (concreteCat X).letters)
    (hp : compressedSub c p = some (.comp (.tensor (.identity e₀)
      (.cup ((concreteCat X).leafAddr r₀.program x, false))) g)) :
    ¬ ColourTurnC (concreteCat X) r₀.program c (compressedBase c p 0 + 1, 0) := by
  have hsa : SitsAt (concreteCat X) r₀.program c c 0 := subAt_self _
  have hle : (compressedBase c p 0 + 1, CExpr.cup ((concreteCat X).leafAddr r₀.program x, false)) ∈
      leavesFrom c 0 :=
    (hsa.of_compressedSub hp).comp_left.tensor_right.2.1 _ (List.mem_singleton_self _)
  have hport : portWordAt ((concreteCat X).plusProgram r₀.program) ((concreteCat X).leafAddr r₀.program x, false) =
      [x] := by simp [portWordAt, PlusCatalogue.word_leafAddr (concreteCat X) r₀.program x hx]
  intro hcol0
  have e := colAt_of_mem (Cat := concreteCat X) (ws := r₀.program) (leaves_nodup _) hle 0
  have hcol := e.symm.trans hcol0
  simp only [leafLetterF, hport] at hcol
  have hc0 := plus_colF_old X hx hold
  simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some] at hcol
  exact Bool.false_ne_true (hc0.symm.trans hcol)

set_option maxHeartbeats 4000000 in
/-- **The facts of the closed disc of the root with the seams of an outcome** (Lemmas 14.43, 14.44, 14.55): at the
closed record `r` of an outcome of the run and a closed text `t` of the disc of the root with the seams, the disc is
valid, with empty front, its parts denote values and its pairings are closings or rotations; its expansion has one label
per run and every turn letter of it off the colour wires is linked to a variable. -/
theorem plusDiscText_root_facts {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {inp : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run inp).outcome = some (r, root))
    (t : PlusDiscText X Cp r) (ht : t.IsRoot' (plusSeamCands X) root) :
    ∃ dimE : ℕ → ℕ, PieceHyps (concreteCat X) r.program dimE ∧ t.Δ.Valid (𝐊 r) ∧ t.Δ.front (𝐊 r) = [] ∧
      PartsDen (concreteCat X) r.program (t.Δ.term (𝐊 r)) ∧ PlusPairings (concreteCat X) r.program t.Δ ∧
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (t.Δ.term (𝐊 r))) ∧
      PlusTurnsLinkedOn X r (runWs X Cp r) (flatten (concreteCat X) r.program (t.Δ.term (𝐊 r))) := by
  obtain ⟨-, -, -, -, -, -, -, hroot, hlt, -, htg⟩ := H.concrete.pieces.outcome_spec h
  have hroot' : root < r.exprs.length := hroot ▸ hlt
  have ht' : (nodeValue (recordKit X Cp.tagPeriod) r root).tgt = [] := by rw [← hroot]; exact htg
  have hS := plusSeamWiresExist X r.program
  obtain ⟨Δ₀, hd₀, -⟩ := discAt'_starts_shapes (concreteCat X) (recordKit X Cp.tagPeriod) r (plusSeamCands X) hS ht
  obtain ⟨hH, -⟩ := p2_run_facts H h hd₀
  have hrot := route_rotLaws X Cp.tagPeriod
  exact ⟨_, hH.value.pieces, discAt'_valid hH.value hH.noColour hS hroot' ht,
    discAt'_front_nil hH.value hH.noColour hrot hS hroot' ht' ht,
    discAt'_partsDen hH.value hH.noColour hrot hS hroot' ht, discAt'_plusPairings hH.value hH.noColour hrot hS hroot' ht,
    plusOneStart_disc' H h t ht (rotDiscKeysS_ok' (concreteCat X) (recordKit X Cp.tagPeriod) r (plusSeamCands X)),
    p2_run' H h ht t.hE _⟩

end SymPlGH.Paper.Section14Record
