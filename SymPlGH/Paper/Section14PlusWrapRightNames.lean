module

public import SymPlGH.Paper.Section14PlusDiscFamilyBandWire
public import SymPlGH.Paper.Section14PlusBendCupNames
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapFeedRootOn
public import SymPlGH.Paper.Section14PlusDiscPathLeaves

/-!
# The right ends of the letters of a band read the names of its cup (proof of Lemma 14.36)

At the closed text of the flattened term of a disc `Δ`, let a key of the list of the fold have the wrap of a disc by a
band `Xs` of old letters (`.wrap [] Xs (.ident Xs) da`) as its disc. The cup of the band stands in the term at the
first leaf after the position of the key; the letter of the band at `i` has its cup letter at the leaf `2 i` after it.
The wire from that letter to the right end of the letter, at the front position `|Xs| + |vd| + (|Xs| - 1 - i)`, carries
the move `1` (`WireBands.bandGate_lift`, `plusBand_rightWire`), and from there it runs by identity moves to the turn
of the front variable of the key (`plusKeyFrontVars_feeds_on`). The cup letter is off the colour wires, so it is linked to
a variable; with one start per run the name of the run at the front variable is the name at the reader of the cup of
the letter (`plusWrap_rightNames_on`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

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

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐰𝐜" => wordCoords ws (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) ws) c
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐓𝐬" => turnLetters (𝐗) ws (𝐜𝐮) plusTabTurns c 0 0

open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐀" => plusAct X (routeTyping X) (concExtra X)

local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (𝐗) ws hE) j) → Fin (𝐃).slotWidth

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)}

set_option maxHeartbeats 5000000

local notation "𝐂" => concreteCat X
local notation "𝐊" => plusKinds (𝐂) r.program
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐈" => compressedBase c p 0 + 1 + 2*i
local notation "𝐑" => Xs.length + vd.length + (Xs.length - 1 - i)
local notation "𝐖𝐜" => flatten (𝐂) r.program ((Disc.wrap [] Xs (.ident Xs) da).term (𝐊))
local notation "𝐅" => FeedsTurn (R₀ := 𝐔) (𝐓𝐋𝐔) (textLabelCode (𝐃)) (𝐀)
  (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (plusPasses ws) 1 c
  (List.ofFn (plusCodes ws hE z)) (fun w j => ∃ n, (𝐰𝐜)[n]? = some j ∧ (w, n) ∈ 𝐓𝐬)
local notation "𝐌" => WireMove (R₀ := 𝐔) (𝐓𝐋𝐔) (textLabelCode (𝐃)) (𝐀)
  (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (plusPasses ws) 1 c (List.ofFn (plusCodes ws hE z))

/-- **The wire from the cup letter of a letter of a band to its right end carries the move `1`**: inside the wrap of a
disc `da` by a band `Xs` at the position `p` of the compressed text, the cup letter of the letter `i` of the band,
at the leaf `1 + 2 i` after the position, reaches the turn of the front variable of the right end of the letter. -/
theorem plusBand_rightWire (z : 𝒵)
    {r : Record} (hws : ws = (𝐂).plusProgram r.program)
    {p : List Step} {Xs : Word} {da : 𝔻}
    (hp : compressedSub c p = some (𝐖𝐜)) (hl : (𝐂).Listed Xs)
    {i : ℕ} {x : Letter} (hx : Xs[i]? = some x)
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd} {pd : List ℕ}
    (hb : CExpr.expandVars (𝐗) ws (flatten (𝐂) r.program (da.term (𝐊))) = some (⟨[], vd, ed⟩, pd))
    {fr : List ℕ} (hfr : FrontFeeds ws (𝐅) (𝐖𝐜) (compressedBase c p 0) fr) :
    ∃ w, (𝐌) (𝐈, 0) w 1 ∧ ∃ n, (𝐰𝐜)[n]? = some (fr.getD (𝐑) 0) ∧ (w, n) ∈ 𝐓𝐬 := by
  let K := concreteCat X
  let R := r.program
  let I := fun ys => K.idPorts R (Section14Composite.leafPorts K R ys)
  let b := flatten K R (da.term (plusKinds K R))
  let G := CExpr.tensor (CExpr.identity (S := (𝐔).signature) (K.emptyAddr R,false))
    (K.cupPorts R (Section14Composite.leafPorts K R Xs))
  rw [Disc.term, dualStr_eq] at hp hfr
  change compressedSub c p = some (.comp G (.comp (.tensor (I Xs) (I (WordNode.dualWord Xs)))
    (.tensor (I Xs) (.tensor b (I (WordNode.dualWord Xs)))))) at hp
  have h := (WireBands.root (𝐓𝐋𝐔) (textLabelCode (𝐃)) (𝐀) (inPC (𝐓𝐋𝐔) (𝐗) ws)
    (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (plusPasses ws) 1 c (List.ofFn (plusCodes ws hE z))).subAt hp
  subst ws
  have hbT : CExpr.Typed (𝐗) ((𝐂).plusProgram r.program) b [] vd := ⟨ed, pd, hb⟩
  exact (h.bandGate_lift (plusAct_unit X (routeTyping X) (concExtra X)) hl hbT hfr rfl hx).2

local notation "𝐊𝐫" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐖𝐬" => (concreteCat X).plusProgram r₀.program
/-- The turn coordinates of the closed text of the flattened term of `Δ`. -/
local notation "𝐰𝐜𝐃" => wordCoords ((concreteCat X).plusProgram r₀.program) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) ((concreteCat X).plusProgram r₀.program))
  (flatten (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) (Record.program r₀))))
/-- The letters carrying the turn coordinates of the closed text of the flattened term of `Δ`. -/
local notation "𝐓𝐬𝐃" => turnLetters (𝐗) ((concreteCat X).plusProgram r₀.program) (𝐜𝐮) plusTabTurns
  (flatten (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) (Record.program r₀)))) 0 0
/-- The compressed text of the flattened term of `Δ`. -/
local notation "𝐜𝐑" => flatten (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) (Record.program r₀)))

variable {r₀ : Record}

set_option maxHeartbeats 16000000 in
/-- **The right end of a letter of a band reads the name of its cup** (Lemma 14.51, proof of Lemma 14.36): at the
closed text of the flattened term of a valid disc `Δ` with empty front, its parts denoting values, its pairings closings
or rotations, with one start per run and every turn letter off the colour wires linked to a variable, let the wrap of a
disc `da` by a band `Xs` of old letters stand in the pruned family of `Δ` at the position `p`, the expansion of `da`
being from `[]` to `vd`. For every letter `i` of the band, the cup letter of `i` (at the leaf `1 + 2 i` after the
position) carries a turn coordinate `𝐰𝐜𝐃[mD]` of the text, the front variable of the key at the right end
`|Xs| + |vd| + (|Xs| - 1 - i)` of the letter is a turn coordinate, and at every tuple the name of the run there is the
name at `𝐰𝐜𝐃[mD]`. -/
theorem plusWrap_rightNames_on {Δ : 𝔻} {t : ClosedTextOn X (𝐖𝐬) (𝐜𝐑)}
    {dimE : ℕ → ℕ} (h : PieceHyps (𝐂) r₀.program dimE) (leaf : 𝔻 → Bool) (hv : Δ.Valid (𝐊𝐫 r₀))
    (hfront : Δ.front (𝐊𝐫 r₀) = []) (hden : PartsDen (𝐂) r₀.program (Δ.term (𝐊𝐫 r₀)))
    (hp : PlusPairings (𝐂) r₀.program Δ)
    (hone : PlusOneStart X (𝐖𝐬) (𝐜𝐑))
    (hlink : PlusTurnsLinkedOn X r₀ (𝐖𝐬) (𝐜𝐑))
    {Xs : Word} {da : 𝔻} {p : List Step} (hm : (Disc.wrap [] Xs (.ident Xs) da, p) ∈ discPrunedFamily leaf Δ)
    (hold : ∀ a ∈ Xs, a.1 ∈ (𝐂).oldNames)
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd} {pd : List ℕ}
    (hb : CExpr.expandVars (𝐗) (𝐖𝐬) (flatten (𝐂) r₀.program (da.term (𝐊𝐫 r₀))) = some (⟨[], vd, ed⟩, pd))
    {i : ℕ} (hi : i < Xs.length) :
    ∃ mD, ∃ hmD : mD < (𝐰𝐜𝐃).length,
      ((compressedBase (𝐜𝐑) p 0 + 1 + 2 * i, 0), mD) ∈ 𝐓𝐬𝐃 ∧
      ∀ z : t.Tuple,
        (plusKeyFrontVars X r₀ t.E leaf Δ p).getD (Xs.length + vd.length + (Xs.length - 1 - i)) 0 ∈ 𝐰𝐜𝐃 ∧
        plusHidOn X r₀ t z
          ((plusKeyFrontVars X r₀ t.E leaf Δ p).getD (Xs.length + vd.length + (Xs.length - 1 - i)) 0) =
        plusHidOn X r₀ t z ((𝐰𝐜𝐃)[mD]) := by
  have hsub : (Δ.term (𝐊𝐫 r₀)).sub p = some ((Disc.wrap [] Xs (.ident Xs) da).term (𝐊𝐫 r₀)) :=
    (Section14Composite.Disc.family_sub (𝐊𝐫 r₀) Δ hv _ (mem_family_of_mem_discPruned leaf Δ _ hm)).1
  have hcs : compressedSub (𝐜𝐑) p =
      some (flatten (𝐂) r₀.program ((Disc.wrap [] Xs (.ident Xs) da).term (𝐊𝐫 r₀))) :=
    compressedSub_flatten hsub
  have hdk := partsDen_at_sub hden hsub
  have hpl : (𝐂).Listed (Xs ++ WordNode.dualWord Xs) :=
    (hdk.1 ((𝐊𝐫 r₀).cup Xs) (by simp [Disc.term, Term.parts])).2.2
  have hlist : (𝐂).Listed Xs := fun a ha => hpl a (List.mem_append_left _ ha)
  have hne : Xs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hcsC : compressedSub (𝐜𝐑) (p ++ [Step.compL, Step.tens_r]) =
      some ((𝐂).cupPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program Xs)) := by
    rw [compressedSub_append_bind, hcs]
    simp only [Option.bind_some, Disc.term, flatten, compressedSub]
    rfl
  have hbase : compressedBase (𝐜𝐑) (p ++ [Step.compL, Step.tens_r]) 0 = compressedBase (𝐜𝐑) p 0 + 1 := by
    rw [compressedBase_append_of _ _ _ 0 _ hcs]
    simp only [Disc.term, flatten, compressedBase, Section14Composite.leafPorts, List.map_nil, PlusCatalogue.idPorts,
      leafCount]
  obtain ⟨x, hx⟩ : ∃ x, Xs[i]? = some x := ⟨_, List.getElem?_eq_getElem hi⟩
  -- the turn of the cup letter
  have hexp := plus_cupPorts_expand X (routeTyping X) (concExtra X) (𝐂) r₀.program Xs hne hlist
  obtain ⟨w1, -⟩ := plusCupPorts_wordCoords X r₀.program Xs hne hlist _ _ hexp i hi
  have g1 := compressedSub_wordCoord hcsC t.hE w1
  have u1 := compressedSub_turnLetter hcsC
    (fun tb o => (plusCupPorts_turnLetters X r₀.program Xs hne hlist i hi tb o).1) 0 0
  simp only [Nat.zero_add] at u1
  obtain ⟨hm1, -⟩ := List.getElem?_eq_some_iff.mp g1
  -- the cup letter is linked to a variable
  have hnc := plusCupPorts_not_colourTurnC X hlist hcsC hi (hold _ (List.getElem_mem hi))
  have u1' := hbase ▸ u1
  have hnc' := hbase ▸ hnc
  obtain ⟨a0, v0, s0, hv0, hs0⟩ := plusTurn_chain_of_linked X t hlink u1' hnc'
  have hpass := concTablesPassC (X := X) (Option.isSome_iff_exists.mpr ⟨_, t.hE⟩)
  refine ⟨_, hm1, u1', ?_⟩
  -- the right end
  intro z
  have hfr := plusKeyFrontVars_feeds_on X r₀ t z h leaf hv hfront hden hp rfl hm
  dsimp only at hfr
  obtain ⟨w, ⟨s1, hs1, ht1⟩, n, hn, hts⟩ := plusBand_rightWire X z (hE := t.hE) rfl hcs hlist hx hb hfr
  obtain ⟨hnl, fn⟩ := List.getElem?_eq_some_iff.mp hn
  have eF := plusHiddenName_move (hE := t.hE) hpass hone z hm1 hnl hv0 hs0 u1' hts hs1
  have eF' := eq_of_move_one eF ht1
  exact ⟨fn ▸ List.getElem_mem hnl, (congrArg (plusHidOn X r₀ t z) fn.symm).trans (Fin.ext eF')⟩

end SymPlGH.Paper.Section14Record
