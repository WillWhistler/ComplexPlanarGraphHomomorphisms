module

public import SymPlGH.Paper.Section14PlusBendCupTurns

/-!
# The legs of a bend and the caps that close them carry one name (Step 14.46, proof of Lemma 14.36)

At the closed text of the flattened term of a disc `Δ`, let a key of the list of the fold have the bend `.bend Xw` of a
string of old letters as its disc. Its term is the nested cups of the leaf ports of `Xw`; the two turns of the cup of
the letter `ℓ` are carried by the one letter of that cup (`plusCupPorts_turnLetters`), at the coordinates of the readers
of the nested read cups at the positions `ℓ` and `2m - 1 - ℓ` of the bend word (`plusCupPorts_wordCoords`). Each leg of
the cup reaches the front of the bend by identity moves (`WireBands.bandCup`), and from the front the wire runs by
identity moves to the turn of the cap that closes it, at the front variable of the bend (`plusKeyFrontVars_feeds_on`).
The letter of the cup is off the colour wires, so it is linked to a variable; with one start per run, a chain with no
move gives its two ends one name (`plusHiddenName_move`). So the names of the runs at the front variables of the bend
are those at the readers of its cups (`plusBend_frontNames_on`), and the two legs of every letter of the bend carry one
name (`plusBend_legNames_on`): the paired parts belong to the same runs, and their letters have the same names.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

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
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐊𝐂" => plusLoopCaps X (routeTyping X) (concExtra X)
local notation "𝐂" => concreteCat X
local notation "𝐏𝐃" => plusDataKit X (routeBlocks X) (routeBanks X)
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐖" => (concreteCat X).plusProgram r₀.program
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐚𝐜" => plusAct X (routeTyping X) (concExtra X)
/-- The turn coordinates of the closed text of the flattened term of `Δ`. -/
local notation "𝐰𝐜" => wordCoords ((concreteCat X).plusProgram r₀.program) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) ((concreteCat X).plusProgram r₀.program))
  (flatten (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) (Record.program r₀))))

variable {r₀ : Record}

set_option maxHeartbeats 4000000 in
/-- **The letter of the cup of an old letter in nested cups is off the colour wires**: where the nested cups of the
leaf ports of a listed string stand at the position `p` of a compressed expression over the program of `r₀`, the letter
of the cup of an old letter `Xw[ℓ]`, at the leaf `2ℓ` after the first one, is no colour turn letter. -/
theorem plusCupPorts_not_colourTurnC {c : CExpr (𝐏𝐃).R.signature} {p : List Step} {Xw : Word}
    (hl : (𝐂).Listed Xw) (hp : compressedSub c p =
      some ((𝐂).cupPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program Xw)))
    {ℓ : ℕ} (hℓ : ℓ < Xw.length) (hold : Xw[ℓ].1 ∈ (𝐂).oldNames) :
    ¬ ColourTurnC (𝐂) r₀.program c (compressedBase c p 0 + 2 * ℓ, 0) := by
  have hx : Xw[ℓ] ∈ (𝐂).letters := hl _ (List.getElem_mem hℓ)
  have hsa : SitsAt (𝐂) r₀.program c c 0 := subAt_self _
  have hq : (Section14Composite.leafPorts (𝐂) r₀.program Xw)[ℓ]? = some ((𝐂).leafAddr r₀.program Xw[ℓ], false) := by
    simp [Section14Composite.leafPorts, hℓ]
  have hle : (compressedBase c p 0 + 2 * ℓ, CExpr.cup ((𝐂).leafAddr r₀.program Xw[ℓ], false)) ∈ leavesFrom c 0 :=
    (hsa.of_compressedSub hp).cupPorts_leaf hq
  have hport : portWordAt ((𝐂).plusProgram r₀.program) ((𝐂).leafAddr r₀.program Xw[ℓ], false) = [Xw[ℓ]] := by
    simp [portWordAt, PlusCatalogue.word_leafAddr (concreteCat X) r₀.program _ hx]
  intro hcol0
  have e := colAt_of_mem (Cat := concreteCat X) (ws := r₀.program) (leaves_nodup _) hle 0
  have hcol := e.symm.trans hcol0
  simp only [leafLetterF, hport] at hcol
  have hc0 := plus_colF_old X hx hold
  simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some] at hcol
  exact Bool.false_ne_true (hc0.symm.trans hcol)

theorem eq_of_move_one {f : Equiv.Perm ℕ} {x y : ℕ} (h : y = f x) (hf : f = 1) : y = x := by
  rw [h, hf]; rfl

theorem eq_of_move_one_one {f : Equiv.Perm ℕ} {x y : ℕ} (h : y = f x) (hf : f = 1 * 1) : y = x := by
  rw [h, hf]; rfl

theorem getD_map_add_coords (l : List ℕ) (o : ℕ) {i : ℕ} (hi : i < l.length) :
    (l.map (· + o)).getD i 0 = l.getD i 0 + o := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]

set_option maxHeartbeats 16000000 in
/-- **The names of the runs at a bend key** (Step 14.46; Lemma 14.52, the paired parts belong to the same runs): at the
closed text of the flattened term of a valid disc `Δ` with empty front, its parts denoting values, its pairings closings
or rotations, with one start per run and every turn letter off the colour wires linked to a variable, let a key of the
pruned family of `Δ` have the bend `.bend Xw` of a string of old letters as its disc, standing in the closed expression
at the coordinate `d.o`. For every letter `ℓ` of `Xw`, at the positions `ℓ` and `2m - 1 - ℓ` of the bend word (`m` the
length of `Xw`), the names of the runs at the front variables of the key are those at the coordinates of the readers of
the nested read cups of the bend, and the names at these two readers are equal. -/
theorem plusBend_names_on {Δ : 𝔻} {t : ClosedTextOn X (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀)))}
    {dimE : ℕ → ℕ} (h : PieceHyps (𝐂) r₀.program dimE) (leaf : 𝔻 → Bool) (hv : Δ.Valid (𝐊 r₀))
    (hfront : Δ.front (𝐊 r₀) = []) (hden : PartsDen (𝐂) r₀.program (Δ.term (𝐊 r₀)))
    (hp : PlusPairings (𝐂) r₀.program Δ)
    (hone : PlusOneStart X (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀))))
    (hlink : PlusTurnsLinkedOn X r₀ (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀))))
    {k : PlusDiscKey X} (hm : (k.1, k.2.1) ∈ discPrunedFamily leaf Δ) {Xw : Word} (hk : k.1 = .bend Xw)
    (hold : ∀ a ∈ Xw, a.1 ∈ (𝐂).oldNames) {d : PlusDiscAtDataOn X r₀ t} (hd : d.Valid (plusHidOn X r₀ t) k)
    (z : t.Tuple) {ℓ : ℕ} (hℓ : ℓ < Xw.length) :
    plusHidOn X r₀ t z ((plusKeyFrontVars X r₀ t.E leaf Δ k.2.1).getD ℓ 0) =
        plusHidOn X r₀ t z (((cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + d.o)).getD ℓ 0) ∧
      plusHidOn X r₀ t z ((plusKeyFrontVars X r₀ t.E leaf Δ k.2.1).getD (2 * Xw.length - 1 - ℓ) 0) =
        plusHidOn X r₀ t z (((cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + d.o)).getD
          (2 * Xw.length - 1 - ℓ) 0) ∧
      plusHidOn X r₀ t z (((cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + d.o)).getD ℓ 0) =
        plusHidOn X r₀ t z (((cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + d.o)).getD
          (2 * Xw.length - 1 - ℓ) 0) ∧
      (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1).getD ℓ 0 ∈ 𝐰𝐜 ∧
      (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1).getD (2 * Xw.length - 1 - ℓ) 0 ∈ 𝐰𝐜 ∧
      ((cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + d.o)).getD ℓ 0 ∈ 𝐰𝐜 ∧
      ((cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + d.o)).getD (2 * Xw.length - 1 - ℓ) 0 ∈
        𝐰𝐜 := by
  obtain ⟨k1, k2, k3⟩ := k
  simp only at hk hm hd ⊢
  subst hk
  have hsub : (Δ.term (𝐊 r₀)).sub k2 = some ((Disc.bend Xw).term (𝐊 r₀)) :=
    (Section14Composite.Disc.family_sub (𝐊 r₀) Δ hv _ (mem_family_of_mem_discPruned leaf Δ _ hm)).1
  have hcs : compressedSub (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀))) k2 =
      some ((𝐂).cupPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program Xw)) :=
    compressedSub_flatten hsub
  have hdk := partsDen_at_sub hden hsub
  have hpl : (𝐂).Listed (Xw ++ WordNode.dualWord Xw) :=
    (hdk.1 ((𝐊 r₀).cup Xw) (by simp [Disc.term, Term.parts])).2.2
  have hlist : (𝐂).Listed Xw := fun a ha => hpl a (List.mem_append_left _ ha)
  have hexp : CExpr.expandVars (𝐗) (𝐖) ((𝐂).cupPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program Xw)) =
      some (⟨d.u, d.v, d.e⟩, d.ps) := hd.1
  have hdo : d.o = offAt t.E k2 := by
    have e := (hd.2.offAt_append []).1
    simp only [List.append_nil, offAt_nil, Nat.add_zero] at e
    exact e.symm
  have hne : Xw ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlen : (cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).length = 2 * Xw.length := by
    exact (length_cupChainCoords _ _).trans ((length_bendWord _ _).trans (congrArg (2 * ·) (List.length_map _)))
  -- the turns of the cup of the letter `ℓ`
  obtain ⟨w1, w2⟩ := plusCupPorts_wordCoords X r₀.program Xw hne hlist _ _ hexp ℓ hℓ
  have g1 := compressedSub_wordCoord hcs t.hE w1
  have g2 := compressedSub_wordCoord hcs t.hE w2
  have u1 := compressedSub_turnLetter hcs
    (fun tb o => (plusCupPorts_turnLetters X r₀.program Xw hne hlist ℓ hℓ tb o).1) 0 0
  have u2 := compressedSub_turnLetter hcs
    (fun tb o => (plusCupPorts_turnLetters X r₀.program Xw hne hlist ℓ hℓ tb o).2) 0 0
  simp only [Nat.zero_add] at u1 u2
  obtain ⟨hm1, e1⟩ := List.getElem?_eq_some_iff.mp g1
  obtain ⟨hm2, e2⟩ := List.getElem?_eq_some_iff.mp g2
  -- the letter of the cup is linked to a variable
  have hnc := plusCupPorts_not_colourTurnC X hlist hcs hℓ (hold _ (List.getElem_mem hℓ))
  obtain ⟨a0, v0, s0, hv0, hs0⟩ := plusTurn_chain_of_linked X t hlink u1 hnc
  have hpass := concTablesPassC (X := X) (Option.isSome_iff_exists.mpr ⟨_, t.hE⟩)
  -- the two legs of the cup carry one name
  have eL := plusHiddenName_move (hE := t.hE) hpass hone z hm1 hm2 hv0 hs0 u1 u2 (p := []) rfl
  -- each leg reaches the front of the bend, and the front the turn of its cap, by identity moves
  have hwb := (WireBands.root (𝐓𝐋𝐔) (textLabelCode (𝐃)) (𝐚𝐜) (inPC (𝐓𝐋𝐔) (𝐗) (𝐖)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐖)) (𝐗) (𝐖)
    (plusPasses (𝐖)) 1 (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀))) (List.ofFn (plusCodes (𝐖) t.hE z))).subAt hcs
  have hpw : ∀ p ∈ Section14Composite.leafPorts (𝐂) r₀.program Xw, (portWordAt (𝐖) p).length = 1 := by
    intro p hp
    simp only [Section14Composite.leafPorts, List.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    rw [plus_portWord_leafAddr_one X r₀.program (hlist x hx)]
    rfl
  have hlp : (Section14Composite.leafPorts (𝐂) r₀.program Xw).length = Xw.length := List.length_map _
  obtain ⟨a, b, ha, hb, hma, hmb⟩ := hwb.bandCup (plusAct_fix_one (X := X) (R := routeTyping X) (ex := concExtra X))
    hpw ℓ (by rw [hlp]; exact hℓ)
  have hf := plusKeyFrontVars_feeds_on X r₀ t z h leaf hv hfront hden hp rfl hm
  dsimp only at hf
  obtain ⟨b1, hw1, n1, hpos1, hts1⟩ := hf ℓ a ha
  obtain ⟨b2, hw2, n2, hpos2, hts2⟩ := hf _ b hb
  obtain ⟨p1, hp1, ht1⟩ := hma.trans hw1
  obtain ⟨p2, hp2, ht2⟩ := hmb.trans hw2
  obtain ⟨hn1, f1⟩ := List.getElem?_eq_some_iff.mp hpos1
  obtain ⟨hn2, f2⟩ := List.getElem?_eq_some_iff.mp hpos2
  have eF1 := plusHiddenName_move (hE := t.hE) hpass hone z hm1 hn1 hv0 hs0 u1 hts1 hp1
  have eF2 := plusHiddenName_move (hE := t.hE) hpass hone z hm2 hn2 hv0 hs0 u2 hts2 hp2
  have eF1' := eq_of_move_one_one eF1 ht1
  have eF2' := eq_of_move_one_one eF2 ht2
  have eL' := eq_of_move_one eL rfl
  rw [hlp, show Xw.length + (Xw.length - 1 - ℓ) = 2 * Xw.length - 1 - ℓ by omega] at f2
  have c1 := getD_map_add_coords (cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))) d.o (i := ℓ) (by omega)
  have c2 := getD_map_add_coords (cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))) d.o
    (i := 2 * Xw.length - 1 - ℓ) (by omega)
  have q1 : offAt t.E k2 + (cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).getD ℓ 0 =
      (cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).getD ℓ 0 + d.o := by omega
  have q2 : offAt t.E k2 + (cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).getD (2 * Xw.length - 1 - ℓ) 0 =
      (cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).getD (2 * Xw.length - 1 - ℓ) 0 + d.o := by omega
  have k1 := e1.trans (q1.trans c1.symm)
  have k2' := e2.trans (q2.trans c2.symm)
  refine ⟨?_, ?_, ?_, List.mem_of_getElem? hpos1, f2 ▸ List.getElem_mem hn2,
    List.mem_of_getElem? (g1.trans (congrArg some (q1.trans c1.symm))),
    List.mem_of_getElem? (g2.trans (congrArg some (q2.trans c2.symm)))⟩
  · exact (congrArg (plusHidOn X r₀ t z) f1.symm).trans ((Fin.ext eF1').trans (congrArg (plusHidOn X r₀ t z) k1))
  · exact (congrArg (plusHidOn X r₀ t z) f2.symm).trans ((Fin.ext eF2').trans (congrArg (plusHidOn X r₀ t z) k2'))
  · exact (congrArg (plusHidOn X r₀ t z) k1.symm).trans ((Fin.ext eL').symm.trans (congrArg (plusHidOn X r₀ t z) k2'))

set_option maxHeartbeats 16000000 in
/-- **The front variables of a bend read the names of its cups** (Step 14.46; part (a) of the value of a bend key in the
fold of Lemma 14.36): the name of the run at the `i`-th front variable of the key is the name at the `i`-th reader of
the nested read cups of the bend, for every position `i` of the bend word. -/
theorem plusBend_frontNames_on {Δ : 𝔻} {t : ClosedTextOn X (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀)))}
    {dimE : ℕ → ℕ} (h : PieceHyps (𝐂) r₀.program dimE) (leaf : 𝔻 → Bool) (hv : Δ.Valid (𝐊 r₀))
    (hfront : Δ.front (𝐊 r₀) = []) (hden : PartsDen (𝐂) r₀.program (Δ.term (𝐊 r₀)))
    (hp : PlusPairings (𝐂) r₀.program Δ)
    (hone : PlusOneStart X (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀))))
    (hlink : PlusTurnsLinkedOn X r₀ (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀))))
    {k : PlusDiscKey X} (hm : (k.1, k.2.1) ∈ discPrunedFamily leaf Δ) {Xw : Word} (hk : k.1 = .bend Xw)
    (hold : ∀ a ∈ Xw, a.1 ∈ (𝐂).oldNames) {d : PlusDiscAtDataOn X r₀ t} (hd : d.Valid (plusHidOn X r₀ t) k)
    (z : t.Tuple) :
    ∀ i < 2 * Xw.length, plusHidOn X r₀ t z ((plusKeyFrontVars X r₀ t.E leaf Δ k.2.1).getD i 0) =
      plusHidOn X r₀ t z (((cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + d.o)).getD i 0) := by
  intro i hi
  by_cases hlt : i < Xw.length
  · exact (plusBend_names_on X h leaf hv hfront hden hp hone hlink hm hk hold hd z hlt).1
  · have e : 2 * Xw.length - 1 - (2 * Xw.length - 1 - i) = i := by omega
    have h' := (plusBend_names_on X h leaf hv hfront hden hp hone hlink hm hk hold hd z (ℓ := 2 * Xw.length - 1 - i) (by omega)).2.1
    exact e ▸ h'

set_option maxHeartbeats 16000000 in
/-- **The two legs of every letter of a bend carry one name** (Step 14.46; part (b)): the names of the runs at the
readers of the nested read cups of the bend at the positions `i` and `2m - 1 - i` of the bend word are equal. -/
theorem plusBend_legNames_on {Δ : 𝔻} {t : ClosedTextOn X (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀)))}
    {dimE : ℕ → ℕ} (h : PieceHyps (𝐂) r₀.program dimE) (leaf : 𝔻 → Bool) (hv : Δ.Valid (𝐊 r₀))
    (hfront : Δ.front (𝐊 r₀) = []) (hden : PartsDen (𝐂) r₀.program (Δ.term (𝐊 r₀)))
    (hp : PlusPairings (𝐂) r₀.program Δ)
    (hone : PlusOneStart X (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀))))
    (hlink : PlusTurnsLinkedOn X r₀ (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀))))
    {k : PlusDiscKey X} (hm : (k.1, k.2.1) ∈ discPrunedFamily leaf Δ) {Xw : Word} (hk : k.1 = .bend Xw)
    (hold : ∀ a ∈ Xw, a.1 ∈ (𝐂).oldNames) {d : PlusDiscAtDataOn X r₀ t} (hd : d.Valid (plusHidOn X r₀ t) k)
    (z : t.Tuple) :
    ∀ i < Xw.length,
      plusHidOn X r₀ t z (((cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + d.o)).getD i 0) =
        plusHidOn X r₀ t z (((cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + d.o)).getD
          (2 * Xw.length - 1 - i) 0) := by
  intro j hj
  exact (plusBend_names_on X h leaf hv hfront hden hp hone hlink hm hk hold hd z hj).2.2.1

set_option maxHeartbeats 16000000 in
/-- **The front variables and the readers of the cups of a bend are turn coordinates**, hence off the variables of the
text. -/
theorem plusBend_coords_turns_on {Δ : 𝔻} {t : ClosedTextOn X (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀)))}
    {dimE : ℕ → ℕ} (h : PieceHyps (𝐂) r₀.program dimE) (leaf : 𝔻 → Bool) (hv : Δ.Valid (𝐊 r₀))
    (hfront : Δ.front (𝐊 r₀) = []) (hden : PartsDen (𝐂) r₀.program (Δ.term (𝐊 r₀)))
    (hp : PlusPairings (𝐂) r₀.program Δ)
    (hone : PlusOneStart X (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀))))
    (hlink : PlusTurnsLinkedOn X r₀ (𝐖) (flatten (𝐂) r₀.program (Δ.term (𝐊 r₀))))
    {k : PlusDiscKey X} (hm : (k.1, k.2.1) ∈ discPrunedFamily leaf Δ) {Xw : Word} (hk : k.1 = .bend Xw)
    (hold : ∀ a ∈ Xw, a.1 ∈ (𝐂).oldNames) {d : PlusDiscAtDataOn X r₀ t} (hd : d.Valid (plusHidOn X r₀ t) k)
    (z : t.Tuple) :
    ∀ i < 2 * Xw.length, (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1).getD i 0 ∈ 𝐰𝐜 ∧ ((cupChainCoords (𝐊𝐂) (Xw.map fun x => 𝐥𝐨 (dualLetter x))).map (· + d.o)).getD i 0 ∈ 𝐰𝐜 := by
  intro i hi
  by_cases hlt : i < Xw.length
  · obtain ⟨-, -, -, h1, -, h3, -⟩ := plusBend_names_on X h leaf hv hfront hden hp hone hlink hm hk hold hd z hlt
    exact ⟨h1, h3⟩
  · have e : 2 * Xw.length - 1 - (2 * Xw.length - 1 - i) = i := by omega
    obtain ⟨-, -, -, -, h2, -, h4⟩ := plusBend_names_on X h leaf hv hfront hden hp hone hlink hm hk hold hd z (ℓ := 2 * Xw.length - 1 - i) (by omega)
    exact ⟨e ▸ h2, e ▸ h4⟩

end SymPlGH.Paper.Section14Record
