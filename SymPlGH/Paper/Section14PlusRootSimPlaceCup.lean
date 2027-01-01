module

public import SymPlGH.Paper.Section14PlusPlaceCupNodeSim
public import SymPlGH.Paper.Section14PlusDetachedPlain
public import SymPlGH.Paper.Section14PlusRootSimRotate
public import SymPlGH.Paper.Section14CompositeCupBlocksWord
public import SymPlGH.Paper.Section14DiscBitsDetached
public import SymPlGH.Paper.Section14PlusDiscFrontVarsPlus
public import SymPlGH.Paper.Section14RecordPlusCloseNodes

/-!
# The facts of the fixed data at a cup placed in a front, at the expansion (proof of Lemma 14.36, with Lemma 14.43)

At a cup `.placeCup p a n` the step of the simulation reads the facts `PlaceCupFacts`: every cup of the expansion acts
trivially on the register at every lift and its strings have the same permutation (`CupFacts`); the blocks of the
string of `p` and their duals are listed and carry no colour (`BlocksOK`); and the cup of the string of `p` agrees as a
map with the nested cups of its blocks and with the cup of the leaves of its letters. At the data of the summed terms
of the expansion these hold (`placeCupFacts_plus`): the cups of the datum are plain (`plus_den_noCodes_of_occFree`),
a word followed by its dual has trivial permutation (`wordPerm_append_dualWord`), the blocks are spelled strings of
nodes of the program, and the nested cups of the blocks denote the cup of their concatenation, the string of `p`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

section Generic

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ}

/-- **The cup of the empty string is the identity of the empty string.** -/
theorem idOn_nil_eqOn_cupOf_nil : NVal.EqOn dimE (NVal.idOn []) (NVal.cupOf []) := by
  refine ⟨rfl, by simp [NVal.idOn, NVal.cupOf, WordNode.dualWord], fun o i ho hi => ?_⟩
  change Valid dimE [] o at ho
  change Valid dimE [] i at hi
  obtain rfl := valid_nil_iff.mp ho
  obtain rfl := valid_nil_iff.mp hi
  simp [NVal.idOn, NVal.cupOf]

set_option maxHeartbeats 1000000 in
/-- **The nested cups of a list of blocks denote the cup of their concatenation.** -/
theorem cden_nestedBlocksC (h : PieceHyps Cat ws dimE) : ∀ Bs : List Word,
    (∀ Xw ∈ Bs, Cat.Listed Xw ∧ Cat.Listed (WordNode.dualWord Xw)) →
      ∃ y, CDen (Cat.plusProgram ws) (nestedBlocksC Cat ws Bs) y ∧ NVal.EqOn dimE y (NVal.cupOf Bs.flatten)
  | [], _ => ⟨_, cden_idL h (W := []) (by simp), idOn_nil_eqOn_cupOf_nil⟩
  | Xw :: Xs, hB => by
      obtain ⟨hX, hXd⟩ := hB Xw (by simp)
      obtain ⟨y, hy, ey⟩ := cden_nestedBlocksC h Xs fun Y hY => hB Y (by simp [hY])
      have ys' : y.src = [] := ey.1
      have c1 := cden_cupLeaves h hX
      have c3 := cden_tensor (cden_idL h hX) (cden_tensor hy (cden_idL h hXd))
      have e : (NVal.cupOf Xw).tgt =
          (NVal.tensor (NVal.idOn Xw) (NVal.tensor y (NVal.idOn (WordNode.dualWord Xw)))).src := by
        simp [NVal.tensor, NVal.idOn, NVal.cupOf, ys']
      have c := cden_comp c1 c3 e (h.dfits (by simpa [NVal.cupOf] using And.intro hX hXd))
      rw [← dualStr_eq Cat ws Xw] at c
      refine ⟨_, c, ?_⟩
      rw [dualStr_eq Cat ws Xw]
      have m := NVal.EqOn.comp (NVal.EqOn.refl (d := dimE) (NVal.cupOf Xw))
        (NVal.EqOn.tensor (NVal.EqOn.refl (NVal.idOn Xw)) (NVal.EqOn.tensor ey (NVal.EqOn.refl _))) e
      refine m.trans ((insertOut_eqOn (d := dimE) (NVal.cupOf Xs.flatten) (NVal.cupOf Xw) Xw (WordNode.dualWord Xw)
        rfl rfl).symm.trans ?_)
      rw [List.flatten_cons]
      exact (cupOf_append_eqOn (d := dimE) Xw Xs.flatten).symm

/-- **A spelled string has listed letters of old names, and so has its dual.** -/
theorem flatW_listed_old (h : PieceHyps Cat ws dimE) (W : Word) :
    ∀ x ∈ Cat.flatW W, x ∈ Cat.letters ∧ x.1 ∈ Cat.oldNames := by
  intro x hx
  obtain ⟨a, -, hxa⟩ := List.mem_flatMap.mp hx
  exact ⟨h.wl a x hxa, h.old a x hxa⟩

/-- **The blocks of the string of a node are spelled strings of nodes of the program.** -/
theorem mem_cupBlocks_flatW {p : ℕ} {G : List ℕ} {Xw : Word} (hX : Xw ∈ cupBlocks Cat ws p G) :
    ∃ W : Word, Xw = Cat.flatW W := by
  unfold cupBlocks at hX
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hX
  exact ⟨_, oflat_eq_flatW Cat ws r.1 r.2⟩

/-- **The blocks of the string of a node and their duals are listed and carry no colour.** -/
theorem blocksOK_cupBlocks (h : PieceHyps Cat ws dimE) (hcol : ∀ s, (Cat.colour s).1 ∉ Cat.oldNames) (p : ℕ)
    (G : List ℕ) : BlocksOK Cat ws (cupBlocks Cat ws p G) := by
  intro Xw hX
  obtain ⟨W, rfl⟩ := mem_cupBlocks_flatW hX
  have hd : dualStr (plusKinds Cat ws) (Cat.flatW W) = Cat.flatW (WordNode.dualWord W) := by
    rw [dualStr_eq]; exact (Cat.flatMap_wl_dualWord W).symm
  refine ⟨fun x hx => (flatW_listed_old h W x hx).1, ?_, fun x hx hc => ?_⟩
  · rw [hd]; exact fun x hx => (flatW_listed_old h _ x hx).1
  · obtain ⟨s, c, rfl⟩ := hc
    have := (flatW_listed_old h W _ hx).2
    cases c <;> simp [PlusCatalogue.colourLetter] at this <;> exact hcol s this

/-- **The blocks of the string of a node spell its spelled string.** -/
theorem flatten_cupBlocks (hB : Backward ws) {p : ℕ} (hp : p < ws.length) (G : List ℕ) :
    (cupBlocks Cat ws p G).flatten = Cat.flatW (ws.word p) := by
  unfold cupBlocks
  rw [List.flatten_eq_flatMap, List.flatMap_map]
  have e : ∀ r : ℕ × Bool, oflat Cat ws r.1 r.2 = Cat.flatW (Item.word ws (.node r.1 r.2)) := fun r =>
    oflat_eq_flatW Cat ws r.1 r.2
  have h2 := congrArg (List.flatMap Cat.wl) (refsCut_spellW (Cat := Cat) hB (p + 1) p false
    (wrapCuts (Cat.flatW (ws.word p)).length 0 (G ++ G.map ((Cat.flatW (ws.word p)).length + ·))) hp)
  rw [List.flatMap_assoc] at h2
  simp only [e, PlusCatalogue.flatW, id] at h2 ⊢
  simpa [Item.word] using h2

end Generic

section Plus

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}
  (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram) {dimE : ℕ → ℕ}

set_option maxHeartbeats 2000000 in
/-- **The cups of the expansion act trivially on the register and keep the permutation of their strings.** -/
theorem cupFacts_plus (pw : WordProgram) : CupFacts (P := plusDataAt X R ex) (plusPTData X R ex) (plusX X R ex) pw := by
  intro q u v e ps he
  refine ⟨fun ρ => plus_den_noCodes_of_occFree (.cup q) rfl he ρ, ?_⟩
  simp only [CExpr.expandVars, Option.map_eq_some_iff] at he
  obtain ⟨e', -, hE⟩ := he
  have h1 := congrArg (fun x => x.1.1) hE
  have h2 := congrArg (fun x => x.1.2.1) hE
  simp only at h1 h2
  subst h1 h2
  let _ := (plusPTData X R ex).grp
  have hw := wordPerm_append_dualWord (plusPTData X R ex).σ (plusX X R ex).letterOf
    (fun a => by exact plusSigma_dual X R ex a) (portWordAt pw q)
  exact hw.symm

set_option maxHeartbeats 2000000 in
/-- **The facts of the fixed data at a cup placed in a front hold at the expansion** (Lemma 14.36, with Lemma 14.43),
under the hypotheses on the pieces, at a node of a program whose nodes refer backwards, where the colours are no old
letters. -/
theorem placeCupFacts_plus (h : PieceHyps Cat ws dimE) (hB : Backward ws)
    (hcol : ∀ s, (Cat.colour s).1 ∉ Cat.oldNames) {p : ℕ} (hp : p < ws.length) (G : List ℕ) :
    PlaceCupFacts Cat ws (Dt := plusPTData X R ex) (X := plusX X R ex) p G := by
  have hBk := blocksOK_cupBlocks h hcol p G
  refine ⟨cupFacts_plus _, hBk, ?_, freeOK_plus_cup Cat ws h hp⟩
  obtain ⟨y, hy, ey⟩ := cden_nestedBlocksC h (cupBlocks Cat ws p G) fun Xw hX => by
    refine ⟨(hBk Xw hX).1, ?_⟩
    rw [← dualStr_eq Cat ws Xw]; exact (hBk Xw hX).2.1
  rw [flatten_cupBlocks hB hp G] at ey
  have hflat : portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, false) = Cat.flatW (ws.word p) :=
    portWordAt_flatAddr_false Cat ws hp
  have hL : Cat.Listed (Cat.flatW (ws.word p)) := by
    have := h.port (Cat.flatAddr ws p, false)
    rwa [hflat] at this
  have hLd : Cat.Listed (WordNode.dualWord (Cat.flatW (ws.word p))) := by
    have := h.port (Cat.flatAddr ws p, true)
    simpa [portWordAt, Cat.word_flatAddr ws p hp, PlusCatalogue.flatW] using this
  have h1 := cden_cup (pw := Cat.plusProgram ws) h.turns (Cat.flatAddr ws p, false) (h.dfits (h.port _))
  rw [hflat] at h1
  have h2 := CDen.of_eqOn hy ey (h.dfits (by rw [ey.1]; simp [NVal.cupOf]))
    (h.dfits (by rw [ey.2.1]; simp [NVal.cupOf, hL, hLd]))
  exact freeOK_plus_of_cden rfl (plusVarCount_nestedBlocksC Cat ws _) h1 h2

end Plus

end SymPlGH.Paper.Section14Record
