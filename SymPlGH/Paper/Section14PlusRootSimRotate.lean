module

public import SymPlGH.Paper.Section14PlusRotateNodeSim
public import SymPlGH.Paper.Section14PlusLightNodeSimTurns
public import SymPlGH.Paper.Section14PlusRootSimFacts

/-!
# The facts of the fixed data at a rotation, at the expansion (proof of Lemma 14.36, with Lemma 14.43)

At a rotation `.rotate a k` the step of the simulation reads the facts `RotateFacts`: the letters of the first part
`c.1` of the target items of `a` and their duals are listed, the cup of the dual of the ports of `c.1` agrees as a map
with the cups and identities of the wraps by the duals of the items of `c.1`, and the cap of the rotation beside the
identity of the rest agrees with the pairing of the disc of the rotation. With the hypotheses on the pieces
(`PieceHyps`) both sides of each agreement denote the same value on strings of the datum: nested cups are the cup of
the concatenated string (`cupOf_append_eqOn`), and a value beside the identity of the empty string is the value. So the
facts hold at the data of the summed terms of the expansion (`rotateFacts_plus`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

section Values

variable {d : ℕ → ℕ}

/-- **A value beside the identity of the empty string is the value.** -/
theorem tensor_idOn_nil_eqOn (z : NVal) : NVal.EqOn d (NVal.tensor (NVal.idOn []) z) z := by
  refine ⟨by simp [NVal.tensor, NVal.idOn], by simp [NVal.tensor, NVal.idOn], fun o i _ _ => ?_⟩
  simp [NVal.tensor, NVal.idOn]

end Values

section Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {dimE : ℕ → ℕ}

/-- **The dual ports carry the dual string.** -/
theorem pws_dualPorts_eq : ∀ ps : List (ℕ × Bool), Cat.pws ws (dualPorts ps) = WordNode.dualWord (Cat.pws ws ps)
  | [] => rfl
  | p :: ps => by
      have ih := pws_dualPorts_eq ps
      have hp : portWordAt (Cat.plusProgram ws) (p.1, !p.2) =
          WordNode.dualWord (portWordAt (Cat.plusProgram ws) p) := by
        obtain ⟨a, b⟩ := p
        cases b <;> simp [portWordAt, dualWord_dualWord_v]
      simp only [dualPorts, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        PlusCatalogue.pws, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ih ⊢
      rw [ih, hp, WordNode.dualWord_append]

variable {Cat ws}

theorem cden_idL (h : PieceHyps Cat ws dimE) {W : Word} (hW : Cat.Listed W) :
    CDen (Cat.plusProgram ws) (idL Cat ws W) (NVal.idOn W) := by
  have := cden_idPorts h (Section14Composite.leafPorts Cat ws W)
  rwa [pws_leafPorts _ hW] at this

theorem cden_cupLeaves (h : PieceHyps Cat ws dimE) {W : Word} (hW : Cat.Listed W) :
    CDen (Cat.plusProgram ws) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws W)) (NVal.cupOf W) := by
  have := cden_cupPorts h (Section14Composite.leafPorts Cat ws W)
  rwa [pws_leafPorts _ hW] at this

theorem cden_capLeaves (h : PieceHyps Cat ws dimE) {W : Word} (hW : Cat.Listed W) :
    CDen (Cat.plusProgram ws) (Cat.capPorts ws (Section14Composite.leafPorts Cat ws W)) (NVal.capOf W) := by
  have := cden_capPorts h (Section14Composite.leafPorts Cat ws W)
  rwa [pws_leafPorts _ hW] at this

set_option maxHeartbeats 1000000 in
/-- **One wrap around a composite denoting a cup denotes the cup of the longer string.** -/
theorem cden_wrapStepC (h : PieceHyps Cat ws dimE) {Xw B : Word} (hX : Cat.Listed Xw)
    (hXd : Cat.Listed (WordNode.dualWord Xw)) {C : CExpr P.R.signature} {y : NVal} (hC : CDen (Cat.plusProgram ws) C y)
    (hy : NVal.EqOn dimE y (NVal.cupOf B)) :
    ∃ y', CDen (Cat.plusProgram ws) (wrapStepC Cat ws Xw C) y' ∧ NVal.EqOn dimE y' (NVal.cupOf (Xw ++ B)) := by
  have ys' : y.src = [] := hy.1
  have c1 := cden_tensor (cden_idL h (W := []) (by simp)) (cden_cupLeaves h hX)
  have c2 := cden_tensor (cden_idL h hX) (cden_idL h hXd)
  have c3 := cden_tensor (cden_idL h hX) (cden_tensor hC (cden_idL h hXd))
  have e23 : (NVal.tensor (NVal.idOn Xw) (NVal.idOn (WordNode.dualWord Xw))).tgt =
      (NVal.tensor (NVal.idOn Xw) (NVal.tensor y (NVal.idOn (WordNode.dualWord Xw)))).src := by
    simp [NVal.tensor, NVal.idOn, ys']
  have fit : DFits dimE P (Xw ++ WordNode.dualWord Xw) := h.dfits (by simp [hX, hXd])
  have c23 := cden_comp c2 c3 e23 fit
  have e1 : (NVal.tensor (NVal.idOn []) (NVal.cupOf Xw)).tgt =
      (NVal.comp dimE (NVal.tensor (NVal.idOn Xw) (NVal.idOn (WordNode.dualWord Xw)))
        (NVal.tensor (NVal.idOn Xw) (NVal.tensor y (NVal.idOn (WordNode.dualWord Xw))))).src := by
    simp [NVal.tensor, NVal.idOn, NVal.comp, NVal.cupOf]
  have c123 := cden_comp c1 c23 e1 (by simpa [NVal.tensor, NVal.idOn, NVal.cupOf] using fit)
  rw [← dualStr_eq Cat ws Xw] at c123
  refine ⟨_, c123, ?_⟩
  rw [dualStr_eq Cat ws Xw]
  -- the identities in the middle
  have m1 : NVal.EqOn dimE
      (NVal.comp dimE (NVal.tensor (NVal.idOn Xw) (NVal.idOn (WordNode.dualWord Xw)))
        (NVal.tensor (NVal.idOn Xw) (NVal.tensor y (NVal.idOn (WordNode.dualWord Xw)))))
      (NVal.tensor (NVal.idOn Xw) (NVal.tensor y (NVal.idOn (WordNode.dualWord Xw)))) := by
    have a := NVal.EqOn.comp (tensor_idOn_eqOn (d := dimE) Xw (WordNode.dualWord Xw))
      (NVal.EqOn.refl (NVal.tensor (NVal.idOn Xw) (NVal.tensor y (NVal.idOn (WordNode.dualWord Xw))))) e23
    refine a.trans ?_
    have b := comp_idOn_left (d := dimE) (NVal.tensor (NVal.idOn Xw) (NVal.tensor y (NVal.idOn (WordNode.dualWord Xw))))
    have hs : (NVal.tensor (NVal.idOn Xw) (NVal.tensor y (NVal.idOn (WordNode.dualWord Xw)))).src =
        Xw ++ WordNode.dualWord Xw := by simp [NVal.tensor, NVal.idOn, ys']
    rw [hs] at b
    exact b
  have m2 : NVal.EqOn dimE (NVal.tensor (NVal.idOn Xw) (NVal.tensor y (NVal.idOn (WordNode.dualWord Xw))))
      (NVal.tensor (NVal.idOn Xw) (NVal.tensor (NVal.cupOf B) (NVal.idOn (WordNode.dualWord Xw)))) :=
    NVal.EqOn.tensor (NVal.EqOn.refl _) (NVal.EqOn.tensor hy (NVal.EqOn.refl _))
  have m3 := NVal.EqOn.comp (tensor_idOn_nil_eqOn (d := dimE) (NVal.cupOf Xw)) (m1.trans m2) e1
  refine m3.trans ((insertOut_eqOn (d := dimE) (NVal.cupOf B) (NVal.cupOf Xw) Xw (WordNode.dualWord Xw) rfl
    rfl).symm.trans (cupOf_append_eqOn (d := dimE) Xw B).symm)

/-- The strings of the wraps by the duals of a list of items, from the outermost inwards. -/
def wrapsWord (Cat : PlusCatalogue P) (ws : WordProgram) (its : List Item) : Word :=
  its.reverse.flatMap (itemWrapWord Cat ws)

theorem listed_itemWrapWord (h : PieceHyps Cat ws dimE) (it : Item) :
    Cat.Listed (itemWrapWord Cat ws it) ∧ Cat.Listed (WordNode.dualWord (itemWrapWord Cat ws it)) := by
  refine ⟨?_, ?_⟩
  · have := h.pws (dualPorts (Cat.ports ws [it]))
    rwa [pws_dualPorts_eq] at this
  · rw [itemWrapWord, dualWord_dualWord_v]
    exact h.pws _

/-- **The wraps by the duals of a list of items around a composite denoting a cup denote the cup of the longer
string.** -/
theorem cden_wrapCupsC (h : PieceHyps Cat ws dimE) : ∀ (its : List Item) {C : CExpr P.R.signature} {y : NVal}
    {B : Word}, CDen (Cat.plusProgram ws) C y → NVal.EqOn dimE y (NVal.cupOf B) →
      ∃ y', CDen (Cat.plusProgram ws) (wrapCupsC Cat ws C its) y' ∧
        NVal.EqOn dimE y' (NVal.cupOf (wrapsWord Cat ws its ++ B))
  | [], C, y, B, hC, hy => ⟨y, hC, by simpa [wrapsWord] using hy⟩
  | it :: rest, C, y, B, hC, hy => by
      obtain ⟨hX, hXd⟩ := listed_itemWrapWord h it
      obtain ⟨y₁, h₁, e₁⟩ := cden_wrapStepC h hX hXd hC hy
      obtain ⟨y', h', e'⟩ := cden_wrapCupsC h rest h₁ e₁
      refine ⟨y', h', ?_⟩
      simpa [wrapsWord, List.reverse_cons, List.flatMap_append, List.append_assoc] using e'

/-- **The cups and identities of the first wrap denote the cup of its string.** -/
theorem cden_firstCupsC (h : PieceHyps Cat ws dimE) {Xw : Word} (hX : Cat.Listed Xw)
    (hXd : Cat.Listed (WordNode.dualWord Xw)) :
    ∃ y, CDen (Cat.plusProgram ws) (firstCupsC Cat ws Xw) y ∧ NVal.EqOn dimE y (NVal.cupOf Xw) := by
  have c1 := cden_tensor (cden_idL h (W := []) (by simp)) (cden_cupLeaves h hX)
  have c2 := cden_tensor (cden_idL h hX) (cden_idL h hXd)
  have e : (NVal.tensor (NVal.idOn []) (NVal.cupOf Xw)).tgt =
      (NVal.tensor (NVal.idOn Xw) (NVal.idOn (WordNode.dualWord Xw))).src := by
    simp [NVal.tensor, NVal.idOn, NVal.cupOf]
  have c := cden_comp c1 c2 e (h.dfits (by simpa [NVal.tensor, NVal.idOn, NVal.cupOf] using And.intro hX hXd))
  rw [← dualStr_eq Cat ws Xw] at c
  refine ⟨_, c, ?_⟩
  rw [dualStr_eq Cat ws Xw]
  have a := NVal.EqOn.comp (tensor_idOn_nil_eqOn (d := dimE) (NVal.cupOf Xw))
    (tensor_idOn_eqOn (d := dimE) Xw (WordNode.dualWord Xw)) e
  exact a.trans (comp_idOn_right (d := dimE) (NVal.cupOf Xw))

theorem dualWord_discLetters_eq_wrapsWord : ∀ its : List Item,
    WordNode.dualWord (discLetters Cat ws its) = wrapsWord Cat ws its
  | [] => rfl
  | it :: rest => by
      have ih := dualWord_discLetters_eq_wrapsWord rest
      have hs : discLetters Cat ws (it :: rest) = discLetters Cat ws [it] ++ discLetters Cat ws rest := by
        simp [discLetters, PlusCatalogue.ports, PlusCatalogue.pws]
      rw [hs, WordNode.dualWord_append, ih]
      simp [wrapsWord, itemWrapWord]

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
/-- **The facts of the fixed data at a rotation hold at the expansion** (Lemma 14.36, with Lemma 14.43), under the
hypotheses on the pieces. -/
theorem rotateFacts_plus (h : PieceHyps Cat ws dimE) (legs : ℕ → Option (List Item × List Item)) (a k : ℕ) :
    RotateFacts Cat ws (Dt := plusPTData X R ex) (X := plusX X R ex) legs a k := by
  intro la c _ _
  have hY : Cat.Listed (discLetters Cat ws c.1) := h.pws _
  have hYd : Cat.Listed (WordNode.dualWord (discLetters Cat ws c.1)) := by
    have := h.pws (dualPorts (Cat.ports ws c.1))
    rwa [pws_dualPorts_eq] at this
  refine ⟨hY, hYd, fun it rest hc => ?_, ?_⟩
  · obtain ⟨hX, hXd⟩ := listed_itemWrapWord h it
    obtain ⟨y₀, h₀, e₀⟩ := cden_firstCupsC h hX hXd
    obtain ⟨y', h', e'⟩ := cden_wrapCupsC h rest h₀ e₀
    have hw : wrapsWord Cat ws rest ++ itemWrapWord Cat ws it =
        Cat.pws ws (dualPorts (Cat.ports ws c.1)) := by
      rw [pws_dualPorts_eq, ← discLetters, dualWord_discLetters_eq_wrapsWord, hc]
      simp [wrapsWord, List.reverse_cons, List.flatMap_append]
    rw [hw] at e'
    have hL : Cat.Listed (Cat.pws ws (dualPorts (Cat.ports ws c.1))) := h.pws _
    have hL' : Cat.Listed (WordNode.dualWord (Cat.pws ws (dualPorts (Cat.ports ws c.1)))) := by
      rw [pws_dualPorts_eq, dualWord_dualWord_v]; exact h.pws _
    have h'' := CDen.of_eqOn h' e' (h.dfits (by rw [e'.1]; simp [NVal.cupOf]))
      (h.dfits (by rw [e'.2.1]; simp [NVal.cupOf, hL, hL']))
    exact freeOK_plus_of_cden (plusVarCount_cupPorts Cat ws _)
      (plusVarCount_wrapCupsC Cat ws _ rest (plusVarCount_firstCupsC Cat ws _)) (cden_cupPorts h _) h''
  · have hY2 : Cat.Listed (discLetters Cat ws c.2) := h.pws _
    have hR : Cat.Listed (discLetters Cat ws c.2 ++ discLetters Cat ws c.1) := by simp [hY, hY2]
    have c1 := cden_tensor (cden_capPorts h (Cat.ports ws c.1)) (cden_idPorts h (Cat.ports ws c.2 ++ Cat.ports ws c.1))
    rw [pws_append'] at c1
    have c2 := cden_tensor (cden_idL h (W := []) (by simp))
      (cden_tensor (cden_capLeaves h hY) (cden_idL h hR))
    have e := tensor_idOn_nil_eqOn (d := dimE)
      (NVal.tensor (NVal.capOf (discLetters Cat ws c.1)) (NVal.idOn (discLetters Cat ws c.2 ++ discLetters Cat ws c.1)))
    have c2' := CDen.of_eqOn c2 e (h.dfits (by simp [NVal.tensor, NVal.idOn, NVal.capOf, hY, hYd, hR]))
      (h.dfits (by simp [NVal.tensor, NVal.idOn, NVal.capOf, hR]))
    exact freeOK_plus_of_cden (plusVarCount_rotCapT Cat ws c) (plusVarCount_rotPairC Cat ws c) c1 c2'

end Plus

end SymPlGH.Paper.Section14Record
