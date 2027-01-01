module

public import SymPlGH.Even.Direct.Lifted.LiftedElimInputsRun
public import SymPlGH.Even.Direct.Lifted.LiftedTerminalCompat

/-!
# The inputs of the transports of a terminal state at the lifts on `Z_*`

Lemmas 14.34, 14.36 and 14.37 (the decorated input words of the transports: the forward replay keeps the origin and the
transported position of every surviving old letter), read in the labelled frame of
Lemma 14.24. The nodes of a state are run twice, with the oracle values
of their word nodes and with the inputs of their transports, in pairs over the same vertices (`nodesFromPW`). When every
node is in order and every pair of nodes is in order for the inputs at its lift in the elimination (Lemma 14.24), with
its frames local, the carried positions at the input of every transport of the compiled expression, at a tuple of the
text with a compatible turn tuple at the lift one (the domain `Z_*`), are the inputs of the run on the inputs read at
the lifts (`inputsFlow_ZL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section TerminalInputsL

variable {K : Type} [Field K] [StarRing K] {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (Xr : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (TR : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (capOf : MacroState → ℕ → CExpr R₀.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns nodeInputs : MacroState → MacroVertex → List (ℕ × DecoSel R₀ AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))

/-- **The pairs of instrumented nodes of a list of vertices**: every vertex with its row and its node run with the
oracle values and with the inputs, the frames placed after `base` runs. -/
def nodesFromPW (p : MacroState) : ℕ → List MacroVertex →
    List (List (ℕ × Bool) × (NodeWG R₀.signature R₀ × NodeWG R₀.signature R₀))
  | _, [] => []
  | base, v :: vs =>
      (v.2, (substW (AccTerm.shiftFrame base)
          (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v),
        substW (AccTerm.shiftFrame base)
          (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeInputs nodeCarried p v))) ::
      nodesFromPW p (base + ((nodePorts p v).map List.length).sum) vs

/-- The paired starting nodes project to the first components. -/
theorem nodesFromPW_fst (p : MacroState) : ∀ (base : ℕ) (vs : List MacroVertex),
    (nodesFromPW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeInputs nodeCarried p base vs).map
        (mapSnd Prod.fst) =
      nodesFrom Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p base vs
  | _, [] => rfl
  | base, v :: vs => by
      rw [nodesFromPW, List.map_cons, nodesFromPW_fst p _ vs]
      rfl

/-- The paired starting nodes project to the second components. -/
theorem nodesFromPW_snd (p : MacroState) : ∀ (base : ℕ) (vs : List MacroVertex),
    (nodesFromPW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeInputs nodeCarried p base vs).map
        (mapSnd Prod.snd) =
      nodesFrom Xr NT TR progOf addrOf raOf capOf nodePorts nodeInputs nodeCarried p base vs
  | _, [] => rfl
  | base, v :: vs => by
      rw [nodesFromPW, List.map_cons, nodesFromPW_snd p _ vs]
      rfl

/-- **A pair of nodes of a list of vertices sits after the frames of the vertices before it.** -/
theorem mem_nodesFromPW_idx (p : MacroState) : ∀ (base : ℕ) (vs : List MacroVertex) z,
    z ∈ nodesFromPW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeInputs nodeCarried p base vs →
      ∃ i, ∃ h : i < vs.length, z = (vs[i].2,
        (substW (AccTerm.shiftFrame (nodeFrameBase nodePorts p base vs i))
          (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p vs[i]),
        substW (AccTerm.shiftFrame (nodeFrameBase nodePorts p base vs i))
          (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeInputs nodeCarried p vs[i])))
  | _, [], _, h => absurd h List.not_mem_nil
  | base, v :: vs, z, h => by
      simp only [nodesFromPW, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0, Nat.succ_pos _, rfl⟩
      · obtain ⟨i, hi, e⟩ := mem_nodesFromPW_idx p _ vs z h
        have hb : nodeFrameBase nodePorts p (base + ((nodePorts p v).map List.length).sum) vs i =
            nodeFrameBase nodePorts p base (v :: vs) (i + 1) := by
          simp [nodeFrameBase, List.take_succ_cons, Nat.add_assoc]
        refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
        rw [e, hb]
        rfl

variable (nodeMarks : MacroState → MacroVertex → StartMarks)
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [Xr.letterOf a, Xr.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (trLabel : ℕ) (D₀ : DecoReading R₀) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv iv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT) (U : SelWord RT → TSel R₀.readerCount)
  (pl : H → ℕ × Bool → mr.Lift) (rd : MacroState → ℕ × Bool → List Bool) (rr : MacroState → ℕ × Bool → ℕ → ℕ)
  (cl : H → ℕ × ℕ × Bool → mr.M → mr.Lift)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)

/-- **The inputs of the transports of a terminal state at the lift one** (Lemmas 14.24, 14.34, 14.36 and 14.37): at
a tuple `y` of the text read by admissible values of the leaves and the frames at which the carried positions of the
compiled state hold (on `Z_*` by `liveCarried_fullL`), the carried positions at the input of every transport of the
compiled expression, at the oracle turn tuple of the compiled state, are the inputs of the compiled state run on the
inputs, read at the lifts of the word nodes. From the hypotheses of `oracleCompat_ZLC` (the carried positions of the
compiled state, `liveCarried_fullL`) and every pair of nodes in order for the inputs at its lift in the elimination
(`elimLift`), with its frames local. -/
theorem inputsFlow_ZL (p : MacroState) (terminal : TerminalState TR p)
    (hyp : StepHypsL T code act inProgram outP Xr (compressWords progOf addrOf p) (compressDeco progOf addrOf p) mr Adm wv pl
      (segsOf p) (progOf p).length (addrOf p) cl Rd Cr)
    (capN : CapsRead Xr (compressWords progOf addrOf p) letterCup (addrOf p) (p.1.2.2.flatMap (·.2)))
    (hnodes : ∀ i (hi : i < p.1.2.2.length), inLen (compressWords progOf addrOf p)
      (nodeExprReadsC Xr NT TR progOf addrOf raOf capOf p p.1.2.2[i]) = 0 ∧
      ElimStateOKL T hreaders code hr act inProgram outP Xr (compressWords progOf addrOf p) letterCup couponOutL carries tabC
        tabF (compressDeco progOf addrOf p) mr (AdmShift mr Adm (nodeFrameBase nodePorts p 0 p.1.2.2 i)) wv pl (segsOf
        p)
        (addrOf p) Rd Cr
        (elimLift T Xr (compressWords progOf addrOf p) (segsOf p) (progOf p).length (addrOf p) (entOf p)
          p.1.ribbonNames.length (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p)
          p.1.2.2[i].2)
        p.1.2.2[i].2 (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p p.1.2.2[i]))
    (hnodesI : ∀ i (hi : i < p.1.2.2.length),
      ElimInputsOKL T hreaders code hr act inProgram outP Xr (compressWords progOf addrOf p) letterCup couponOutL carries
        tabF trLabel mr (AdmShift mr Adm (nodeFrameBase nodePorts p 0 p.1.2.2 i)) wv iv U Rd Cr
        (elimLift T Xr (compressWords progOf addrOf p) (segsOf p) (progOf p).length (addrOf p) (entOf p)
          p.1.ribbonNames.length (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p)
          p.1.2.2[i].2)
        (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p p.1.2.2[i])
        (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeInputs nodeCarried p p.1.2.2[i]))
    (hperm : ∀ v ∈ p.1.2.2, PermsL inProgram outP (nodeExprReadsC Xr NT TR progOf addrOf raOf capOf p v))
    (hnd : ((stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p).flatMap Prod.fst).Nodup)
    (hag : AgreeAllL T outP Xr (compressWords progOf addrOf p) (compressDeco progOf addrOf p) mr Adm pl (segsOf p)
      (progOf p).length (addrOf p) (entOf p) cl (rd p) p.1.ribbonNames.length
      (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p))
    (leaf fr : ℕ → mr.M) (y : List (Fin d))
    (hA : Adm 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p) leaf fr)
    (hR : Rd 1 leaf (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y)
    (hC : ∀ e ∈ (finalW Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p).2.2.2,
      Cr 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y e.2.1 e.2.2 (e.1.eval leaf fr)) :
    T.FlowInputsL hreaders code act inProgram outP Xr (compressWords progOf addrOf p) letterCup couponOutL carries tabF
      trLabel (fun j => U (nodeOL mr outP iv 1 leaf fr
        (finalW Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeInputs nodeCarried p) j)) 1
      (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y
      (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv 1 leaf fr
        (finalW Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p))
        (compressReplayC Xr NT TR progOf addrOf raOf capOf p) 0) 0 [] := by
  have hrows : (eliminateW (segsOf p) (progOf p).length (addrOf p) (entOf p) p.1.ribbonNames.length
      (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p)).flatMap Prod.fst = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro x hx
    have hm := List.mem_map_of_mem (f := mapSnd Prod.fst) hx
    rw [eliminateW_map, stateNodesW_map] at hm
    exact rows_eliminate_terminal (R := R₀) TR p terminal _ _ _ _ hm
  set Z := nodesFromPW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeInputs nodeCarried p 0 p.1.2.2
    with hZ
  have h1 : Z.map (mapSnd Prod.fst) =
      stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p :=
    nodesFromPW_fst Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeInputs nodeCarried p 0 _
  have h2 : Z.map (mapSnd Prod.snd) =
      stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeInputs nodeCarried p :=
    nodesFromPW_snd Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeInputs nodeCarried p 0 _
  have hndZ : (Z.flatMap Prod.fst).Nodup := by
    rw [← flatMap_mapSnd (g := Prod.fst), h1]; exact hnd
  have hcZ : ∀ z ∈ Z, CapsRead Xr (compressWords progOf addrOf p) letterCup (addrOf p) z.1 := by
    intro z hz q hq
    obtain ⟨i, hi, rfl⟩ :=
      mem_nodesFromPW_idx Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeInputs nodeCarried p 0 _ z hz
    exact capN q (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, hq⟩)
  have hpZ : ∀ z ∈ Z, PermsL inProgram outP (mapSnd Prod.fst z).2.1 := by
    intro z hz
    have hm := List.mem_map_of_mem (f := mapSnd Prod.fst) hz
    rw [h1] at hm
    exact permsL_stateNodesW (inProgram := inProgram) (outP := outP) (Xr := Xr) (NT := NT) (TR := TR)
      (progOf := progOf) (addrOf := addrOf) (raOf := raOf) (capOf := capOf) (nodePorts := nodePorts)
      (nodeTurns := nodeTurns) (nodeCarried := nodeCarried) p hperm _ hm
  have hiZ : ∀ z ∈ Z, InPairL T hreaders code hr act inProgram outP Xr (compressWords progOf addrOf p) letterCup couponOutL
      carries tabC tabF trLabel (compressDeco progOf addrOf p) mr Adm wv iv U pl (segsOf p) (addrOf p) Rd Cr
      (elimLift T Xr (compressWords progOf addrOf p) (segsOf p) (progOf p).length (addrOf p) (entOf p)
        p.1.ribbonNames.length (Z.map (mapSnd Prod.fst)) z.1) z := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ :=
      mem_nodesFromPW_idx Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeInputs nodeCarried p 0 _ z hz
    rw [h1]
    have hs := hnodes i hi
    have hI := hnodesI i hi
    generalize nodeFrameBase nodePorts p 0 p.1.2.2 i = b at hs hI ⊢
    exact ⟨⟨hs.1, stateOK_substWL (AccTerm.shiftFrame b) (fun fr j => fr (j + b))
        (fun leaf fr c => AccTerm.eval_shiftFrame leaf fr b c) (fun ρ c leaf fr hA => ⟨fr, hA, rfl⟩) hs.2⟩,
      inputsOK_substWL (AccTerm.shiftFrame b) (fun fr j => fr (j + b))
        (fun leaf fr c => AccTerm.eval_shiftFrame leaf fr b c) (fun ρ c leaf fr hA => ⟨fr, hA, rfl⟩) hI⟩
  have hag' : AgreeAllL T outP Xr (compressWords progOf addrOf p) (compressDeco progOf addrOf p) mr Adm pl (segsOf p)
      (progOf p).length (addrOf p) (entOf p) cl (rd p) p.1.ribbonNames.length (Z.map (mapSnd Prod.fst)) := by
    rw [h1]; exact hag
  have hrows' : (eliminateW (segsOf p) (progOf p).length (addrOf p) (entOf p) p.1.ribbonNames.length
      (Z.map (mapSnd Prod.fst))).flatMap Prod.fst = [] := by
    rw [h1]; exact hrows
  have hF := finalW_fst Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p
  have e1 : closeNodesW (progOf p).length (eliminateW (segsOf p) (progOf p).length (addrOf p) (entOf p)
      p.1.ribbonNames.length (Z.map (mapSnd Prod.fst))) =
      finalW Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p := by
    rw [h1]; rfl
  have e2 : closeNodesW (progOf p).length (eliminateW (segsOf p) (progOf p).length (addrOf p) (entOf p)
      p.1.ribbonNames.length (Z.map (mapSnd Prod.snd))) =
      finalW Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeInputs nodeCarried p := by
    rw [h2]; rfl
  have key := inputs_finalL hyp (rd := rd p) p.1.ribbonNames.length Z hndZ hcZ hpZ hiZ hag' hrows' leaf fr y
    (by rw [e1, hF]; exact hA) (by rw [e1, hF]; exact hR) (by rw [e1, hF]; exact hC)
  rw [e1, e2, hF] at key
  exact key

end TerminalInputsL

end SymPlGH.Record.Direct
