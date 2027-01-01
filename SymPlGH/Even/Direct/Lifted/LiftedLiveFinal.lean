module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveLift
public import SymPlGH.Even.Direct.Replay.ReplayLiveFinal

/-!
# The carried positions of the compiled expression of a terminal state at the lifts

Lemma 14.34, read in the labelled frame. A substitution of the members that evaluates as other frame
values keeps a state live
at the lifts, admissibility passing to the other values (`liveOK_substWL`). So the nodes of a terminal state with their
starts, their frames placed after those of the earlier nodes, are live when every node is live with its frames local at
the admissible values shifted by its base (`AdmShift`, `stateNodesM_liveL`). The elimination empties every row of a
terminal state, so the compiled state is live at the lift one, and its carried positions hold at every compatible turn
tuple at the lift one reading its starts (`liveCarried_fullL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section SubstL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {P : DecoProgram} {D₀ : DecoReading R₀} {mr : MemberReading R₀ RT}
  {Adm Adm' : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop}
  {pl : H → ℕ × Bool → mr.Lift} {segs : ℕ → List (ℕ × Bool)} {addr : ℕ → ℕ}
  {ent rd : ℕ × Bool → List Bool} {rr : ℕ × Bool → ℕ → ℕ}
  {Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop}
  {Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop}

/-- **A substitution that evaluates as other frame values keeps a state live at the lifts** (as `liveOK_substW`), when
admissibility of the values passes to the other values, at the lift of the state. -/
theorem liveOK_substWL (f : AccTerm → AccTerm) (g : (ℕ → mr.M) → ℕ → mr.M)
    (hf : ∀ leaf fr c, (f c).eval leaf fr = c.eval leaf (g fr))
    (hAdm : ∀ ρ c leaf fr, Adm' ρ c leaf fr → Adm ρ c leaf (g fr)) {row : List (ℕ × Bool)}
    {x : NodeWG R₀.signature R₀} {ρ : H} {mk : StartMarks}
    (hx : LiveStateOKL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs
      addr ent rd rr Rd Cr ρ row x mk) :
    LiveStateOKL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm' pl segs addr
      ent rd rr Rd Cr ρ row (substW f x) mk := by
  obtain ⟨lx, bx, kx, ox, Hx⟩ := hx
  refine ⟨forall₂_map_runs segs f lx, fun e he => ?_, kx, ox, fun leaf fr y t hA hR hS ht hc => ?_⟩
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact bx e' he'
  obtain ⟨l1, A1, E1, R1⟩ := Hx leaf (g fr) y t (hAdm ρ x.1 leaf fr hA) hR hS ht hc
  have hden : rowDenL mr P outP addr pl segs ρ row (substW f x).2.1 (AccTerm.eval leaf fr) =
      rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf (g fr)) :=
    rowDenL_map mr P outP addr pl segs ρ f _ _ (fun a => hf leaf fr a) row x.2.1
  show _ = _ ∧ _ ∧ (_ → ∀ e ∈ x.2.2.2.map _, Cr ρ x.1 y _ _ _) ∧ _
  rw [hden]
  refine ⟨l1, A1, fun h e he => ?_, R1⟩
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  show Cr ρ x.1 y e'.2.1 e'.2.2 ((f e'.1).eval leaf fr)
  rw [hf]
  exact E1 h e' he'

end SubstL

section FinalL

variable {K : Type} [Field K] [StarRing K] {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (Xr : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (TR : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (capOf : MacroState → ℕ → CExpr R₀.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R₀ AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (nodeMarks : MacroState → MacroVertex → StartMarks)
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [Xr.letterOf a, Xr.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (D₀ : DecoReading R₀) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (pl : H → ℕ × Bool → mr.Lift) (rd : MacroState → ℕ × Bool → List Bool) (rr : MacroState → ℕ × Bool → ℕ → ℕ)
  (cl : H → ℕ × ℕ × Bool → mr.M → mr.Lift)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)

/-- **Admissibility at frames shifted by a base**: the values of the frames of a node placed after `b` frames. -/
def AdmShift (b : ℕ) : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop :=
  fun ρ c leaf fr' => ∃ fr, Adm ρ c leaf fr ∧ fr' = fun j => fr (j + b)

/-- **The nodes of a terminal state are live at their lifts `lam`** when every node is live at the lift of its row with
its frames local, at the admissible values shifted by its base (`nodeFrameBase`). -/
theorem stateNodesM_liveL (p : MacroState) (lam : List (ℕ × Bool) → H)
    (hlive : ∀ i (hi : i < p.1.2.2.length), inLen (compressWords progOf addrOf p)
      (nodeExprReadsC Xr NT TR progOf addrOf raOf capOf p p.1.2.2[i]) = 0 ∧
      LiveStateOKL T hreaders code act inProgram outP Xr (compressWords progOf addrOf p) letterCup couponOutL carries tabC
        tabF (compressDeco progOf addrOf p) D₀ mr (AdmShift mr Adm (nodeFrameBase nodePorts p 0 p.1.2.2 i)) pl (segsOf
        p)
        (addrOf p) (entOf p) (rd p) (rr p)
        Rd Cr (lam p.1.2.2[i].2) p.1.2.2[i].2 (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried
        p p.1.2.2[i])
        (nodeMarks p p.1.2.2[i])) :
    ∀ n ∈ stateNodesM Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p,
      LiveInL T hreaders code act inProgram outP Xr (compressWords progOf addrOf p) letterCup couponOutL carries tabC tabF
        (compressDeco progOf addrOf p) D₀ mr Adm pl (segsOf p) (addrOf p) (entOf p) (rd p) (rr p) Rd Cr (lam n.1)
        n := by
  intro n hn
  obtain ⟨i, hi, rfl⟩ := mem_nodesFromM_idx Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried
    nodeMarks p 0 _ n hn
  have h := hlive i hi
  generalize nodeFrameBase nodePorts p 0 p.1.2.2 i = b at h ⊢
  exact ⟨h.1, liveOK_substWL (AccTerm.shiftFrame b) (fun fr j => fr (j + b))
    (fun leaf fr c => AccTerm.eval_shiftFrame leaf fr b c) (fun ρ c leaf fr hA => ⟨fr, hA, rfl⟩) h.2⟩

/-- **The permutations of the words compose at the nodes of a state** when they compose at the expressions of its
vertices. -/
theorem permsL_stateNodesW (p : MacroState)
    (hperm : ∀ v ∈ p.1.2.2, PermsL inProgram outP (nodeExprReadsC Xr NT TR progOf addrOf raOf capOf p v)) :
    ∀ n ∈ stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p, PermsL inProgram outP n.2.1 := by
  intro n hn
  have hm := List.mem_map_of_mem (f := mapSnd Prod.fst) hn
  rw [stateNodesW_map] at hm
  unfold drawingNodes at hm
  obtain ⟨v, hv, hvn⟩ := List.mem_map.mp hm
  have e : nodeExprReadsC Xr NT TR progOf addrOf raOf capOf p v = n.2.1 := congrArg Prod.snd hvn
  rw [← e]
  exact hperm v hv

/-- **The carried positions of the compiled expression of a terminal state hold at the lift one** at every compatible
turn tuple at the lift one reading its starts (as `liveCarried_full`; Lemma 14.34): from the nodes live
at their lifts in the elimination (`elimLift`), with distinct ports, the hypotheses of the live steps, the caps at the
ports of the ribbons read, the permutations of the words of the nodes composing, and at every cap of the elimination the
agreement of the paired runs (`AgreeAllL`) and the read entries (`LiveAllL`). -/
theorem liveCarried_fullL (p : MacroState) (terminal : TerminalState TR p)
    (hyp : LiveHypsL T code act inProgram outP Xr (compressWords progOf addrOf p) (compressDeco progOf addrOf p) mr Adm pl
      (segsOf p) (progOf p).length (addrOf p) (entOf p) (rr p) Rd Cr)
    (capN : CapsRead Xr (compressWords progOf addrOf p) letterCup (addrOf p) (p.1.2.2.flatMap (·.2)))
    (hlive : ∀ i (hi : i < p.1.2.2.length), inLen (compressWords progOf addrOf p)
      (nodeExprReadsC Xr NT TR progOf addrOf raOf capOf p p.1.2.2[i]) = 0 ∧
      LiveStateOKL T hreaders code act inProgram outP Xr (compressWords progOf addrOf p) letterCup couponOutL carries tabC
        tabF (compressDeco progOf addrOf p) D₀ mr (AdmShift mr Adm (nodeFrameBase nodePorts p 0 p.1.2.2 i)) pl (segsOf
        p)
        (addrOf p) (entOf p) (rd p) (rr p)
        Rd Cr (elimLift T Xr (compressWords progOf addrOf p) (segsOf p) (progOf p).length (addrOf p) (entOf p)
          p.1.ribbonNames.length (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p)
          p.1.2.2[i].2)
        p.1.2.2[i].2 (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p p.1.2.2[i]) (nodeMarks
        p p.1.2.2[i]))
    (hperm : ∀ v ∈ p.1.2.2, PermsL inProgram outP (nodeExprReadsC Xr NT TR progOf addrOf raOf capOf p v))
    (hnd : ((stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p).flatMap Prod.fst).Nodup)
    (hag : AgreeAllL T outP Xr (compressWords progOf addrOf p) (compressDeco progOf addrOf p) mr Adm pl (segsOf p)
      (progOf p).length (addrOf p) (entOf p) cl (rd p) p.1.ribbonNames.length
      (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p))
    (hlv : LiveAllL T outP Xr (compressWords progOf addrOf p) (compressDeco progOf addrOf p) mr Adm pl (segsOf p)
      (progOf p).length (addrOf p) (entOf p) Cr p.1.ribbonNames.length
      (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p))
    (leaf fr : ℕ → mr.M) (y t : List (Fin d))
    (hA : Adm 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p) leaf fr)
    (hR : Rd 1 leaf (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y)
    (hS : StartPrem Xr (compressWords progOf addrOf p) letterCup D₀
      (finalM Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried nodeMarks p).2
      (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y t)
    (ht : t.length = nTurns Xr (compressWords progOf addrOf p) letterCup
      (compressReplayC Xr NT TR progOf addrOf raOf capOf p))
    (hc : T.StrandCompatibleCL hreaders code act inProgram outP Xr (compressWords progOf addrOf p) letterCup couponOutL
      carries tabC tabF 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y t []) :
    ∀ e ∈ (finalW Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p).2.2.2,
      Cr 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y e.2.1 e.2.2 (e.1.eval leaf fr) := by
  have hmap : (stateNodesM Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p).map
      (mapSnd Prod.fst) = stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p :=
    nodesFromM_map Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p 0 _
  have hcr : ∀ n ∈ stateNodesM Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p,
      CapsRead Xr (compressWords progOf addrOf p) letterCup (addrOf p) n.1 := by
    intro n hn
    obtain ⟨v, hv, b, rfl⟩ := mem_nodesFromM Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried
      nodeMarks p 0 _ n hn
    exact fun q hq => capN q (List.mem_flatMap.mpr ⟨v, hv, hq⟩)
  have hrows : (eliminateM (segsOf p) (entOf p) (progOf p).length (addrOf p) p.1.ribbonNames.length
      (stateNodesM Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p)).flatMap Prod.fst =
      [] := by
    rw [List.flatMap_eq_nil_iff]
    intro x hx
    have hm := List.mem_map_of_mem (f := mapSnd Prod.fst) hx
    rw [eliminateM_map, hmap] at hm
    have hm' := List.mem_map_of_mem (f := mapSnd Prod.fst) hm
    rw [eliminateW_map, stateNodesW_map] at hm'
    exact rows_eliminate_terminal (R := R₀) TR p terminal _ _ _ _ hm'
  have hfin : LiveInL T hreaders code act inProgram outP Xr (compressWords progOf addrOf p) letterCup couponOutL carries tabC
      tabF (compressDeco progOf addrOf p) D₀ mr Adm pl (segsOf p) (addrOf p) (entOf p) (rd p) (rr p) Rd Cr
      1 ([], finalM Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried nodeMarks p) :=
    liveIn_finalL hyp p.1.ribbonNames.length _
      (by rw [← flatMap_fst_mapSnd Prod.fst, hmap]; exact hnd) hcr
      (fun n hn => permsL_stateNodesW (inProgram := inProgram) (outP := outP) (Xr := Xr) (NT := NT) (TR := TR)
        (progOf := progOf) (addrOf := addrOf) (raOf := raOf) (capOf := capOf) (nodePorts := nodePorts)
        (nodeTurns := nodeTurns) (nodeCarried := nodeCarried) p hperm (mapSnd Prod.fst n)
        (by rw [← hmap]; exact List.mem_map_of_mem hn))
      (by rw [hmap]
          exact stateNodesM_liveL Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried
            nodeMarks T hreaders code act inProgram outP letterCup couponOutL carries tabC tabF D₀ mr Adm pl rd rr Rd Cr p _
            hlive)
      (by rw [hmap]; exact hag) (by rw [hmap]; exact hlv) hrows
  have hF := finalM_fst Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried nodeMarks p
  have hc1 : (finalM Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried nodeMarks p).1.1 =
      compressReplayC Xr NT TR progOf addrOf raOf capOf p := by
    rw [hF, finalW_fst]
  have key := carried_of_liveInL hfin leaf fr y t (by rw [hc1]; exact hA)
    (by rw [hc1]; exact hR)
    (by rw [hc1]; exact hS) (by rw [hc1]; exact ht) (by rw [hc1]; exact hc)
  intro e he
  have := key e (by rw [hF]; exact he)
  rwa [hc1] at this

end FinalL

end SymPlGH.Record.Direct
