module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveFinal
public import SymPlGH.Even.Direct.Lifted.LiftedRouteReads

/-!
# The oracle turn tuple of a terminal state is compatible at the lifts on `Z_*`

Lemmas 14.34, 14.36 and 14.37 (Section 12), read in the labelled frame of
Lemma 14.24. A substitution that evaluates as other frame values keeps a state in order at the
lifts (`stateOK_substWL`), so the nodes of a terminal state are in order when every node is, with its frames local, at
the admissible values shifted by its base (`stateNodesW_inL`). At a tuple of the text with a compatible turn tuple at
the right lift `1` (the domain `Z_*`), the carried positions of the compiled expression hold, from the live invariant
(`liveCarried_fullL`). The invariant in order then makes the oracle turn tuple compatible at that tuple
(`oracleCompat_ZL`): the compatibility of the oracle is asked only on `Z_*`, as the vanishing of the record off `Z_*`
allows (Lemma 14.34).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section SubstState

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {hr : ∀ a, RT.readerCount a ≤ d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {P : DecoProgram} {mr : MemberReading R₀ RT}
  {Adm Adm' : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop}
  {wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT}
  {pl : H → ℕ × Bool → mr.Lift} {segs : ℕ → List (ℕ × Bool)} {addr : ℕ → ℕ}
  {Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop}
  {Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop}

/-- **A substitution that evaluates as other frame values keeps a state in order at the lifts** (as
`stateOK_substWR`), from the values admissible before the substitution to those that the substitution takes to them,
at the lift of the state. -/
theorem stateOK_substWL (f : AccTerm → AccTerm) (g : (ℕ → mr.M) → ℕ → mr.M)
    (hfg : ∀ leaf fr c, (f c).eval leaf fr = c.eval leaf (g fr))
    (hAdm : ∀ ρ c leaf fr, Adm' ρ c leaf fr → Adm ρ c leaf (g fr)) {row : List (ℕ × Bool)}
    {x : NodeWG R₀.signature R₀} {ρ : H}
    (hx : ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr ρ row x) :
    ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm' wv pl segs addr
      Rd Cr ρ row (substW f x) := by
  obtain ⟨lx, kx, bx, ox, Fx, Hx⟩ := hx
  have e : ∀ ρ leaf fr, nodeOL mr outP wv ρ leaf fr (substW f x) = nodeOL mr outP wv ρ leaf (g fr) x := by
    intro ρ leaf fr
    funext k
    simp only [nodeOL]
    rw [nodeO_substW f g hfg x leaf fr]
    rfl
  refine ⟨forall₂_map_runs segs f lx, ⟨by simpa [substW, List.map_map, Function.comp_def] using kx.1,
    fun t ht => ?_⟩, fun e' he' => ?_, ox, fun leaf fr hA => ?_, fun leaf fr y hA hR hC => ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact kx.2 t' ht'
  · obtain ⟨e'', he'', rfl⟩ := List.mem_map.mp he'
    exact bx e'' he''
  · show OracleFitsL _ _ _ _ _ ρ x.1 0
    rw [e]
    exact Fx leaf (g fr) (hAdm _ _ _ _ hA)
  have hC' : ∀ e ∈ x.2.2.2, Cr ρ x.1 y e.2.1 e.2.2 (e.1.eval leaf (g fr)) := fun e he => by
    have := hC (f e.1, e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)
    rwa [hfg] at this
  obtain ⟨cx, lfx, px⟩ := Hx leaf (g fr) y (hAdm _ _ _ _ hA) hR hC'
  have hden : rowDenL mr P outP addr pl segs ρ row (substW f x).2.1 (AccTerm.eval leaf fr) =
      rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf (g fr)) :=
    rowDenL_map mr P outP addr pl segs ρ f _ _ (fun a => hfg leaf fr a) row x.2.1
  show T.StrandCompatibleCL _ _ _ _ _ _ _ _ _ _ _ _ ρ x.1 y _ [] ∧ _ ∧ _
  rw [e, hden]
  exact ⟨cx, lfx, px⟩

end SubstState

section TerminalL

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
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [Xr.letterOf a, Xr.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (D₀ : DecoReading R₀) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : H → ℕ × Bool → mr.Lift) (rd : MacroState → ℕ × Bool → List Bool) (rr : MacroState → ℕ × Bool → ℕ → ℕ)
  (cl : H → ℕ × ℕ × Bool → mr.M → mr.Lift)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)

/-- **The nodes of a terminal state are in order at their lifts `lam`** when every node is in order at the lift of its
row with its frames local, at the admissible values shifted by its base (`nodeFrameBase`). -/
theorem stateNodesW_inL (p : MacroState) (lam : List (ℕ × Bool) → H)
    (hnodes : ∀ i (hi : i < p.1.2.2.length), inLen (compressWords progOf addrOf p)
      (nodeExprReadsC Xr NT TR progOf addrOf raOf capOf p p.1.2.2[i]) = 0 ∧
      ElimStateOKL T hreaders code hr act inProgram outP Xr (compressWords progOf addrOf p) letterCup couponOutL carries tabC
        tabF (compressDeco progOf addrOf p) mr (AdmShift mr Adm (nodeFrameBase nodePorts p 0 p.1.2.2 i)) wv pl (segsOf
        p)
        (addrOf p) Rd Cr
        (lam p.1.2.2[i].2) p.1.2.2[i].2 (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p
        p.1.2.2[i])) :
    ∀ n ∈ stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p,
      StateInL T hreaders code hr act inProgram outP Xr (compressWords progOf addrOf p) letterCup couponOutL carries tabC tabF
        (compressDeco progOf addrOf p) mr Adm wv pl (segsOf p) (addrOf p) Rd Cr (lam n.1) n := by
  intro n hn
  obtain ⟨i, hi, rfl⟩ := mem_nodesFrom_idx Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p 0 _ n
    hn
  have h := hnodes i hi
  generalize nodeFrameBase nodePorts p 0 p.1.2.2 i = b at h ⊢
  exact ⟨h.1, stateOK_substWL (AccTerm.shiftFrame b) (fun fr j => fr (j + b))
    (fun leaf fr c => AccTerm.eval_shiftFrame leaf fr b c) (fun ρ c leaf fr hA => ⟨fr, hA, rfl⟩) h.2⟩

/-- **The oracle turn tuple of a terminal state is compatible at the lift one, from its carried positions**
(Lemmas 14.24, 14.34, 14.36 and 14.37): at admissible values of the leaves and the frames reading a tuple
`y` at the lift one, at which the carried positions of the compiled state hold (`hC`, from `liveCarried_fullL` on
`Z_*`), the turn tuple of the oracle of the compiled state is compatible there. From the nodes in order at their lifts
in the elimination (`elimLift`), with distinct ports and composing permutations of words, the hypotheses of the steps,
the caps at the ports of the ribbons read, and at every cap the agreement of the paired runs and the read entries. -/
theorem oracleCompat_ZLC (p : MacroState) (terminal : TerminalState TR p)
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
    T.StrandCompatibleCL hreaders code act inProgram outP Xr (compressWords progOf addrOf p) letterCup couponOutL carries tabC
      tabF 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y
      (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv 1 leaf fr
        (finalW Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p))
        (compressReplayC Xr NT TR progOf addrOf raOf capOf p) 0) [] := by
  have hrows : (eliminateW (segsOf p) (progOf p).length (addrOf p) (entOf p) p.1.ribbonNames.length
      (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p)).flatMap Prod.fst = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro x hx
    have hm := List.mem_map_of_mem (f := mapSnd Prod.fst) hx
    rw [eliminateW_map, stateNodesW_map] at hm
    exact rows_eliminate_terminal (R := R₀) TR p terminal _ _ _ _ hm
  have hF := finalW_fst Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p
  have e2 : (closeNodesW (progOf p).length (eliminateW (segsOf p) (progOf p).length (addrOf p) (entOf p)
      p.1.ribbonNames.length (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p))) =
      finalW Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p := rfl
  have key := compat_finalL hyp (rd := rd p) p.1.ribbonNames.length _ hnd
    (stateNodesW_capsRead Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried letterCup p capN)
    (permsL_stateNodesW (inProgram := inProgram) (outP := outP) (Xr := Xr) (NT := NT) (TR := TR)
        (progOf := progOf) (addrOf := addrOf) (raOf := raOf) (capOf := capOf) (nodePorts := nodePorts)
        (nodeTurns := nodeTurns) (nodeCarried := nodeCarried) p hperm)
    (stateNodesW_inL Xr NT TR progOf addrOf raOf capOf segsOf nodePorts nodeTurns nodeCarried T hreaders code hr act
      inProgram outP letterCup couponOutL carries tabC tabF mr Adm wv pl Rd Cr p _ hnodes)
    hag hrows leaf fr y (by rw [e2, hF]; exact hA) (by rw [e2, hF]; exact hR)
    (by rw [e2, hF]; exact hC)
  rw [e2, hF] at key
  exact key

end TerminalL

end SymPlGH.Record.Direct
