module

public import SymPlGH.Even.Direct.Lifted.LiftedTerminalInputs
public import SymPlGH.Even.Direct.TD.TDOracleSplit
public import SymPlGH.Even.Direct.Lifted.LiftedElimReads

/-!
# The typed oracle of the route reads a compatible turn tuple on `Z_*`

Lemmas 14.34 and 14.37, read at the typed datum. The route's typed oracle (`tdOracleL` of the oracle
table at the values of the group words, over
`slotLiftsC`) read at the typed reading has the turn tuple of the oracle of the compiled state read at the lifts by the
reader of the typed datum (`oracleTurns_tdOracleL_eq_td`). On `Z_*` that turn tuple is compatible at the right lift `1`
(`oracleCompat_ZL`), so the route's oracle turn tuple is compatible there (`compatZ_routeTD`): the compatibility of
the oracle that the live labellings of the route ask, on the domain `Z_*` (Lemma 14.34). At that turn tuple the
carried positions at the input of every transport are the inputs of the compiled state run on the inputs
(`inputsFlow_ZL`, Lemma 14.34).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {K : Type} [Field K] [StarRing K] {R₀ RT : RecordDatum L} {H : Type} [Group H]
  [Fintype H]
  (Xr : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (TR : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (capOf : MacroState → ℕ → CExpr R₀.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns nodeInputs : MacroState → MacroVertex → List (ℕ × DecoSel R₀ AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (nodeMarks : MacroState → MacroVertex → StartMarks)
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv pvO : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (inProgram outP : CExpr R₀.signature → H)
  (wp : CExpr R₀.signature → List ℕ)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [Xr.letterOf a, Xr.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (Ds : DecoReading R₀) (trLabel : ℕ)
  (ν : ℕ → H)
  (pl : H → ℕ × Bool → H) (rd : MacroState → ℕ × Bool → List Bool) (rr : MacroState → ℕ × Bool → ℕ → ℕ)
  (cl : H → ℕ × ℕ × Bool → RT.Perms ⋊[actHom hτ.act hτ.mul] H → H)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H → Prop)

set_option quotPrecheck false in
local notation "𝒜" => AdmTD hτ outP ν
set_option quotPrecheck false in
local notation "𝒱" => VarReadsL outP (VarReadTD hτ code)
set_option quotPrecheck false in
local notation "PR" p => compressDeco progOf addrOf p
set_option quotPrecheck false in
local notation "wsR" p => compressWords progOf addrOf p
set_option quotPrecheck false in
local notation "𝓡" p => rdTD T lo tl loT hτ pv D₀ untyped hcount (compressDeco progOf addrOf p) κ
set_option quotPrecheck false in
local notation "𝓦" p => tdWordReader T lo tl loT hτ pv D₀ untyped hcount (compressDeco progOf addrOf p) κ Xr
  (compressWords progOf addrOf p) wp outP

/-- **The carried positions of the compiled state of the route hold on `Z_*`**
(Lemmas 14.34 and 14.37): `liveCarried_fullL` at the reader of the typed datum, the admissible values `AdmTD` and the
readings `VarReadsL` of `VarReadTD`, the nodes live at their lifts in the elimination (`elimLift`). -/
theorem compatZ_routeTD_carried (p : MacroState)
    (terminal : TerminalState TR p)
    (hypL : LiveHypsL T code act inProgram outP Xr (wsR p) (PR p) (𝓡 p) 𝒜 pl (segsOf p) (progOf p).length (addrOf p)
      (entOf p) (rr p) 𝒱 Cr)
    (capN : CapsRead Xr (wsR p) letterCup (addrOf p) (p.1.2.2.flatMap (·.2)))
    (hlive : ∀ v ∈ p.1.2.2, ∀ b : ℕ, NodeBase nodePorts p v b → inLen (wsR p) (nodeExprReadsC Xr NT TR progOf addrOf
      raOf capOf p v) = 0 ∧
      LiveStateOKL T hreaders code act inProgram outP Xr (wsR p) letterCup couponOutL carries tabC tabF (PR p) Ds (𝓡 p)
        (AdmShift (𝓡 p) 𝒜 b) pl (segsOf p) (addrOf p) (entOf p) (rd p) (rr p) 𝒱 Cr
        (elimLift T Xr (wsR p) (segsOf p) (progOf p).length (addrOf p) (entOf p) p.1.ribbonNames.length
          (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p) v.2)
        v.2 (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v) (nodeMarks p v))
    (hnd : ((stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p).flatMap Prod.fst).Nodup)
    (hperm : ∀ v ∈ p.1.2.2, PermsL inProgram outP (nodeExprReadsC Xr NT TR progOf addrOf raOf capOf p v))
    (hag : AgreeAllL T outP Xr (wsR p) (PR p) (𝓡 p) 𝒜 pl (segsOf p) (progOf p).length (addrOf p) (entOf p) cl (rd p)
      p.1.ribbonNames.length (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p))
    (hlv : LiveAllL T outP Xr (wsR p) (PR p) (𝓡 p) 𝒜 pl (segsOf p) (progOf p).length (addrOf p) (entOf p) Cr
      p.1.ribbonNames.length (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p))
    (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (y t' : List (Fin d))
    (hA : 𝒜 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p) leaf fr)
    (hR : 𝒱 1 leaf (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y)
    (hS : StartPrem Xr (wsR p) letterCup Ds
      (finalM Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried nodeMarks p).2
      (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y t')
    (ht' : t'.length = nTurns Xr (wsR p) letterCup (compressReplayC Xr NT TR progOf addrOf raOf capOf p))
    (hc' : T.StrandCompatibleCL hreaders code act inProgram outP Xr (wsR p) letterCup couponOutL carries tabC tabF 1
      (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y t' []) :
    ∀ e ∈ (finalW Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p).2.2.2,
      Cr 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y e.2.1 e.2.2 (e.1.eval leaf fr) :=
  liveCarried_fullL Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried nodeMarks T
    hreaders code act inProgram outP letterCup couponOutL carries tabC tabF Ds (𝓡 p) 𝒜 pl rd rr cl 𝒱 Cr p terminal hypL capN
    (fun i hi => hlive _ (List.getElem_mem hi) _ (nodeBase_idx nodePorts p i hi)) hperm hnd hag hlv leaf fr y t'
    hA hR hS ht' hc'

/-- **The route's typed oracle reads a compatible turn tuple, from the carried positions** (Lemmas 14.34 and 14.37): as
`compatZ_routeTD`, at admissible values of the leaves and the frames reading a tuple `y` at the lift one at which the
carried positions of the compiled state hold (`hC`), from `oracleCompat_ZLC` and `inputsFlow_ZL`. -/
theorem compatZ_routeTD_ofCarried [RT.PrincipalReaders]
    (p : MacroState) (I : TDInputs T lo tl loT hτ pv D₀ untyped (PR p) κ st)
    (terminal : TerminalState TR p)
    (hyp : StepHypsL T code act inProgram outP Xr (wsR p) (PR p) (𝓡 p) 𝒜 (𝓦 p) pl (segsOf p) (progOf p).length
      (addrOf p) cl 𝒱 Cr)
    (capN : CapsRead Xr (wsR p) letterCup (addrOf p) (p.1.2.2.flatMap (·.2)))
    (hnodes : ∀ v ∈ p.1.2.2, ∀ b : ℕ, NodeBase nodePorts p v b → inLen (wsR p) (nodeExprReadsC Xr NT TR progOf addrOf
      raOf capOf p v) = 0 ∧
      ElimStateOKL T hreaders code hr act inProgram outP Xr (wsR p) letterCup couponOutL carries tabC tabF (PR p) (𝓡 p)
        (AdmShift (𝓡 p) 𝒜 b) (𝓦 p) pl (segsOf p) (addrOf p) 𝒱 Cr
        (elimLift T Xr (wsR p) (segsOf p) (progOf p).length (addrOf p) (entOf p) p.1.ribbonNames.length
          (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p) v.2)
        v.2 (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v))
    (hnd : ((stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p).flatMap Prod.fst).Nodup)
    (hperm : ∀ v ∈ p.1.2.2, PermsL inProgram outP (nodeExprReadsC Xr NT TR progOf addrOf raOf capOf p v))
    (hag : AgreeAllL T outP Xr (wsR p) (PR p) (𝓡 p) 𝒜 pl (segsOf p) (progOf p).length (addrOf p) (entOf p) cl (rd p)
      p.1.ribbonNames.length (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p))
    (Tm : List (ℕ × DecoSel R₀ ℕ)) (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hTm : ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO =
      nodeO leaf fr (finalW Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p) k)
    (hTyped : TypedRefsLM T lo hτ pv pvO (PR p) st Tm
      (slotLiftsC T Xr (wsR p) wp outP 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p))
      (compressReplayC Xr NT TR progOf addrOf raOf capOf p))
    (hcc : ∀ k < nWord (compressReplayC Xr NT TR progOf addrOf raOf capOf p),
      CupCapFollows T lo (PR p) Xr (wsR p) wp outP
        (keyNodeL outP 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p) k).1
        (keyNodeL outP 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p) k).2 ((Tm.lookup k).getD (.lit [])))
    (y : List (Fin d))
    (hA : 𝒜 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p) leaf fr)
    (hR : 𝒱 1 leaf (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y)
    (hC : ∀ e ∈ (finalW Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p).2.2.2,
      Cr 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y e.2.1 e.2.2 (e.1.eval leaf fr)) :
    T.StrandCompatibleCL hreaders code act inProgram outP Xr (wsR p) letterCup couponOutL carries tabC tabF 1
      (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y
      (oracleTurns hr (decoAlg (typedDecoProgram T lo tl (PR p))
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) (PR p) act κ))
        (tdOracleL T lo hreaders (PR p) (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC T Xr (wsR p) wp outP 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p)))
        (compressReplayC Xr NT TR progOf addrOf raOf capOf p) 0) [] ∧
    ∀ (iv : H → CExpr R₀.signature → DecoSel R₀ (𝓡 p).M → SelWord RT) (U : SelWord RT → TSel R₀.readerCount),
    (∀ v ∈ p.1.2.2, ∀ b : ℕ, NodeBase nodePorts p v b →
      ElimInputsOKL T hreaders code hr act inProgram outP Xr (wsR p) letterCup couponOutL carries tabF trLabel (𝓡 p)
        (AdmShift (𝓡 p) 𝒜 b) (𝓦 p) iv U 𝒱 Cr
        (elimLift T Xr (wsR p) (segsOf p) (progOf p).length (addrOf p) (entOf p) p.1.ribbonNames.length
          (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p) v.2)
        (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v)
        (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeInputs nodeCarried p v)) →
    T.FlowInputsL hreaders code act inProgram outP Xr (wsR p) letterCup couponOutL carries tabF trLabel
      (fun j => U (nodeOL (𝓡 p) outP iv 1 leaf fr
        (finalW Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeInputs nodeCarried p) j)) 1
      (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y
      (oracleTurns hr (decoAlg (typedDecoProgram T lo tl (PR p))
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) (PR p) act κ))
        (tdOracleL T lo hreaders (PR p) (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC T Xr (wsR p) wp outP 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p)))
        (compressReplayC Xr NT TR progOf addrOf raOf capOf p) 0) 0 [] := by
  have hF := finalW_fst Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p
  have hb := oracleTurns_tdOracleL_eq_tdS (hr := hr) T lo tl loT hτ pv pvO D₀ untyped hcount (PR p) κ st Xr (wsR p)
    wp outP I Tm leaf fr (finalW Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p) hTm
    (by rw [hF]; exact hTyped) (by rw [hF]; exact hcc)
  rw [hF] at hb
  rw [hb]
  exact ⟨oracleCompat_ZLC Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried T
    hreaders code hr act inProgram outP letterCup couponOutL carries tabC tabF (𝓡 p) 𝒜 (𝓦 p) pl rd cl 𝒱 Cr p
    terminal hyp capN
    (fun i hi => hnodes _ (List.getElem_mem hi) _ (nodeBase_idx nodePorts p i hi)) hperm hnd hag leaf fr y hA hR hC,
    fun iv U hnodesI =>
    inputsFlow_ZL Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeInputs nodeCarried
    T hreaders code hr act inProgram outP letterCup couponOutL carries tabC tabF trLabel (𝓡 p) 𝒜 (𝓦 p) iv U pl rd cl
    𝒱 Cr p terminal hyp capN
    (fun i hi => hnodes _ (List.getElem_mem hi) _ (nodeBase_idx nodePorts p i hi))
    (fun i hi => hnodesI _ (List.getElem_mem hi) _ (nodeBase_idx nodePorts p i hi)) hperm hnd hag leaf fr y
    hA hR hC⟩

/-- **The route's typed oracle reads a compatible turn tuple on `Z_*`** (Lemmas 14.34 and 14.37): at a terminal state,
at a tuple `y` of the text read by admissible values of the leaves and the frames at which some turn tuple `t'` reading
the starts is compatible at the right lift `1`, the turn tuple of the route's typed oracle, the oracle table `Tm` at the
values `pvO` of the group words of its members typed at the lifts of the turn coordinates and read at the typed reading
with the decorations at `pv`, is compatible at `1`. From
`oracleCompat_ZL` with the reader of the typed datum and `oracleTurns_tdOracleL_eq_tdS`: the oracle table at the values
of the group words of its members is the oracle of the compiled state (`hTm`), its references are typed (`hTyped`) and
its read cups and caps follow their words (`hcc`). The admissible values are those of the typed datum at the frame
twists `ν` (`AdmTD`), and the variables are read as at the route (`VarReadsL` of `VarReadTD`). The nodes are in order
and live at their lifts in the elimination (`elimLift`), their ports distinct and the permutations of their words
composing. Moreover, at every reader `iv` and untyping `U` at which every pair of runs of a node is in order for the
inputs at its lift, at that turn tuple the carried positions at the input of every transport are the words of the run on
the inputs read by `iv` and `U`. The carried positions of the compiled state hold there as well
(`compatZ_routeTD_carried`); the compatibility and the inputs follow from them (`compatZ_routeTD_ofCarried`). -/
theorem compatZ_routeTD [RT.PrincipalReaders] (p : MacroState) (I : TDInputs T lo tl loT hτ pv D₀ untyped (PR p) κ st)
    (terminal : TerminalState TR p)
    (hyp : StepHypsL T code act inProgram outP Xr (wsR p) (PR p) (𝓡 p) 𝒜 (𝓦 p) pl (segsOf p) (progOf p).length
      (addrOf p) cl 𝒱 Cr)
    (hypL : LiveHypsL T code act inProgram outP Xr (wsR p) (PR p) (𝓡 p) 𝒜 pl (segsOf p) (progOf p).length (addrOf p)
      (entOf p) (rr p) 𝒱 Cr)
    (capN : CapsRead Xr (wsR p) letterCup (addrOf p) (p.1.2.2.flatMap (·.2)))
    (hnodes : ∀ v ∈ p.1.2.2, ∀ b : ℕ, NodeBase nodePorts p v b → inLen (wsR p) (nodeExprReadsC Xr NT TR progOf addrOf
      raOf capOf p v) = 0 ∧
      ElimStateOKL T hreaders code hr act inProgram outP Xr (wsR p) letterCup couponOutL carries tabC tabF (PR p) (𝓡 p)
        (AdmShift (𝓡 p) 𝒜 b) (𝓦 p) pl (segsOf p) (addrOf p) 𝒱 Cr
        (elimLift T Xr (wsR p) (segsOf p) (progOf p).length (addrOf p) (entOf p) p.1.ribbonNames.length
          (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p) v.2)
        v.2 (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v))
    (hlive : ∀ v ∈ p.1.2.2, ∀ b : ℕ, NodeBase nodePorts p v b → inLen (wsR p) (nodeExprReadsC Xr NT TR progOf addrOf
      raOf capOf p v) = 0 ∧
      LiveStateOKL T hreaders code act inProgram outP Xr (wsR p) letterCup couponOutL carries tabC tabF (PR p) Ds (𝓡 p)
        (AdmShift (𝓡 p) 𝒜 b) pl (segsOf p) (addrOf p) (entOf p) (rd p) (rr p) 𝒱 Cr
        (elimLift T Xr (wsR p) (segsOf p) (progOf p).length (addrOf p) (entOf p) p.1.ribbonNames.length
          (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p) v.2)
        v.2 (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v) (nodeMarks p v))
    (hnd : ((stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p).flatMap Prod.fst).Nodup)
    (hperm : ∀ v ∈ p.1.2.2, PermsL inProgram outP (nodeExprReadsC Xr NT TR progOf addrOf raOf capOf p v))
    (hag : AgreeAllL T outP Xr (wsR p) (PR p) (𝓡 p) 𝒜 pl (segsOf p) (progOf p).length (addrOf p) (entOf p) cl (rd p)
      p.1.ribbonNames.length (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p))
    (hlv : LiveAllL T outP Xr (wsR p) (PR p) (𝓡 p) 𝒜 pl (segsOf p) (progOf p).length (addrOf p) (entOf p) Cr
      p.1.ribbonNames.length (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p))
    (Tm : List (ℕ × DecoSel R₀ ℕ)) (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hTm : ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO =
      nodeO leaf fr (finalW Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p) k)
    (hTyped : TypedRefsLM T lo hτ pv pvO (PR p) st Tm
      (slotLiftsC T Xr (wsR p) wp outP 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p))
      (compressReplayC Xr NT TR progOf addrOf raOf capOf p))
    (hcc : ∀ k < nWord (compressReplayC Xr NT TR progOf addrOf raOf capOf p),
      CupCapFollows T lo (PR p) Xr (wsR p) wp outP
        (keyNodeL outP 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p) k).1
        (keyNodeL outP 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p) k).2 ((Tm.lookup k).getD (.lit [])))
    (y t' : List (Fin d))
    (hA : 𝒜 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p) leaf fr)
    (hR : 𝒱 1 leaf (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y)
    (hS : StartPrem Xr (wsR p) letterCup Ds
      (finalM Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried nodeMarks p).2
      (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y t')
    (ht' : t'.length = nTurns Xr (wsR p) letterCup (compressReplayC Xr NT TR progOf addrOf raOf capOf p))
    (hc' : T.StrandCompatibleCL hreaders code act inProgram outP Xr (wsR p) letterCup couponOutL carries tabC tabF 1
      (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y t' []) :
    T.StrandCompatibleCL hreaders code act inProgram outP Xr (wsR p) letterCup couponOutL carries tabC tabF 1
      (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y
      (oracleTurns hr (decoAlg (typedDecoProgram T lo tl (PR p))
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) (PR p) act κ))
        (tdOracleL T lo hreaders (PR p) (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC T Xr (wsR p) wp outP 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p)))
        (compressReplayC Xr NT TR progOf addrOf raOf capOf p) 0) [] ∧
    (∀ (iv : H → CExpr R₀.signature → DecoSel R₀ (𝓡 p).M → SelWord RT) (U : SelWord RT → TSel R₀.readerCount),
    (∀ v ∈ p.1.2.2, ∀ b : ℕ, NodeBase nodePorts p v b →
      ElimInputsOKL T hreaders code hr act inProgram outP Xr (wsR p) letterCup couponOutL carries tabF trLabel (𝓡 p)
        (AdmShift (𝓡 p) 𝒜 b) (𝓦 p) iv U 𝒱 Cr
        (elimLift T Xr (wsR p) (segsOf p) (progOf p).length (addrOf p) (entOf p) p.1.ribbonNames.length
          (stateNodesW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p) v.2)
        (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v)
        (nodeW Xr NT TR progOf addrOf raOf capOf nodePorts nodeInputs nodeCarried p v)) →
    T.FlowInputsL hreaders code act inProgram outP Xr (wsR p) letterCup couponOutL carries tabF trLabel
      (fun j => U (nodeOL (𝓡 p) outP iv 1 leaf fr
        (finalW Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeInputs nodeCarried p) j)) 1
      (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y
      (oracleTurns hr (decoAlg (typedDecoProgram T lo tl (PR p))
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) (PR p) act κ))
        (tdOracleL T lo hreaders (PR p) (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC T Xr (wsR p) wp outP 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p)))
        (compressReplayC Xr NT TR progOf addrOf raOf capOf p) 0) 0 []) ∧
    ∀ e ∈ (finalW Xr NT TR progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried p).2.2.2,
      Cr 1 (compressReplayC Xr NT TR progOf addrOf raOf capOf p) y e.2.1 e.2.2 (e.1.eval leaf fr) := by
  have hC := compatZ_routeTD_carried (Xr := Xr) (NT := NT) (TR := TR) (progOf := progOf) (addrOf := addrOf)
    (raOf := raOf) (capOf := capOf) (segsOf := segsOf) (entOf := entOf) (nodePorts := nodePorts)
    (nodeTurns := nodeTurns) (nodeCarried := nodeCarried) (nodeMarks := nodeMarks) (T := T) (lo := lo) (tl := tl)
    (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀) (untyped := untyped) (hcount := hcount) (κ := κ) (code := code)
    (inProgram := inProgram) (outP := outP) (letterCup := letterCup) (couponOutL := couponOutL) (carries := carries) (tabC := tabC)
    (tabF := tabF) (Ds := Ds) (ν := ν) (pl := pl) (rd := rd) (rr := rr) (cl := cl) (Cr := Cr) p terminal hypL capN hlive
    hnd hperm hag hlv leaf fr y t' hA hR hS ht' hc'
  obtain ⟨h1, h2⟩ := compatZ_routeTD_ofCarried (Xr := Xr) (NT := NT) (TR := TR) (progOf := progOf) (addrOf := addrOf)
    (raOf := raOf) (capOf := capOf) (segsOf := segsOf) (entOf := entOf) (nodePorts := nodePorts)
    (nodeTurns := nodeTurns) (nodeInputs := nodeInputs) (nodeCarried := nodeCarried) (T := T) (lo := lo) (tl := tl)
    (loT := loT) (hτ := hτ) (pv := pv) (pvO := pvO) (D₀ := D₀) (untyped := untyped) (hcount := hcount) (κ := κ)
    (st := st) (code := code) (hr := hr) (inProgram := inProgram) (outP := outP) (wp := wp) (letterCup := letterCup)
    (couponOutL := couponOutL) (carries := carries) (tabC := tabC) (tabF := tabF) (trLabel := trLabel) (ν := ν)
    (pl := pl) (rd := rd) (cl := cl) (Cr := Cr) p I terminal hyp capN hnodes hnd hperm hag Tm leaf fr hTm hTyped hcc y
    hA hR hC
  exact ⟨h1, h2, hC⟩

end SymPlGH.Record.Direct
