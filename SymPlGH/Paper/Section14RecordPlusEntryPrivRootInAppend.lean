module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRecordRailOracles
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootStrands
public import SymPlGH.Paper.Section14RecordPlusEntryDecoAppend
public import SymPlGH.Evaluation.Odd.Record.LiftedFlowInputs

/-!
# The strands of an expression over a longer program (Section 14.10; Lemmas 14.34 and 14.37)

A compressed expression whose ports stand at nodes of a program (`CExpr.PortsBelow`) reads the program only at the
words of its ports. So over an extension of the program the coordinates of its labels, the lengths of its input words,
the permutations of its input and output words, its top labels, the carried positions of its strands, the compatibility
of the labels with the strands and the carried positions at the inputs of its transports are those over the program
(`wordCoords_append`, `inLen_append`, `inPC_append`, `outPC_append`, `topCL_append`, `flowCL_append`,
`strandCompatibleCL_append`, `flowInputsL_append`), the table clause and the table output of the private expression
reading the program only at the words of the ports of the table (`privTabC_append`, `privTabF_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Coords

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws more : WordProgram)

/-- The arity of the expansion of an expression over an extension of its program. -/
theorem arityC_append (c : CExpr S) (h : c.PortsBelow ws.length) : arityC (ws ++ more) X c = arityC ws X c := by
  unfold arityC
  rw [expandVars_append X ws more c h]

/-- **The coordinates of the labels fixed at the word nodes over an extension of the program.** -/
theorem wordCoords_append {wp wp' : CExpr S → List ℕ} (hw : ∀ J : CExpr S, J.PortsBelow ws.length → wp' J = wp J) :
    ∀ c : CExpr S, c.PortsBelow ws.length → wordCoords (ws ++ more) X wp' c = wordCoords ws X wp c
  | .comp f g, h => by
      simp only [wordCoords]
      rw [wordCoords_append hw f h.1, wordCoords_append hw g h.2, arityC_append X ws more f h.1]
  | .tensor f g, h => by
      simp only [wordCoords]
      rw [wordCoords_append hw f h.1, wordCoords_append hw g h.2, arityC_append X ws more f h.1]
  | .table l s t, h => hw _ h
  | .identity q, h => hw _ h
  | .cup q, h => hw _ h
  | .cap q, h => hw _ h
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl

/-- **The length of the input word over an extension of the program.** -/
theorem inLen_append : ∀ c : CExpr S, c.PortsBelow ws.length → inLen (ws ++ more) c = inLen ws c
  | .comp f _, h => inLen_append f h.1
  | .tensor f g, h => by
      simp only [inLen]
      rw [inLen_append f h.1, inLen_append g h.2]
  | .table _ s _, h => by
      simp only [inLen]
      rw [portWordAt_append ws more h.1]
  | .identity q, h => by
      simp only [inLen]
      rw [portWordAt_append ws more h]
  | .cup _, _ => rfl
  | .cap q, h => by
      simp only [inLen]
      rw [portWordAt_append ws more h]
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl

end Coords

section Letters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws more : WordProgram)

/-- The number of turn slots of a node over an extension of the program. -/
theorem nTurns_append (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (c : CExpr R₀.signature) (h : c.PortsBelow ws.length) :
    nTurns X (ws ++ more) letterCup c = nTurns X ws letterCup c := by
  simp only [nTurns]
  rw [wordCoords_append X ws more (turnCoords_append X letterCup ws more) c h]

/-- The letters at the input of an expression over an extension of its program. -/
theorem inLettersC_append :
    ∀ c : CExpr R₀.signature, c.PortsBelow ws.length → inLettersC X (ws ++ more) c = inLettersC X ws c
  | .comp f _, h => inLettersC_append f h.1
  | .tensor f g, h => by
      simp only [inLettersC]
      rw [inLettersC_append f h.1, inLettersC_append g h.2]
  | .table _ s _, h => by
      simp only [inLettersC]
      rw [portWordAt_append ws more h.1]
  | .identity q, h => by
      simp only [inLettersC]
      rw [portWordAt_append ws more h]
  | .cup _, _ => rfl
  | .cap q, h => by
      simp only [inLettersC]
      rw [portWordAt_append ws more h]
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl

/-- The letters at the output of an expression over an extension of its program. -/
theorem outLettersC_append_ports :
    ∀ c : CExpr R₀.signature, c.PortsBelow ws.length → outLettersC X (ws ++ more) c = outLettersC X ws c
  | .comp _ g, h => outLettersC_append_ports g h.2
  | .tensor f g, h => by
      simp only [outLettersC]
      rw [outLettersC_append_ports f h.1, outLettersC_append_ports g h.2]
  | .table _ _ t, h => by
      simp only [outLettersC]
      rw [portWordAt_append ws more h.2]
  | .identity q, h => by
      simp only [outLettersC]
      rw [portWordAt_append ws more h]
  | .cup q, h => by
      simp only [outLettersC]
      rw [portWordAt_append ws more h]
  | .cap _, _ => rfl
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl

/-- **The permutation of the input word over an extension of the program.** -/
theorem inPC_append (c : CExpr R₀.signature) (h : c.PortsBelow ws.length) :
    EvenProg.inPC T X (ws ++ more) c = EvenProg.inPC T X ws c := by
  unfold EvenProg.inPC
  rw [inLettersC_append X ws more c h]

/-- **The permutation of the output word over an extension of the program.** -/
theorem outPC_append (c : CExpr R₀.signature) (h : c.PortsBelow ws.length) :
    EvenProg.outPC T X (ws ++ more) c = EvenProg.outPC T X ws c := by
  unfold EvenProg.outPC
  rw [outLettersC_append_ports X ws more c h]

end Letters

section Top

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) {m : ℕ} {IP IP' OP OP' : CExpr S → H}
  (hI : ∀ f : CExpr S, f.PortsBelow m → IP' f = IP f) (hO : ∀ f : CExpr S, f.PortsBelow m → OP' f = OP f)

include hI hO in
/-- **The top labels read the permutations of the words only at the subterms.** -/
theorem topCL_append : ∀ c : CExpr S, c.PortsBelow m → ∀ (y : List (Fin d)) (ρ : H),
    topCL code act IP' OP' c y ρ = topCL code act IP OP c y ρ
  | .comp f g, h, y, ρ => by
      simp only [topCL]
      rw [topCL_append f h.1, topCL_append g h.2, hO f h.1, hO g h.2]
  | .tensor f g, h, y, ρ => by
      simp only [topCL]
      rw [topCL_append f h.1, topCL_append g h.2, hO f h.1, hO g h.2, hI f h.1]
  | .occ _, _, _, _ => rfl
  | .read _, _, _, _ => rfl
  | .select _, _, _, _ => rfl
  | .table _ _ _, _, _, _ => rfl
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .cap _, _, _, _ => rfl

end Top

section Flow

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (X : CompressedExpansion R₀.signature) (ws more : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  {IP IP' OP OP' : CExpr R₀.signature → H}
  (hI : ∀ f : CExpr R₀.signature, f.PortsBelow ws.length → IP' f = IP f)
  (hO : ∀ f : CExpr R₀.signature, f.PortsBelow ws.length → OP' f = OP f)
  {tabC tabC' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  (hF : ∀ l (s t : ℕ × Bool), s.1 < ws.length → t.1 < ws.length → tabF' l s t = tabF l s t)

include hI hO hF in
/-- **The carried positions of the strands over an extension of the program.** -/
theorem flowCL_append : ∀ c : CExpr R₀.signature, c.PortsBelow ws.length → ∀ (ρ : H) (y t : List (Fin d))
    (σ : TSel R₀.readerCount),
    T.flowCL hreaders code act IP' OP' X (ws ++ more) letterCup couponOutL tabF' ρ c y t σ =
      T.flowCL hreaders code act IP OP X ws letterCup couponOutL tabF ρ c y t σ
  | .comp f g, h, ρ, y, t, σ => by
      have hw := wordCoords_append X ws more (turnCoords_append X letterCup ws more) f h.1
      simp only [LiftedLetters.flowCL]
      rw [hw, flowCL_append f h.1, flowCL_append g h.2]
  | .tensor f g, h, ρ, y, t, σ => by
      have hw := wordCoords_append X ws more (turnCoords_append X letterCup ws more) f h.1
      simp only [LiftedLetters.flowCL]
      rw [hw, flowCL_append f h.1, flowCL_append g h.2, hO g h.2, hI f h.1, inLen_append ws more f h.1,
        topCL_append code act hI hO g h.2]
  | .table l s t', h, ρ, y, t, σ => by
      simp only [LiftedLetters.flowCL]
      rw [hF l s t' h.1 h.2]
  | .cup q, h, ρ, y, t, σ => by
      simp only [LiftedLetters.flowCL]
      rw [portWordAt_append ws more h]
  | .occ k, h, ρ, y, t, σ => by
      simp only [LiftedLetters.flowCL]
      rw [topCL_append code act hI hO (.occ k) h]
  | .read _, _, _, _, _, _ => rfl
  | .select _, _, _, _, _, _ => rfl
  | .identity _, _, _, _, _, _ => rfl
  | .cap _, _, _, _, _, _ => rfl

include hI hO hF in
/-- **The compatibility of the labels with the strands over an extension of the program.** -/
theorem strandCompatibleCL_append
    (hC : ∀ l (s t : ℕ × Bool), s.1 < ws.length → t.1 < ws.length → tabC' l s t = tabC l s t) :
    ∀ c : CExpr R₀.signature, c.PortsBelow ws.length → ∀ (ρ : H) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
    T.StrandCompatibleCL hreaders code act IP' OP' X (ws ++ more) letterCup couponOutL carries tabC' tabF' ρ c y t σ ↔
      T.StrandCompatibleCL hreaders code act IP OP X ws letterCup couponOutL carries tabC tabF ρ c y t σ
  | .comp f g, h, ρ, y, t, σ => by
      simp only [LiftedLetters.StrandCompatibleCL]
      rw [nTurns_append X ws more letterCup f h.1,
        flowCL_append T hreaders code act X ws more letterCup couponOutL hI hO hF f h.1]
      simp only [strandCompatibleCL_append hC f h.1, strandCompatibleCL_append hC g h.2]
  | .tensor f g, h, ρ, y, t, σ => by
      simp only [LiftedLetters.StrandCompatibleCL]
      rw [nTurns_append X ws more letterCup f h.1, hO g h.2, hI f h.1, inLen_append ws more f h.1,
        topCL_append code act hI hO g h.2]
      simp only [strandCompatibleCL_append hC f h.1, strandCompatibleCL_append hC g h.2]
  | .table l s t', h, ρ, y, t, σ => by
      simp only [LiftedLetters.StrandCompatibleCL]
      rw [hC l s t' h.1 h.2]
  | .cup q, h, ρ, y, t, σ => by
      simp only [LiftedLetters.StrandCompatibleCL]
      rw [portWordAt_append ws more h]
  | .cap q, h, ρ, y, t, σ => by
      simp only [LiftedLetters.StrandCompatibleCL]
      rw [portWordAt_append ws more h, turnCoords_append X letterCup ws more (.cap q) h]
  | .occ _, _, _, _, _, _ => Iff.rfl
  | .read _, _, _, _, _, _ => Iff.rfl
  | .select _, _, _, _, _, _ => Iff.rfl
  | .identity _, _, _, _, _, _ => Iff.rfl

include hI hO hF in
/-- **The carried positions at the inputs of the transports over an extension of the program.** -/
theorem flowInputsL_append (trLabel : ℕ) (inp : ℕ → TSel R₀.readerCount) :
    ∀ c : CExpr R₀.signature, c.PortsBelow ws.length → ∀ (ρ : H) (y t : List (Fin d)) (off : ℕ)
      (σ : TSel R₀.readerCount),
    T.FlowInputsL hreaders code act IP' OP' X (ws ++ more) letterCup couponOutL carries tabF' trLabel inp ρ c y t off
        σ ↔
      T.FlowInputsL hreaders code act IP OP X ws letterCup couponOutL carries tabF trLabel inp ρ c y t off σ
  | .comp f g, h, ρ, y, t, off, σ => by
      simp only [LiftedLetters.FlowInputsL]
      rw [nTurns_append X ws more letterCup f h.1,
        flowCL_append T hreaders code act X ws more letterCup couponOutL hI hO hF f h.1]
      simp only [flowInputsL_append trLabel inp f h.1, flowInputsL_append trLabel inp g h.2]
  | .tensor f g, h, ρ, y, t, off, σ => by
      simp only [LiftedLetters.FlowInputsL]
      rw [nTurns_append X ws more letterCup f h.1, hO g h.2, hI f h.1, inLen_append ws more f h.1,
        topCL_append code act hI hO g h.2]
      simp only [flowInputsL_append trLabel inp f h.1, flowInputsL_append trLabel inp g h.2]
  | .table _ _ _, _, _, _, _, _, _ => Iff.rfl
  | .occ _, _, _, _, _, _, _ => Iff.rfl
  | .read _, _, _, _, _, _, _ => Iff.rfl
  | .select _, _, _, _, _, _, _ => Iff.rfl
  | .identity _, _, _, _, _, _, _ => Iff.rfl
  | .cup _, _, _, _, _, _, _ => Iff.rfl
  | .cap _, _, _, _, _, _, _ => Iff.rfl

end Flow



open Lean Elab Meta Tactic in
/-- `priv_kernel_rfl`: closes an equation `a = a'` by `Eq.refl a`, the identity of the sides left to the kernel. -/
elab "priv_kernel_rfl" : tactic => withMainContext do
  let g ← getMainGoal
  let some (ty, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "priv_kernel_rfl: not an equation"
  let u ← getLevel ty
  g.assign (mkApp2 (mkConst ``Eq.refl [u]) ty a)
  replaceMainGoal []

section Private

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey) (rail : Letter → Bool)
  (tbl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C

set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X R ex) ((plusCore X R ex).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail tbl

open Classical in
/-- The table clause of the private expression at the words `u`, `v` of the ports of a table. -/
def privTabCW (leafL stripL : ℕ → Bool) {d : ℕ} (l : ℕ) (u v : Word) (ρ : Equiv.Perm 𝐕) (τ : List (Fin d))
    (σ : TSel (fun a => (plusRD X R ex).readerCount a)) : Prop :=
  (match (𝐗).table l u v with
    | some e => if h : Expr.Untwisted (𝐓𝐋𝐔).σ e then
        ((𝐓𝐋𝐔).liftSlotLabels (plusTypedImage X R ex) (plusTD_laws X R ex) (𝐡𝐫𝐝) ρ e h τ).isSome else True
    | none => True) ∧
  (leafL l = true → (∀ y ∈ v, plusSm X R ex (plusLo X R ex y) = false) →
    LeafDiag X R ex (u.map (plusLo X R ex)) v.length τ σ) ∧
  (stripL l = true → StripDiagP (RouteCoupons.farWordOf v).length τ)

/-- The table clause of the private expression is the clause at the words of the ports of the table. -/
theorem privTabC_eq_W (leafL stripL : ℕ → Bool) (ws : WordProgram) {d : ℕ} (l : ℕ) (s t : ℕ × Bool) :
    privTabC X R ex rail tbl leafL stripL ws (d := d) l s t =
      privTabCW X R ex rail tbl leafL stripL (d := d) l (portWordAt ws s) (portWordAt ws t) := by
  funext ρ τ σ
  priv_kernel_rfl

/-- **The table clause of the private expression over an extension of the program**, at a table whose ports stand at
nodes of the program. -/
theorem privTabC_append (leafL stripL : ℕ → Bool) (ws more : WordProgram) {d : ℕ} (l : ℕ) (s t : ℕ × Bool)
    (hs : s.1 < ws.length) (ht : t.1 < ws.length) :
    privTabC X R ex rail tbl leafL stripL (ws ++ more) (d := d) l s t =
      privTabC X R ex rail tbl leafL stripL ws (d := d) l s t := by
  rw [privTabC_eq_W, privTabC_eq_W, portWordAt_append ws more hs, portWordAt_append ws more ht]

set_option backward.isDefEq.respectTransparency false in
/-- **The table output of the private expression over an extension of the program**, at a table whose ports stand at
nodes of the program. -/
theorem privTabF_append (ws more : WordProgram) {d : ℕ} (l : ℕ) (s t : ℕ × Bool) (hs : s.1 < ws.length)
    (ht : t.1 < ws.length) :
    privTabF X R ex rail tbl (ws ++ more) (d := d) l s t = privTabF X R ex rail tbl ws (d := d) l s t := by
  funext ρ τ σ
  unfold privTabF LiftedLetters.liftTabF
  rw [portWordAt_append ws more hs, portWordAt_append ws more ht]

end Private

end SymPlGH.Paper.Section14Record
