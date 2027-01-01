module

public import SymPlGH.Paper.Section14RecordPlusEntryLiveLetters
public import SymPlGH.Paper.Section14RecordPlusEntryPublicPlusLegs
public import SymPlGH.Paper.Section14RecordPlusEntryLegAuxKit

/-!
# The labels of the added readers of `D⁺` at a live labelling (Section 14.10, Lemma 14.46;
Lemma 14.37)

At a closed expansion of an expression agreeing with an expression `c₁` except that some identities on a leg are
readers of its letter, a labelling consistent at the root lift with a nonzero record witnesses positions
(`plusPosWit`); the label of an added reader of a letter that is not a colour is then the slot of a text variable of
`c₁` moved along a chain of letters of `c₁` from its reader to the leg (`plusLive_addedReader`). For `D⁺` with readers
on the added legs against `D⁺`, at the leg `k` read backwards, whose letter is old, this is the slot that the leg
prints (`plusLive_bwdLeg`): the chain of `bwdLeg_printed`, in `D⁺`, read at the tuple of `D⁺` that the tuple of `D⁺`
with readers on the added legs restricts to.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))

variable {d : ℕ} (code : (plusTDatum X R ex).Perms ↪ Fin d) (hr : ∀ a, (plusRD X R ex).readerCount a ≤ d)

/-- **The label of an added reader at a live labelling** (Lemmas 14.46 and 14.47;
Lemma 14.37): at a closed expansion of an expression `c₂` agreeing with `c₁` except at added readers, and a labelling
consistent at the root lift, reading the text tuple `y` and the turn tuple `t`, with a nonzero record, the label of
an added reader at the leaf `o` of a letter that is not a colour is the slot of a text variable of `c₁` moved along a
chain of letters of `c₁` from its reader to the letter of the identity at `o`, at the tuple of `c₁` read from `y`. -/
theorem plusLive_addedReader (ws : WordProgram) {c₁ c₂ : CExpr (plusRD X R ex).signature}
    (hrel : ReadSub (plusX X R ex) ws c₁ c₂) {e : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c₂ = some (⟨[], [], e⟩, ps))
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a) e) (y t : List (Fin d))
    (hc : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
      (fun a => (plusRD X R ex).readerCount a) 1 e ℓ)
    (hy : Agrees code hr e ℓ ps y)
    (hw : Agrees code hr e ℓ (wordCoords ws (plusX X R ex) (turnCoords (plusX X R ex) (by exact 𝐜𝐮) ws) c₂) t)
    (hne : plusRecord X R ex e ℓ ≠ 0)
    {x₀ : ℕ × ℕ} {i : ℕ} {s : List (FlowStep × Bool)} {o j : ℕ} {b : Fin (plusRD X R ex).letters}
    (h0 : (x₀, i) ∈ varLetters c₁ 0 0) (hch : LetterChainOK ws (plusPasses ws) c₁ x₀ s (o, 0))
    (hrd : (o, CExpr.read b) ∈ leavesFrom c₂ 0) (hj : ((o, 1), j) ∈ varLetters c₂ 0 0)
    (hb : plusSm X R ex b = false) :
    slotVal y j = chainTransport (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (EvenProg.inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
      (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c₁ (restrictY c₁ c₂ y) s
        (slotVal (restrictY c₁ c₂ y) i) := by
  have hin : inLettersC (plusX X R ex) ws c₂ = [] := (EvenProg.inLettersC_spec (plusX X R ex) ws c₂ hE).symm
  have ht : t.length = nTurns (plusX X R ex) ws (by exact 𝐜𝐮) c₂ := (List.Forall₂.length_eq hw).symm
  have hio : PermsByLetters (EvenProg.inPC (𝐓𝐋𝐔) (plusX X R ex) ws) (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws)
      (plusX X R ex) ws := fun c c' h1 h2 => by
    refine ⟨?_, ?_⟩
    · simp only [EvenProg.inPC, h1]
    · simp only [EvenProg.outPC, h2]
  exact readSub_addedReader_val (plusSm_dual X R ex) hio hrel (letTyped_of_expandVars _ ws c₂ hE)
    (plusTablesPassL X R ex ws (by exact 𝐜𝐮) c₂ hE) (plusCapsReadC X R ex ws (by exact 𝐜𝐮) c₂)
    (plusCrossMask X R ex ws c₂ hE) hin 1 y t (readsRange_of_agrees code hr (plusX X R ex) ws hE ℓ y hy) ht
    (plusPosWit X R ex code hr ws hE ℓ y t hc hy hw hne) h0 hch hrd hj hb

/-- **The label of the reader at a leg read backwards at a live labelling** (Lemmas 14.46 and
14.47; Lemma 14.37): at a closed expansion of `D⁺` with readers on the added legs and a labelling consistent
at the root lift, reading the text tuple `y` and the turn tuple `t`, with a nonzero record, the label of the reader at
the leg `k` read backwards (an old letter, as the strings of the nodes and of the wires of the readouts are words of
old letters) is the slot of a text variable of `D⁺` moved along a chain of letters of `D⁺` from its reader to the
letter of the leg, at the tuple of `D⁺` read from `y`. -/
theorem plusLive_bwdLeg (Cat : PlusCatalogue (plusDataAt X R ex)) (K : RecordKit) (r : Record)
    (hnames : ∀ n, n ∈ Cat.oldNames → n ∈ (routeTable X R).oldLetters) (htr : Cat.TransColour)
    (hcov : r.Covered Cat K) (hold : Cat.OldWords r.program)
    (hwire : ∀ s k, ∀ a ∈ Cat.wl (Cat.readoutWire s k), a.1 ∈ Cat.oldNames)
    {e : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) (Cat.plusProgram r.program)
      (Record.plusWith (P := plusDataAt X R ex) Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2 = some (⟨[], [], e⟩, ps))
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a) e) (y t : List (Fin d))
    (hc : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
      (fun a => (plusRD X R ex).readerCount a) 1 e ℓ)
    (hy : Agrees code hr e ℓ ps y)
    (hw : Agrees code hr e ℓ (wordCoords (Cat.plusProgram r.program) (plusX X R ex)
      (turnCoords (plusX X R ex) (by exact 𝐜𝐮) (Cat.plusProgram r.program))
      (Record.plusWith (P := plusDataAt X R ex) Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2) t)
    (hne : plusRecord X R ex e ℓ ≠ 0)
    {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length)
    {x₀ : ℕ × ℕ} {i : ℕ} {s : List (FlowStep × Bool)}
    (h0 : (x₀, i) ∈ varLetters (Record.plusD (P := plusDataAt X R ex) Cat K r) 0 0)
    (hch : LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD (P := plusDataAt X R ex) Cat K r) x₀ s
      (Record.bwdLegLetter Cat K r k))
    {j : ℕ} (hj : (((Record.bwdLegs Cat K r)[k].1, 1), j) ∈
      varLetters (Record.plusWith (P := plusDataAt X R ex) Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2 0 0) :
    slotVal y j = chainTransport (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (EvenProg.inPC (𝐓𝐋𝐔) (plusX X R ex) (Record.tws Cat K r))
      (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) (Record.tws Cat K r)) (plusX X R ex) (Record.tws Cat K r) 1
        (Record.plusD (P := plusDataAt X R ex) Cat K r)
        (restrictY (Record.plusD (P := plusDataAt X R ex) Cat K r)
          (Record.plusWith (P := plusDataAt X R ex) Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2 y) s
        (slotVal (restrictY (Record.plusD (P := plusDataAt X R ex) Cat K r)
          (Record.plusWith (P := plusDataAt X R ex) Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2 y) i) := by
  obtain ⟨a, ha, hrd⟩ := bwdLeg_read_addStarts Cat K r (Record.runStarts Cat K r) htr hcov hold hwire hk
  have hlet : Record.bwdLegLetter Cat K r k = ((Record.bwdLegs Cat K r)[k].1, 0) := by
    simp [Record.bwdLegLetter, List.getElem?_eq_getElem hk]
  rw [hlet] at hch
  exact plusLive_addedReader X R ex code hr (Cat.plusProgram r.program) (readSub_plusD_addStarts Cat K r htr hcov)
    hE ℓ y t hc hy hw hne h0 hch hrd hj (plusSm_old X R ex (hnames _ ha))

end SymPlGH.Paper.Section14Record
