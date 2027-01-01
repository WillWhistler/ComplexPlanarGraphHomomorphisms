module

public import SymPlGH.Paper.Section14RecordPlusEntryPublicPlusReaders

/-!
# The added readers of `D⁺` at a nonzero partial sum (Section 14.10, Lemma 14.46; Lemma 14.37)

A labelling consistent at a lift with a nonzero lifted term witnesses positions (`posWit_of_liftTerm`), as one with a
nonzero lifted record does. At a tuple of `D⁺` with readers on the added legs where its partial sum at the root lift
does not vanish, some labelling agreeing with the tuple has a nonzero lifted term; it is consistent at the root lift,
and reads the turn tuple of its turn coordinates. So the reader at every leg read backwards reads the slot of the start
of a chain of letters of `D⁺` moved along it, at the tuple with the variables of the added readers removed
(`plusLive_bwdLeg_of_liftSum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.LiftedLetters
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

section Main

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {laws : RT.Laws} {sm : Fin R₀.letters → Bool}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {rail : Letter → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d} {hr : ∀ a, R₀.readerCount a ≤ d}
  {carries : Fin R₀.signature.coupons → Bool} {isStrip : ℕ → Bool} {inProgram outP : CExpr R₀.signature → H}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}

/-- **A labelling consistent at a lift with a nonzero lifted term witnesses positions**:
the lifted term of the closed expansion is the left extension of its value at the unit, which vanishes off the witnessed
positions. -/
theorem posWit_of_liftTerm
    (I : T.LiftedStrandInputs laws sm hreaders couponOutL mat A act X ws letterCup letterCap rail code hr carries
      isStrip inProgram outP tabC tabF)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    (hact1 : ∀ t, act t 1 = 1)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcupT : ∀ w, readSlots (readCup X.letterOf letterCup w) =
      (readsSlots ((w ++ WordNode.dualWord w).map X.letterOf)).map
        (· + (1 + Expr.arity (wordCup X.letterOf letterCup w))))
    (hcapS : ∀ a, readSlots (letterCap a) = [])
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htabV : ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws (.table l s t) = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
      (τ : List (Fin d)) (tu : TSel R₀.readerCount),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
      Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 → ¬ tabC l s t ρ τ tu →
      T.unitL laws mat A R₀.readerCount hreaders ρ E.2.2 ℓ * T.selAtL laws E.1 (leftLift T.σ E.1 ρ) tu.pos = 0)
    {c : CExpr R₀.signature} {e : OExpr R₀.signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (ρ : H)
    (ℓ : Expr.Labels RT.Perms R₀.readerCount e) (y t : List (Fin d))
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ e ℓ)
    (hy : Agrees code hr e ℓ ps y) (hw : Agrees code hr e ℓ (wordCoords ws X (turnCoords X letterCup ws) c) t)
    (hne : Expr.liftTerm (RT.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution RT A) R₀.readerCount
        (T.liftedReader R₀.readerCount hreaders) ρ e ℓ ≠ 0) :
    PosWit T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [] [] := by
  by_contra hn
  have z := selAtL_unitL_eq_zero_of_not_posWit I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP htabV c h ρ ℓ y t
    hc hy hw [] [] rfl rfl hn
  simp only [T.selAtL_nil, Matrix.one_mul, Matrix.mul_one] at z
  apply hne
  rw [T.liftTerm_eq_leftExtend R₀.readerCount hreaders ρ e ℓ, z, RT.leftExtend_zero laws]

end Main

section Plus

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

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
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐍" => (routeKeyData X R).names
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
local notation "𝐦𝐚𝐭𝐞" => tablePerm_dual D DL DR C X.fixed X.finite
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐜𝐚" => letterCapOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐓𝐃𝐃" => (plusTD X R ex).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a


variable {d : ℕ} (code : (plusTDatum X R ex).Perms ↪ Fin d) (hr : ∀ a, (plusRD X R ex).readerCount a ≤ d)

/-- **A labelling of an expansion of `D⁺` consistent at the root lift with a nonzero lifted term witnesses
positions.** -/
theorem plusPosWit_of_liftTerm (ws : WordProgram) {c : CExpr (plusRD X R ex).signature}
    {e : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], e⟩, ps))
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a) e) (y t : List (Fin d))
    (hc : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
      (fun a => (plusRD X R ex).readerCount a) 1 e ℓ)
    (hy : Agrees code hr e ℓ ps y) (hw : Agrees code hr e ℓ (wordCoords ws (plusX X R ex) (turnCoords (plusX X R ex) (by exact 𝐜𝐮) ws) c) t)
    (hne : Expr.liftTerm ((plusTDatum X R ex).regAlgebra (plusTD_laws X R ex)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜)
      (twistedResolution (plusTDatum X R ex) (plusTwist X R ex)) (fun a => (plusRD X R ex).readerCount a)
      ((𝐓𝐋𝐔).liftedReader (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝)) 1 e ℓ ≠ 0) :
    PosWit (𝐓𝐋𝐔) (plusSm X R ex) (𝐡𝐫𝐝) code 𝐚𝐜𝐭 (EvenProg.inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
      (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws (by exact 𝐜𝐮) (plusCouponOutLS X R ex)
      (plusCarries X R ex) (plusTabC X R ex ws) (plusTabF X R ex ws) 1 c y t [] [] := by
  have hcupX : ∀ w, (plusX X R ex).cup w = some (readCup (plusLo X R ex) (𝐜𝐮) w) := fun _ => rfl
  have hcapX : ∀ w, (plusX X R ex).cap w =
      some (wordCapAt (plusLo X R ex) (𝐜𝐚) (fun _ => false) w) := fun _ => rfl
  have hcupT : ∀ w, readSlots (readCup (plusLo X R ex) (𝐜𝐮) w) =
      (readsSlots ((w ++ WordNode.dualWord w).map (plusLo X R ex))).map
        (· + (1 + Expr.arity (wordCup (plusLo X R ex) (𝐜𝐮) w))) := fun w =>
    readSlots_readCup (laws := plusRD_laws X R ex) _ _ (forced_letterCupOf (plusRD_laws X R ex) _ _) w
  have hcapS : ∀ a, readSlots ((𝐜𝐚) a) = [] := fun a =>
    readSlots_letterCapOf (R := plusRD X R ex) (plusLo X R ex) ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a
  have hact1 : ∀ u, 𝐚𝐜𝐭 u 1 = 1 := fun u => copySlotConj_apply_one _ _ u
  exact posWit_of_liftTerm (plusLiftedStrandInputs X R ex code hr ws) (plusTwist_laws X R ex)
    (plusTwistsLetters X R ex) (plusTwistsReaders X R ex) hact1 hcupX hcapX hcupT hcapS
    (fun g _ _ hg => inPC_eq_wordPerm (𝐓𝐋𝐔) (plusX X R ex) ws g hg)
    (fun g _ _ hg => outPC_eq_wordPerm (𝐓𝐋𝐔) (plusX X R ex) ws g hg)
    (plusTableVanish X R ex code hr ws) hE 1 ℓ y t hc hy hw hne

/-- **The label of an added reader at a labelling with a nonzero lifted term** (Lemmas 14.46 and
14.47; Lemma 14.37): the slot of a text variable of `c₁` moved along a chain of letters of `c₁` from its reader
to the letter of the identity at the leaf, at the tuple of `c₁` read from `y`. -/
theorem plusLive_addedReader_of_liftTerm (ws : WordProgram) {c₁ c₂ : CExpr (plusRD X R ex).signature}
    (hrel : ReadSub (plusX X R ex) ws c₁ c₂) {e : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c₂ = some (⟨[], [], e⟩, ps))
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a) e) (y t : List (Fin d))
    (hc : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
      (fun a => (plusRD X R ex).readerCount a) 1 e ℓ)
    (hy : Agrees code hr e ℓ ps y)
    (hw : Agrees code hr e ℓ (wordCoords ws (plusX X R ex) (turnCoords (plusX X R ex) (by exact 𝐜𝐮) ws) c₂) t)
    (hne : Expr.liftTerm ((plusTDatum X R ex).regAlgebra (plusTD_laws X R ex)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜)
      (twistedResolution (plusTDatum X R ex) (plusTwist X R ex)) (fun a => (plusRD X R ex).readerCount a)
      ((𝐓𝐋𝐔).liftedReader (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝)) 1 e ℓ ≠ 0)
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
    (plusPosWit_of_liftTerm X R ex code hr ws hE ℓ y t hc hy hw hne) h0 hch hrd hj hb

/-- **The label of the reader at a leg read backwards at a live labelling** (Lemmas 14.46 and
14.47; Lemma 14.37): at a closed expansion of `D⁺` with readers on the added legs and a labelling consistent
at the root lift, reading the text tuple `y` and the turn tuple `t`, with a nonzero lifted term, the label of the reader at
the leg `k` read backwards (an old letter, as the strings of the nodes and of the wires of the readouts are words of
old letters) is the slot of a text variable of `D⁺` moved along a chain of letters of `D⁺` from its reader to the
letter of the leg, at the tuple of `D⁺` read from `y`. -/
theorem plusLive_bwdLeg_of_liftTerm (Cat : PlusCatalogue (plusDataAt X R ex)) (K : RecordKit) (r : Record)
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
    (hne : Expr.liftTerm ((plusTDatum X R ex).regAlgebra (plusTD_laws X R ex)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜)
      (twistedResolution (plusTDatum X R ex) (plusTwist X R ex)) (fun a => (plusRD X R ex).readerCount a)
      ((𝐓𝐋𝐔).liftedReader (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝)) 1 e ℓ ≠ 0)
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
  exact plusLive_addedReader_of_liftTerm X R ex code hr (Cat.plusProgram r.program) (readSub_plusD_addStarts Cat K r htr hcov)
    hE ℓ y t hc hy hw hne h0 hch hrd hj (plusSm_old X R ex (hnames _ ha))

/-- **The label of the reader at a leg read backwards at a nonzero partial sum** (Lemmas 14.46 and
14.47; Lemma 14.37): at a tuple of `D⁺` with readers on the added legs where its partial sum at the root
lift does not vanish, the label of the reader at the leg `k` read backwards is the slot of a text variable of `D⁺`
moved along a chain of letters of `D⁺` from its reader to the letter of the leg, at the tuple of `D⁺` read from the
tuple. -/
theorem plusLive_bwdLeg_of_liftSum (Cat : PlusCatalogue (plusDataAt X R ex)) (K : RecordKit) (r : Record)
    (hnames : ∀ n, n ∈ Cat.oldNames → n ∈ (routeTable X R).oldLetters) (htr : Cat.TransColour)
    (hcov : r.Covered Cat K) (hold : Cat.OldWords r.program)
    (hwire : ∀ s k, ∀ a ∈ Cat.wl (Cat.readoutWire s k), a.1 ∈ Cat.oldNames)
    {e : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) (Cat.plusProgram r.program)
      (Record.plusWith (P := plusDataAt X R ex) Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2 =
        some (⟨[], [], e⟩, ps))
    (y : List (Fin d))
    (hne : liftSum ((plusTDatum X R ex).regAlgebra (plusTD_laws X R ex)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜)
      (twistedResolution (plusTDatum X R ex) (plusTwist X R ex)) (fun a => (plusRD X R ex).readerCount a)
      ((𝐓𝐋𝐔).liftedReader (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝)) code hr 1 e ps y ≠ 0)
    {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length)
    {x₀ : ℕ × ℕ} {i : ℕ} {s : List (FlowStep × Bool)}
    (h0 : (x₀, i) ∈ varLetters (Record.plusD (P := plusDataAt X R ex) Cat K r) 0 0)
    (hch : LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r))
      (Record.plusD (P := plusDataAt X R ex) Cat K r) x₀ s (Record.bwdLegLetter Cat K r k))
    {j : ℕ} (hj : (((Record.bwdLegs Cat K r)[k].1, 1), j) ∈
      varLetters (Record.plusWith (P := plusDataAt X R ex) Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K
        r).2 0 0) :
    slotVal y j = chainTransport (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (EvenProg.inPC (𝐓𝐋𝐔) (plusX X R ex) (Record.tws Cat K r))
      (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) (Record.tws Cat K r)) (plusX X R ex) (Record.tws Cat K r) 1
        (Record.plusD (P := plusDataAt X R ex) Cat K r)
        (restrictY (Record.plusD (P := plusDataAt X R ex) Cat K r)
          (Record.plusWith (P := plusDataAt X R ex) Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2 y) s
        (slotVal (restrictY (Record.plusD (P := plusDataAt X R ex) Cat K r)
          (Record.plusWith (P := plusDataAt X R ex) Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2 y) i) := by
  unfold liftSum at hne
  obtain ⟨ℓ, -, hℓ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hℓ with hy
  · have hA := plusTwist_laws X R ex
    have hT := plusTwistsLetters X R ex
    have hc : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
        ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
        (fun a => (plusRD X R ex).readerCount a) 1 e ℓ := by
      by_contra hn
      exact hℓ ((plusTDatum X R ex).liftTerm_eq_zero_of_not_consistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
        ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
        (fun a => (plusRD X R ex).readerCount a)
        ((𝐓𝐋𝐔).liftedReader (fun a => (plusRD X R ex).readerCount a) (𝐡𝐫𝐝)) hA.one hA.mul hA.mul_adj hA.mul_hom
        hA.slotAction ((𝐓𝐋𝐔).passLeft_passage (plusTD_laws X R ex))
        (fun w b d g => wordPassageAt_twist hT hA w b d g)
        (fun l a i => (𝐓𝐋𝐔).twistedBy_liftedReader (plusTD_laws X R ex) _ (𝐡𝐫𝐝) l a i) 1 e ℓ hn)
    have hcupX : ∀ w, (plusX X R ex).cup w = some (readCup (plusX X R ex).letterOf (𝐜𝐮) w) := fun _ => rfl
    have hb := wordCoords_lt (Cat.plusProgram r.program)
      (turnCoords_lt (ws := Cat.plusProgram r.program) (letterCup := 𝐜𝐮) hcupX) _ hE
    exact plusLive_bwdLeg_of_liftTerm X R ex code hr Cat K r hnames htr hcov hold hwire hE ℓ y
      (turnTupleG code hr ℓ _) hc hy (agrees_turnTupleG code hr ℓ _ hb) hℓ hk h0 hch hj
  · exact absurd rfl hℓ

end Plus

end SymPlGH.Paper.Section14Record
