module

public import SymPlGH.Paper.Section14PlusC1BankKeyLam
public import SymPlGH.Paper.Section14PlusDiscLabK

/-!
# The members printed for the local labels, from the prescription on the coordinates of the local tensor (proof of Lemma 14.36)

The completion of a prescription at a local tensor reads the prescription only at the coordinates of the local tensor
(`fillL_congr`). So the members printed for the local labels at the explicit labels of a key of Rule 1 are those of
`c1BankVecP_keyLam` as soon as the prescription printed at a local label agrees with the prescription read off it at
the coordinates `o + 1, …, o + arity` of the local tensor (`c1BankVecP_keyLam_win`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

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

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
/-- The untyped datum. -/
local notation "𝐔" => plusRD X 𝐑 𝐞𝐱
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐞𝐱).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐞𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦𝐌" => routeMatM (plusCore X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The number of the label codes. -/
local notation "𝐝𝐋" => textLabelCount (plusTDatum X 𝐑 𝐞𝐱)
/-- The local matrix of an expression with mirrors at its labels. -/
local notation "𝐋𝐌" u:max ρ:max e:max μ:max => (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌)
  (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ e μ 1 1)

variable {ws : WordProgram} {c : CExpr (plusRD X 𝐑 𝐞𝐱).signature} {E : Expr (plusRD X 𝐑 𝐞𝐱).signature [] []}
  {ps : List ℕ}

set_option maxHeartbeats 4000000 in
/-- **The members printed for the local labels at the explicit labels of a key, from the prescription on the
coordinates of the local tensor** (Lemma 14.36, with Lemma 14.37): as `c1BankVecP_keyLam`, where the prescription
printed at a local label agrees with the prescription read off it at the coordinates of the local tensor only. -/
theorem c1BankVecP_keyLam_win {N nb r : ℕ} [NeZero nb] (brep : Fin nb → (plusML X 𝐑 𝐞𝐱).LMat)
    (nodesP : Program (Input D × ℕ) (List (NTok (plusRD X 𝐑 𝐞𝐱).letters (plusRD X 𝐑 𝐞𝐱).signature.coupons
      (plusBndN X N))) (prodBitEncoding (InputBits D) NB)
      (listBitEncoding (ntokBits (plusBndN X N) (S₀ := (plusRD X 𝐑 𝐞𝐱).signature))))
    (bankQ : Program ((Input D × ℕ) × (ℕ × List Bool × List (Fin 𝐝𝐋))) ℕ
        (prodBitEncoding (prodBitEncoding (InputBits D) NB)
          (prodBitEncoding NB (prodBitEncoding (listBitEncoding BB) (listBitEncoding (finBitEncoding 𝐝𝐋))))) NB)
    {I : Type} {eI : BitEncoding I} (addrP : Program I (Input D × ℕ) eI (prodBitEncoding (InputBits D) NB))
    (rhoIdxP : Program I ℕ eI NB) (qsP : Program I (List Bool) eI (listBitEncoding BB))
    (presP : Program (ℕ × (ℕ × I)) (Option (Fin 𝐝𝐋)) (prodBitEncoding NB (prodBitEncoding NB eI))
      (optionBitEncoding (finBitEncoding 𝐝𝐋)))
    (liftP : Program I (Equiv.Perm (ClassVariant D DL DR C)) eI (stkBits (α := Equiv.Perm (ClassVariant D DL DR C))))
    (y : I) {x : Input D} {t : ℕ} (haddr : addrP.run y = (x, t))
    {u w v : List (Fin (𝐔).letters)} (eΛ : Expr (𝐔).signature u w) (eb : Expr (𝐔).signature w v)
    (hnodes : nodesP.run (x, t) = preN (plusBndN X N) eΛ) (hn : Narrow (plusBndN X N) eΛ)
    (hbankQ : ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (qs : List Bool)
      (μ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) (dropReads (fun j => qs.getD j false) eΛ)),
      ∃ h : bankQ.run ((x, t), ((Fintype.equivFin _ ρ : ℕ), qs,
          Expr.encode (textLabelCode (plusTDatum X 𝐑 𝐞𝐱))
            (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a))
            (dropReads (fun j => qs.getD j false) eΛ) μ)) < nb,
        ∃ c : (routeLetters X).K.K, c ≠ 0 ∧ (𝐋𝐌 u ρ ((𝐔).toMirrors (dropReads (fun j => qs.getD j false) eΛ))
          ((𝐔).labelsToMirrors (dropReads (fun j => qs.getD j false) eΛ) μ)) = c • brep ⟨_, h⟩)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hρ : rhoIdxP.run y = (Fintype.equivFin _ ρ : ℕ))
    {W' A' : Type} (hw : Disc W' A' → List (Fin (𝐔).letters) × List (Fin (𝐔).letters))
    (lw : List W' → List (Fin (𝐔).letters)) (b : Body W' A') (Q : ℕ → Bool) {a : ArrCode (𝐔).letters}
    (harr : arrOf hw lw b (c1PlusBody Q eΛ eb) = some a) (o : ℕ) (r' : Equiv.Perm (ClassVariant D DL DR C))
    (codeF : Fin r → Fin ps.length → Fin 𝐝𝐋) (nameF : Fin r → ℕ → Fin 𝐝𝐋)
    (hqs : ∀ j, (qsP.run y).getD j false = Q (j + 1))
    (hpres : ∀ (l : Fin r) (k : ℕ), k < Expr.arity eΛ →
      presP.run (k, ((l : ℕ), y)) = c1PresOf E ps codeF nameF l (k + 1 + o))
    (hlift : liftP.run y = r') :
    ∀ l : Fin r, ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
      𝐋𝐌 u ρ (c1KeyLam hw lw b (c1PlusLam Q eΛ) (c1PlusBody Q eΛ eb) harr)
          (c1MuLamOf E hw lw b Q harr o r' codeF nameF l) =
        c • brep ((c1BankVecP bankQ addrP rhoIdxP qsP
          (c1LabCodeP (plusBndN X N) (nodesP.comp addrP) qsP (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X 𝐑 𝐞𝐱))
            (plusRD_readerCount_pos X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
            (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a)) presP liftP)
          r nb).run y l) := by
  intro l
  obtain ⟨c, hc, he⟩ := c1BankVecP_spec X brep nodesP bankQ addrP rhoIdxP qsP presP liftP y haddr eΛ hnodes hn hbankQ
    ρ hρ (fun l k => presP.run (k, (l, y))) (fun _ _ => rfl) l
  refine ⟨c, hc, ?_⟩
  rw [← he, c1LM_keyLam X hw lw b Q harr o r' ρ codeF nameF l]
  have hQ : (fun j => (qsP.run y).getD j false) = fun i => Q (i + 1) := funext hqs
  have hF : fillL (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X 𝐑 𝐞𝐱)) (plusRD_readerCount_pos X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
      (fun k => presP.run (k, ((l : ℕ), y))) r' eΛ =
      fillL (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X 𝐑 𝐞𝐱)) (plusRD_readerCount_pos X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
        (fun i => c1PresOf E ps codeF nameF l (i + 1 + o)) r' eΛ :=
    fillL_congr _ _ _ _ _ _ _ _ fun i hi => hpres l i hi
  rw [hQ, hlift]
  exact congrArg (fun m => 𝐋𝐌 u ρ ((𝐔).toMirrors (dropReads (fun i => Q (i + 1)) eΛ))
    ((𝐔).labelsToMirrors (dropReads (fun i => Q (i + 1)) eΛ) (dropLab (fun i => Q (i + 1)) eΛ m))) hF.symm

end SymPlGH.Paper.Section14Record
