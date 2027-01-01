module

public import SymPlGH.Paper.Section14PlusC1BankSeam

/-! # The top edge at a completed local label -/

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
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH SymPlGH.Core
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run)

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod
local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐬𝐜" => plusSeamCands X
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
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



open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run)
open SymPlGH.Paper.Section14Composite (ecAnn)

/-- The multiplication lines of the expansion. -/
local notation "𝐌" => plusML X 𝐑 𝐞𝐱
/-- The class variants. -/
local notation "𝐕" => ClassVariant D DL DR C
/-- The stations. -/
local notation "𝐎" => Equiv.Perm 𝐕 × Fin (𝐌).blocks
/-- The input of an entry. -/
local notation "𝐈𝐧" => C1CandIn 𝐏 (𝐎) (Input D)
/-- The encoding of the input of an entry. -/
local notation "𝐈𝐧𝐁" => c1CandBits 𝐏 (𝐎) (InputBits D)
/-- The expansion. -/
local notation "𝐗" => plusX X 𝐑 𝐞𝐱
/-- The letters of the expansion. -/
local notation "𝐥𝐨" => (plusX X 𝐑 𝐞𝐱).letterOf
/-- The untyped datum of the expansion. -/
local notation "𝐔" => plusRD X 𝐑 𝐞𝐱

/-- The signature with mirrors. -/
local notation "𝐄𝐦" => (plusRD X 𝐑 𝐞𝐱).withMirrors.signature
/-- The local matrix of an expression of the datum with mirrors at its labels. -/
local notation "𝐋𝐌" u:max ρ:max e:max μ:max => (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌)
  (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ e μ 1 1)
/-- The entry at `t` of the list of the discs of the root with seams. -/
local notation "𝐋𝐭" x:max t:max ht:max => (plusRunList' X H.concrete 𝐬𝐜 x)[t]'ht
/-- The input of the entry at `t`. -/
local notation "𝐈" x:max t:max ht:max => (((t, plusRunEntry' X H.concrete 𝐬𝐜 x
  ((plusRunList' X H.concrete 𝐬𝐜 x)[t]'ht)), x) : 𝐈𝐧)
/-- The arrangement items of a body. -/
local notation "𝐚" r:max b:max => arrBodyItems 𝐂 (Record.program r) 𝐥𝐨 b

local notation "𝐆" => (plusTDatum X 𝐑 𝐞𝐱).Perms
local notation "𝐜𝐨" => textLabelCode (plusTDatum X 𝐑 𝐞𝐱)
local notation "𝐡𝐛" => fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a)

set_option maxHeartbeats 3000000

private theorem c1Top_castOut {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}
    {u w w' : List (Fin n)} (h : w = w') (e : Expr S u w) (μ : Expr.Labels G readers e) :
    Expr.top (castOut h e) (castOutLab h e μ) = Expr.top e μ := by
  subst h
  rfl

private theorem c1Top_castExpr {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}
    {u w : List (Fin n)} {e e' : Expr S u w} (h : e = e') (μ : Expr.Labels G readers e) :
    Expr.top e' (cast (congrArg (Expr.Labels G readers) h) μ) = Expr.top e μ := by
  subst h
  rfl

variable {E : Expr (𝐔).signature [] []} {ps : List ℕ}

theorem c1Top_keyLam {u w v : List (Fin (𝐔).letters)} {eΛ : Expr (𝐔).signature u w} {eb : Expr (𝐔).signature w v}
    {W' A' : Type} (hw : Disc W' A' → List (Fin (𝐔).letters) × List (Fin (𝐔).letters))
    (lw : List W' → List (Fin (𝐔).letters)) (b : Body W' A') (Q : ℕ → Bool) {a : ArrCode (𝐔).letters}
    (harr : arrOf hw lw b (c1PlusBody Q eΛ eb) = some a) (o : ℕ) (r' : Equiv.Perm (ClassVariant D DL DR C))
    {Λs : Type} (codeF : Λs → Fin ps.length → Fin 𝐝𝐋) (nameF : Λs → ℕ → Fin 𝐝𝐋) (l : Λs) :
    Expr.top (c1KeyLam hw lw b (c1PlusLam Q eΛ) (c1PlusBody Q eΛ eb) harr)
        (c1MuLamOf E hw lw b Q harr o r' codeF nameF l) =
      Expr.top (dropReads (fun i => Q (i + 1)) eΛ)
        (dropLab (fun i => Q (i + 1)) eΛ (c1FillLam E (eΛ₀ := eΛ) o r' codeF nameF l)) := by
  unfold c1KeyLam c1MuLamOf dropMirrorLab
  refine (c1Top_castOut _ _ _).trans ?_
  refine (c1Top_castExpr (toMirrors_dropReads (𝐔) _ _) _).trans ?_
  exact Expr.top_labelsMap (G := 𝐆) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _ _

theorem c1BankVecP_keyLam_top {N nb r : ℕ} [NeZero nb] (lamTop : Fin nb → 𝐆)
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
        lamTop ⟨_,h⟩ = Expr.top (dropReads (fun j => qs.getD j false) eΛ) μ)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (hρ : rhoIdxP.run y = (Fintype.equivFin _ ρ : ℕ))
    {W' A' : Type} (hw : Disc W' A' → List (Fin (𝐔).letters) × List (Fin (𝐔).letters))
    (lw : List W' → List (Fin (𝐔).letters)) (b : Body W' A') (Q : ℕ → Bool) {a : ArrCode (𝐔).letters}
    (harr : arrOf hw lw b (c1PlusBody Q eΛ eb) = some a) (o : ℕ) (r' : Equiv.Perm (ClassVariant D DL DR C))
    (codeF : Fin r → Fin ps.length → Fin 𝐝𝐋) (nameF : Fin r → ℕ → Fin 𝐝𝐋)
    (wc js : List ℕ) (nmF : Fin r → ℕ → Fin 𝐝𝐋)
    (hpres : ∀ (l : Fin r) (k : ℕ), k < Expr.arity eΛ →
      presP.run (k, ((l : ℕ), y)) = c1PresOf E ps codeF nameF l (k + 1 + o))
    (hcov : ∀ i < Expr.arity eΛ, ¬ DropSlot (fun i => Q (i + 1)) eΛ i →
      (∀ j : Fin ps.length, ps.get j ≠ i + 1 + o) →
      (∃ z, (𝐓𝐋𝐔).kindAt 1 E (i + 1 + o) = .reader z) → ∃ m ∈ js, wc.getD m 0 = i + 1 + o)
    (hnm : ∀ (l : Fin r), ∀ m ∈ js, nmF l m = nameF l (wc.getD m 0))
    (hlift : liftP.run y = r') :
    ∀ l : Fin r, lamTop ((c1BankVecP bankQ addrP rhoIdxP qsP
          (c1LabCodeP (plusBndN X N) (nodesP.comp addrP) qsP (𝐓𝐋𝐔).σ (𝐜𝐨)
            (plusRD_readerCount_pos X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱) (𝐡𝐛) presP liftP)
          r nb).run y l) =
      Expr.top (c1KeyLam hw lw b (c1PlusLam Q eΛ) (c1PlusBody Q eΛ eb) harr)
          (c1MuLamOf E hw lw b Q harr o r' codeF (c1NameOfTurns wc js nmF) l) := by
  let out := c1LabCodeP (plusBndN X N) (nodesP.comp addrP) qsP (𝐓𝐋𝐔).σ (𝐜𝐨)
    (plusRD_readerCount_pos X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱) (𝐡𝐛) presP liftP
  let pres (l : Fin r) (k : ℕ) := presP.run (k, ((l : ℕ),y))
  let fill (l : Fin r) := fillL (𝐓𝐋𝐔).σ (𝐜𝐨) (plusRD_readerCount_pos X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
    (pres l) r' eΛ
  let mask (i : ℕ) := (qsP.run y).getD i false
  have hcode (l : Fin r) : out.run ((l : ℕ),y) = Expr.encode (𝐜𝐨) (𝐡𝐛)
      (dropReads mask eΛ) (dropLab mask eΛ (fill l)) := by
    unfold fill
    rw [← hlift]
    exact c1LabCodeP_eq (plusBndN X N) (nodesP.comp addrP) qsP _ _ _ _ _ presP liftP (l : ℕ) y eΛ hn (pres l)
      (by rw [Program.comp_run, haddr, hnodes]) (fun _ => rfl)
  have hone : ∀ l : Fin r, ∃ h : c1BankOne bankQ addrP rhoIdxP qsP out y l < nb,
      lamTop ⟨_,h⟩ = Expr.top (dropReads mask eΛ) (dropLab mask eΛ (fill l)) := by
    intro l
    unfold c1BankOne
    rw [haddr, hρ, hcode]
    exact hbankQ ρ (qsP.run y) _
  intro l
  rw [c1BankVecP_run bankQ addrP rhoIdxP qsP out r nb y (fun l' => (hone l').1)]
  obtain ⟨h, he⟩ := hone l
  refine he.trans ?_
  rw [top_dropLab, c1Top_keyLam X hw lw b Q harr o r' codeF (c1NameOfTurns wc js nmF) l]
  have h1 := dropLab_fillL_congr (𝐓𝐋𝐔).σ (𝐜𝐨) (plusRD_readerCount_pos X 𝐑 𝐞𝐱)
    (plusAct X 𝐑 𝐞𝐱) (fun i => Q (i + 1)) (fun i => c1PresOf E ps codeF (c1NameOfTurns wc js nmF) l (i + 1 + o))
    (pres l) r' eΛ (fun i hi hd => by
      unfold pres
      rw [hpres l i hi]
      exact c1PresOf_turns X codeF nameF wc js nmF hnm l (i + 1 + o) (hcov i hi hd))
  exact (top_dropLab (fun i => Q (i + 1)) eΛ (fill l)).symm.trans
    (congrArg (Expr.top _) h1.symm)


end SymPlGH.Paper.Section14Record
