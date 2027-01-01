module

public import SymPlGH.Paper.Section14PlusBankSeamTop
public import SymPlGH.Paper.Section14PlusBankTopVec

/-! # The top label at a Rule 1 entry of the root with seams -/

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

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option maxHeartbeats 6000000

/-- At a local entry containing no tensor the refined bank gives the unit. -/
theorem c1BankP_hTop_none {nb : ℕ} [NeZero nb] (r' : ℕ) (lamTop : Fin nb → 𝐆)
    (bankQ : Program ((Input D × ℕ) × (ℕ × List Bool × List (Fin 𝐝𝐋))) ℕ
      (prodBitEncoding (prodBitEncoding (InputBits D) NB)
        (prodBitEncoding NB (prodBitEncoding (listBitEncoding BB) (listBitEncoding (finBitEncoding 𝐝𝐋))))) NB)
    (nodesL : Program (Input D × ℕ) (List (NTok (𝐔).letters (𝐔).signature.coupons (plusBndN X (c1SharedN X))))
      (prodBitEncoding (InputBits D) NB)
      (listBitEncoding (ntokBits (plusBndN X (c1SharedN X)) (S₀ := (𝐔).signature))))
    (noneF : ArrBItems (𝐏).R.letters (c1SharedN X) (c1ArrDn X) → Equiv.Perm 𝐕 → Fin nb)
    (arrP : Program (Input D × ℕ) (ArrBItems (𝐏).R.letters (c1SharedN X) (c1ArrDn X))
      (prodBitEncoding (InputBits D) NB) (arrItemsBits (𝐏).R.letters (c1SharedN X) (c1ArrDn X)))
    (qsP : Program 𝐈𝐧 (List Bool) 𝐈𝐧𝐁 (listBitEncoding BB))
    (presP : Program (ℕ × (ℕ × 𝐈𝐧)) (Option (Fin 𝐝𝐋)) (prodBitEncoding NB (prodBitEncoding NB 𝐈𝐧𝐁))
      (optionBitEncoding (finBitEncoding 𝐝𝐋)))
    (hnone : ∀ B ρ, lamTop (noneF B ρ) = 1)
    {x : Input D} {t : ℕ} (ht : t < (plusRunList' X H.concrete 𝐬𝐜 x).length)
    {p : Word} {b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)}
    (hδ : (𝐋𝐭 x t ht).1 = .local p none b) :
    ∀ l : Fin r', lamTop ((c1BankP X r' bankQ nodesL noneF arrP qsP presP).run (𝐈 x t ht) l) = 1 := by
  intro l
  have htag : (c1EntTagP (X := X)).run (𝐈 x t ht) = 0 := by
    rw [c1EntTagP_run]
    show discTag (𝐋𝐭 x t ht).1 = 0
    rw [hδ]
    rfl
  simp only [c1BankP, ifProgram_run, isNatProgram_run, htag, Program.comp_run, Program.fanout_run,
    ofFiniteDomain_run, c1EntAddrP_run, c1EntLiftP_run]
  exact hnone _ _

/-- At a local entry containing a tensor the refined bank gives its actual top. -/
theorem c1BankP_hTop_some {nb : ℕ} [NeZero nb] (r' : ℕ) (lamTop : Fin nb → 𝐆)
    (bankQ : Program ((Input D × ℕ) × (ℕ × List Bool × List (Fin 𝐝𝐋))) ℕ
      (prodBitEncoding (prodBitEncoding (InputBits D) NB)
        (prodBitEncoding NB (prodBitEncoding (listBitEncoding BB) (listBitEncoding (finBitEncoding 𝐝𝐋))))) NB)
    (nodesL : Program (Input D × ℕ) (List (NTok (𝐔).letters (𝐔).signature.coupons (plusBndN X (c1SharedN X))))
      (prodBitEncoding (InputBits D) NB)
      (listBitEncoding (ntokBits (plusBndN X (c1SharedN X)) (S₀ := (𝐔).signature))))
    (noneF : ArrBItems (𝐏).R.letters (c1SharedN X) (c1ArrDn X) → Equiv.Perm 𝐕 → Fin nb)
    (arrP : Program (Input D × ℕ) (ArrBItems (𝐏).R.letters (c1SharedN X) (c1ArrDn X))
      (prodBitEncoding (InputBits D) NB) (arrItemsBits (𝐏).R.letters (c1SharedN X) (c1ArrDn X)))
    (qsP : Program 𝐈𝐧 (List Bool) 𝐈𝐧𝐁 (listBitEncoding BB))
    (presP : Program (ℕ × (ℕ × 𝐈𝐧)) (Option (Fin 𝐝𝐋)) (prodBitEncoding NB (prodBitEncoding NB 𝐈𝐧𝐁))
      (optionBitEncoding (finBitEncoding 𝐝𝐋)))
    (hsome : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete 𝐬𝐜 x).length),
        ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏))
          (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)),
          (plusRunList' X H.concrete 𝐬𝐜 x)[t].1 = .local p (some l) b →
          ∀ {u w : List (Fin (𝐔).letters)} (eΛ : Expr (𝐔).signature u w) (pΛ : List ℕ),
            CExpr.expandVars 𝐗 (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) = some (⟨u, w, eΛ⟩, pΛ) →
            nodesL.run (x, t) = preN (plusBndN X (c1SharedN X)) eΛ ∧ Narrow (plusBndN X (c1SharedN X)) eΛ ∧
            ∀ (ρ : Equiv.Perm 𝐕) (qs : List Bool)
              (μ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) (dropReads (fun j => qs.getD j false) eΛ)),
              ∃ h : bankQ.run ((x, t), ((Fintype.equivFin _ ρ : ℕ), qs,
                  Expr.encode (textLabelCode (plusTDatum X 𝐑 𝐞𝐱))
                    (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a))
                    (dropReads (fun j => qs.getD j false) eΛ) μ)) < nb,
                lamTop ⟨_,h⟩ = Expr.top (dropReads (fun j => qs.getD j false) eΛ) μ)
    (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} →
      (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin 𝐝𝐋)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete 𝐬𝐜 x).length)
    {p : Word} {l : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)}
    {b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)}
    (hδ : (𝐋𝐭 x t ht).1 = .local p (some l) b)
    {c : CExpr (𝐔).signature} {tt : ClosedTextOn X (𝐂.plusProgram r.program) c}
    (hex : ∃ d : PlusDiscAtDataOn X r tt, d.Valid (hid r tt) (𝐋𝐭 x t ht))
    {w : List (Fin (𝐔).letters)} (eΛ₀ : Expr (𝐔).signature hex.choose.u w)
    (eb₀ : Expr (𝐔).signature w hex.choose.v) (he₀ : hex.choose.e = Expr.comp eΛ₀ eb₀) (Q : ℕ → Bool)
    {W' A' : Type} (hw : Disc W' A' → List (Fin (𝐔).letters) × List (Fin (𝐔).letters))
    (lw : List W' → List (Fin (𝐔).letters)) (b' : Body W' A') {a : ArrCode (𝐔).letters}
    (harr : arrOf hw lw b' (c1PlusBody Q eΛ₀ eb₀) = some a)
    (codeF : Fin r' → Fin tt.ps.length → Fin 𝐝𝐋) (nameF : Fin r' → ℕ → Fin 𝐝𝐋)
    (wc js : List ℕ) (nmF : Fin r' → ℕ → Fin 𝐝𝐋)
    (hpres : ∀ (l' : Fin r') (k : ℕ), k < Expr.arity eΛ₀ →
      presP.run (k, ((l' : ℕ), 𝐈 x t ht)) = c1PresOf tt.E tt.ps codeF nameF l' (k + 1 + hex.choose.o))
    (hcov : ∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i →
      (∀ j : Fin tt.ps.length, tt.ps.get j ≠ i + 1 + hex.choose.o) →
      (∃ z, (𝐓𝐋𝐔).kindAt 1 tt.E (i + 1 + hex.choose.o) = .reader z) →
        ∃ m ∈ js, wc.getD m 0 = i + 1 + hex.choose.o)
    (hnm : ∀ (l' : Fin r'), ∀ m ∈ js, nmF l' m = nameF l' (wc.getD m 0)) :
    ∀ l' : Fin r', Expr.top (c1KeyLam hw lw b' (c1PlusLam Q eΛ₀) (c1PlusBody Q eΛ₀ eb₀) harr)
          (c1MuLamOf tt.E hw lw b' Q harr hex.choose.o (𝐋𝐭 x t ht).2.2.1 codeF (c1NameOfTurns wc js nmF) l') =
      lamTop ((c1BankP X r' bankQ nodesL noneF arrP qsP presP).run (𝐈 x t ht) l') := by
  intro l'
  symm
  have htag : (c1EntTagP (X := X)).run (𝐈 x t ht) = 1 := by
    rw [c1EntTagP_run]
    show discTag (𝐋𝐭 x t ht).1 = 1
    rw [hδ]
    rfl
  have hrun : (c1BankP X r' bankQ nodesL noneF arrP qsP presP).run (𝐈 x t ht) =
      (c1BankVecP bankQ (c1EntAddrP X) (c1EntRhoP X) qsP
        (c1LabCodeP (plusBndN X (c1SharedN X)) (nodesL.comp (c1EntAddrP X)) qsP (𝐓𝐋𝐔).σ
          (textLabelCode (plusTDatum X 𝐑 𝐞𝐱)) (plusRD_readerCount_pos X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
          (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a)) presP
          (c1EntLiftP X)) r' nb).run (𝐈 x t ht) := by
    simp only [c1BankP, ifProgram_run, isNatProgram_run, htag, decide_true, ite_true]
  rw [hrun]
  obtain ⟨w₁, eΛ, eb, pΛ, pb, hexp, -, he⟩ := plusKeyC1_split X hid hex hδ
  have hcomp : Expr.comp eΛ₀ eb₀ = Expr.comp eΛ eb := he₀.symm.trans he
  obtain ⟨rfl, h1, -⟩ := Expr.comp.inj hcomp
  obtain rfl := eq_of_heq h1
  obtain ⟨hnodes, hn, hbq⟩ := hsome x r root h t ht p l b hδ eΛ₀ pΛ hexp
  exact c1BankVecP_keyLam_top X lamTop nodesL bankQ (c1EntAddrP X) (c1EntRhoP X) qsP presP (c1EntLiftP X)
    (𝐈 x t ht) (c1EntAddrP_run X _) eΛ₀ eb₀ hnodes hn hbq (𝐋𝐭 x t ht).2.2.1 (c1EntRhoP_run X _) hw lw b' Q harr
    hex.choose.o (𝐋𝐭 x t ht).2.2.1 codeF nameF wc js nmF hpres hcov hnm (c1EntLiftP_run X _) l'


end SymPlGH.Paper.Section14Record
