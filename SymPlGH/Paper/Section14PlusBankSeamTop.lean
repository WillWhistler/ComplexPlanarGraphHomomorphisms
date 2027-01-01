module

public import SymPlGH.Paper.Section14PlusBankPair

/-! # The matrix and top permutation of a local tensor from one bank index -/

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

set_option maxHeartbeats 4000000 in
/-- The two matrix clauses of the original bank, and a lookup of the permutation
of the top edge at the same member. At an identity this permutation is one. -/
theorem c1BankSeamTop_exists (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X 𝐑 𝐞𝐱) :
    ∃ (nb : ℕ) (brep : Fin nb → (𝐌).LMat)
      (bankQ : Program ((Input D × ℕ) × (ℕ × List Bool × List (Fin 𝐝𝐋))) ℕ
        (prodBitEncoding (prodBitEncoding (InputBits D) NB)
          (prodBitEncoding NB (prodBitEncoding (listBitEncoding BB) (listBitEncoding (finBitEncoding 𝐝𝐋))))) NB)
      (nodesL : Program (Input D × ℕ) (List (NTok (𝐔).letters (𝐔).signature.coupons (plusBndN X (c1SharedN X))))
        (prodBitEncoding (InputBits D) NB)
        (listBitEncoding (ntokBits (plusBndN X (c1SharedN X)) (S₀ := (𝐔).signature))))
      (noneF : ArrBItems (𝐏).R.letters (c1SharedN X) (c1ArrDn X) → Equiv.Perm 𝐕 → Fin nb)
      (lamTop : Fin nb → 𝐆),
      0 < nb ∧
      (∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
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
                  ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
                    𝐋𝐌 u ρ ((𝐔).toMirrors (dropReads (fun j => qs.getD j false) eΛ))
                      ((𝐔).labelsToMirrors (dropReads (fun j => qs.getD j false) eΛ) μ) = c • brep ⟨_, h⟩) ∧
      (∀ (B : ArrBItems (𝐏).R.letters (c1SharedN X) (c1ArrDn X)) (ρ : Equiv.Perm 𝐕),
        ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
          𝐋𝐌 (c1SrcOf 𝐄𝐦 B) ρ (Expr.id (S := 𝐄𝐦) (c1SrcOf 𝐄𝐦 B)) (1 : (plusTDatum X 𝐑 𝐞𝐱).Perms) =
            c • brep (noneF B ρ)) ∧
      (∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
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
                  lamTop ⟨_,h⟩ = Expr.top (dropReads (fun j => qs.getD j false) eΛ) μ) ∧
      (∀ B ρ, lamTop (noneF B ρ) = 1) := by
  classical
  obtain ⟨nb, brep, bankQ, nodesL, noneF, hnb, hsome, hnone⟩ := c1BankSeam_exists X H Cp₀ finite hcoupon
  let _ : NeZero nb := ⟨hnb.ne'⟩
  let J := c1BankPairEquiv nb 𝐆
  refine ⟨nb * Fintype.card 𝐆, fun i => brep (J.symm i).1,
    c1BankPairQ nb (𝐜𝐨) bankQ, nodesL, fun B ρ => J (noneF B ρ,1),
    fun i => (J.symm i).2, Nat.mul_pos hnb Fintype.card_pos, ?_, ?_, ?_, ?_⟩
  · intro x r root h t ht p l b hδ u w eΛ pΛ hexp
    obtain ⟨hn, hw, hb⟩ := hsome x r root h t ht p l b hδ eΛ pΛ hexp
    refine ⟨hn, hw, fun ρ qs μ => ?_⟩
    obtain ⟨hi,c,hc,he⟩ := hb ρ qs μ
    have hr := c1BankPairQ_run nb (𝐜𝐨) bankQ (𝐡𝐛) _ μ (x,t) (Fintype.equivFin _ ρ) qs hi
    rw [hr]
    refine ⟨Fin.isLt _, c, hc, ?_⟩
    dsimp only [J]
    rw [Equiv.symm_apply_apply]
    exact he
  · intro B ρ
    dsimp only [J]
    rw [Equiv.symm_apply_apply]
    exact hnone B ρ
  · intro x r root h t ht p l b hδ u w eΛ pΛ hexp
    obtain ⟨hn, hw, hb⟩ := hsome x r root h t ht p l b hδ eΛ pΛ hexp
    refine ⟨hn, hw, fun ρ qs μ => ?_⟩
    obtain ⟨hi,-⟩ := hb ρ qs μ
    have hr := c1BankPairQ_run nb (𝐜𝐨) bankQ (𝐡𝐛) _ μ (x,t) (Fintype.equivFin _ ρ) qs hi
    rw [hr]
    refine ⟨Fin.isLt _, ?_⟩
    dsimp only [J]
    rw [Equiv.symm_apply_apply]
  · intro B ρ
    dsimp only [J]
    rw [Equiv.symm_apply_apply]


end SymPlGH.Paper.Section14Record
