module

public import SymPlGH.Paper.Section14PlusC1BankTurns
public import SymPlGH.Paper.Section14PlusC1EntryInputs
public import SymPlGH.Paper.Section14PlusC1KeyValRule1On
public import SymPlGH.Paper.Section14PlusRuleShapesFinite
public import SymPlGH.Paper.Section14PlusC1SeamConcrete
public import SymPlGH.Paper.Section14PlusDiscSeamFamily
public import SymPlGH.Even.Direct.Compile.CompileProgramBasic
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics

/-!
# The bank program of the entries of Rule 1 at the root with seams (proof of Lemma 14.36)

One finite family of local matrices, with the zero matrix as a member (`c1BankZero_exists`), spans every local matrix
at bounded ports with a nonzero scalar. At the width bound `c1SharedN` of the entries of Rule 1, a bank program spans
the values of the local tensor of every entry with a local tensor in its port, with readers replaced, at the nodes
printed by one program, and a member spans the identity on the source word of the decoded arrangement of every cut list
of items (`c1BankSeam_exists`). The bank program of the entries (`c1BankP`) reads the construction of the entry: with a
local tensor the members printed by the bank program for the local labels, without the member of the identity at the
cut items printed and the lift. It gives the clause `hLm` of the entries (`c1BankP_hLm_some`, `c1BankP_hLm_none`). The coordinate of the
position of the disc of a key is the offset of its position (`c1DiscData_o`).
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
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH SymPlGH.Core
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run)

attribute [local instance] Classical.propDecidable

/-! ## The source word of a cut list of items -/

section Src

variable {n : ℕ} (S : CouponSignature n)

/-- **The source word of the decoded arrangement does not change when the fronts are shortened.** -/
theorem c1DecodeSrc_canon {H : Type} [Group H] (σ : Fin n → H) :
    ∀ (l : List (ArrItem n)) (t : List (List (Fin n))),
      (decodeArr S (l.map (arrItemCanon σ)) t).1 = (decodeArr S l t).1
  | [], _ => rfl
  | .hole u v pw fw :: l, t => by
      simp only [List.map_cons, arrItemCanon, decodeArr, sigTensor, c1DecodeSrc_canon σ l t]
  | .leg ws w :: l, t => by
      simp only [List.map_cons, arrItemCanon, decodeArr, sigTensor, c1DecodeSrc_canon σ l t]

variable {N Dn : ℕ}

/-- **The source word of the decoded arrangement of a cut list of items**; empty where the list is not cut. -/
def c1SrcOf (B : ArrBItems n N Dn) : List (Fin n) :=
  match B with
  | some L => (decodeArr S (L.1.map Subtype.val) [[]]).1
  | none => []

/-- **The source word read off the cut list of the items with the fronts shortened** is the source word of the
decoded arrangement, when the code with the fronts shortened is bounded. -/
theorem c1SrcOf_itemsClip {H : Type} [Group H] (σ : Fin n → H) (a : ArrCode n)
    (hb : ArrCode.Bnd Dn N (arrCanon σ a)) :
    c1SrcOf S (itemsClip (N := N) (Dn := Dn) (arrCanon σ a).1) = (decodeArr S a.1 [[]]).1 := by
  obtain ⟨L, hL⟩ := itemsClip_isSome (arrCanon σ a).1 hb.1.2 hb.1.1
  rw [hL]
  show (decodeArr S (L.1.map Subtype.val) [[]]).1 = _
  rw [itemsClip_eq_some hL]
  exact c1DecodeSrc_canon S σ a.1 [[]]

end Src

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

/-! ## A finite family of local matrices with a zero member -/

set_option maxHeartbeats 4000000 in
/-- **The local matrices at bounded ports are nonzero multiples of the members of one finite family** (the shapes of
Rule 1, in the proof of Lemma 14.36): the family of `plusRuleShapes_finite` with the zero matrix added. -/
theorem c1BankZero_exists (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X 𝐑 𝐞𝐱) (Nb : ℕ) :
    ∃ (nb : ℕ) (brep : Fin nb → (𝐌).LMat), 0 < nb ∧
      ∀ (ρ : Equiv.Perm 𝐕) {u v : List (Fin (𝐔).letters)} (e : Expr (𝐔).signature u v)
        (μ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) ((𝐔).toMirrors e)),
        u.length ≤ Nb → v.length ≤ Nb →
          ∃ (i : Fin nb) (c : (routeLetters X).K.K), c ≠ 0 ∧ 𝐋𝐌 u ρ ((𝐔).toMirrors e) μ = c • brep i := by
  obtain ⟨nb, brep, hb⟩ := plusRuleShapes_finite X 𝐑 𝐞𝐱 Cp₀ finite hcoupon Nb
  refine ⟨nb + 1, Fin.cons 0 brep, Nat.succ_pos _, fun ρ u v e μ hu hv => ?_⟩
  obtain ⟨i, c, hc⟩ := hb ρ e μ hu hv
  by_cases h0 : c = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    rw [hc, h0, zero_smul, Fin.cons_zero, smul_zero]
  · exact ⟨i.succ, c, h0, by rw [Fin.cons_succ]; exact hc⟩

/-! ## The bank of the entries of Rule 1 at the root with seams -/

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option maxHeartbeats 16000000 in
/-- **The bank of the entries of Rule 1 at the root with seams** (Lemma 14.36, with Lemma 14.37), at the width bound
`c1SharedN`: a finite family of local matrices with a bank program and a program of the nodes of the local tensors,
such that at every entry with a local tensor `eΛ` the nodes of `eΛ` are printed and the bank program spans every value
of `eΛ` with readers replaced with a nonzero scalar; and a member `noneF B ρ` spanning, with a nonzero scalar, the local
matrix of the identity on the source word of the decoded arrangement of every cut list of items `B`. -/
theorem c1BankSeam_exists (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X 𝐑 𝐞𝐱) :
    ∃ (nb : ℕ) (brep : Fin nb → (𝐌).LMat)
      (bankQ : Program ((Input D × ℕ) × (ℕ × List Bool × List (Fin 𝐝𝐋))) ℕ
        (prodBitEncoding (prodBitEncoding (InputBits D) NB)
          (prodBitEncoding NB (prodBitEncoding (listBitEncoding BB) (listBitEncoding (finBitEncoding 𝐝𝐋))))) NB)
      (nodesL : Program (Input D × ℕ) (List (NTok (𝐔).letters (𝐔).signature.coupons (plusBndN X (c1SharedN X))))
        (prodBitEncoding (InputBits D) NB)
        (listBitEncoding (ntokBits (plusBndN X (c1SharedN X)) (S₀ := (𝐔).signature))))
      (noneF : ArrBItems (𝐏).R.letters (c1SharedN X) (c1ArrDn X) → Equiv.Perm 𝐕 → Fin nb),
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
            c • brep (noneF B ρ)) := by
  classical
  let N := c1SharedN X
  let N' := plusBndN X N
  let Nb := max N ((Finset.univ : Finset (ArrBItems (𝐏).R.letters N (c1ArrDn X))).sup
    fun B => (c1SrcOf 𝐄𝐦 B).length)
  have hle : ∀ B : ArrBItems (𝐏).R.letters N (c1ArrDn X), (c1SrcOf 𝐄𝐦 B).length ≤ Nb := fun B =>
    le_trans (Finset.le_sup (f := fun B => (c1SrcOf 𝐄𝐦 B).length) (Finset.mem_univ B)) (le_max_right _ _)
  obtain ⟨nb, brep, hnb, hbank⟩ := c1BankZero_exists X Cp₀ finite hcoupon Nb
  obtain ⟨V, hV⟩ := plusBankEvalP_ne X Cp₀ finite hcoupon Nb nb brep hbank N'
  obtain ⟨P, hP⟩ := c1NodesPS_exists X H N
  obtain ⟨jp, hj⟩ := plusFamilyRowPS_exists X H
  let nodesL := P.comp ((projectFirst (InputBits D) NB).fanout jp)
  let addrB := prodBitEncoding (InputBits D) NB
  let maskB := listBitEncoding BB
  let labB := listBitEncoding (finBitEncoding 𝐝𝐋)
  let argsB := prodBitEncoding NB (prodBitEncoding maskB labB)
  let args := projectSecond addrB argsB
  let codes := (projectSecond NB (prodBitEncoding maskB labB)).comp args
  let mask := (projectFirst maskB labB).comp codes
  let labs := (projectSecond maskB labB).comp codes
  let off := (projectFirst NB (prodBitEncoding maskB labB)).comp args
  let nodes := (dropPreP N' (𝐔).signature).comp ((nodesL.comp (projectFirst addrB argsB)).fanout mask)
  let bankQ := V.comp ((nodes.fanout labs).fanout off)
  refine ⟨nb, brep, bankQ, nodesL, fun B ρ => (hbank ρ (Expr.id (c1SrcOf 𝐄𝐦 B))
    (show Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) ((𝐔).toMirrors (Expr.id (c1SrcOf 𝐄𝐦 B))) from
      (1 : (plusTDatum X 𝐑 𝐞𝐱).Perms)) (hle B) (hle B)).choose, hnb, ?_, ?_⟩
  · intro x r root h t ht p l b hδ u w eΛ pΛ hexp
    have hfam := hj x r root h t ht
    rw [hδ] at hfam
    obtain ⟨hu, hw⟩ := c1LamPorts_bnd X H (le_max_right (c1ArrN X) _) x r root h _ (plusRunDisc'_at_run X H h) _ _ _
      hfam p l b rfl eΛ pΛ hexp
    obtain ⟨hn1, hn2⟩ := hP x r root h _ (plusRunDisc'_at_run X H h) _ _ _ hfam p l b rfl eΛ pΛ hexp hu hw
    have hnodes : nodesL.run (x, t) = preN N' eΛ := by
      simp only [nodesL, Program.comp_run, Program.fanout_run, projectFirst_run]
      exact hn1
    refine ⟨hnodes, hn2, fun ρ qs μ => ?_⟩
    have hrun (cs : List (Fin 𝐝𝐋)) : bankQ.run ((x, t), ((Fintype.equivFin _ ρ : ℕ), qs, cs)) =
        V.run ((preN N' (dropReads (fun j => qs.getD j false) eΛ), cs), (Fintype.equivFin _ ρ : ℕ)) := by
      simp only [bankQ, nodes, labs, off, codes, mask, args, Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, hnodes, dropPreP_run]
    rw [hrun]
    exact hV (dropReads (fun j => qs.getD j false) eΛ) (narrow_dropReads N' eΛ _ hn2)
      (hu.trans (le_max_left _ _)) (hw.trans (le_max_left _ _)) ρ μ
  · intro B ρ
    obtain ⟨c, hc, hE⟩ := (hbank ρ (Expr.id (c1SrcOf 𝐄𝐦 B))
      (show Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) ((𝐔).toMirrors (Expr.id (c1SrcOf 𝐄𝐦 B))) from
        (1 : (plusTDatum X 𝐑 𝐞𝐱).Perms)) (hle B) (hle B)).choose_spec
    exact ⟨c, hc, hE⟩

/-- **The coordinate of the position of the disc of a key** standing in a closed text is the offset of the position of
the key in the closed expression. -/
theorem c1DiscData_o (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} →
      (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin 𝐝𝐋)
    {r : Record} {ws : WordProgram} {c : CExpr (𝐔).signature} {tt : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtDataOn X r tt, d.Valid (hid r tt) k) :
    hex.choose.o = offAt tt.E k.2.1 := by
  have e := (hex.choose_spec.2.offAt_append []).1
  simp only [List.append_nil, offAt_nil, Nat.add_zero] at e
  exact e.symm

/-! ## The bank program of the entries of Rule 1 -/

/-- The construction of an entry, as a number. -/
def c1EntTagP : Program 𝐈𝐧 ℕ 𝐈𝐧𝐁 NB :=
  (projectFirst NB _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))

theorem c1EntTagP_run (y : 𝐈𝐧) : (c1EntTagP (X := X)).run y = y.1.2.1.1 := by
  simp [c1EntTagP]

/-- **The bank program of the entries of Rule 1**: at an entry with a local tensor in its port, the members printed
by the bank program `bankQ` at the nodes printed by `nodesL`, the mask printed by `qsP` and the prescriptions printed by
`presP` of the local labels (`c1BankVecP`); at an entry without, the member `noneF` of the cut items printed by `arrP`
and the lift of the entry, for every local label. -/
def c1BankP {nb : ℕ} [NeZero nb] (r' : ℕ)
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
      (optionBitEncoding (finBitEncoding 𝐝𝐋))) :
    Program 𝐈𝐧 (Fin r' → Fin nb) 𝐈𝐧𝐁 (finTypeBits (Fin r' → Fin nb)) :=
  ifProgram (isNatProgram (c1EntTagP (X := X)) 1)
    (c1BankVecP bankQ (c1EntAddrP X) (c1EntRhoP X) qsP
      (c1LabCodeP (plusBndN X (c1SharedN X)) (nodesL.comp (c1EntAddrP X)) qsP (𝐓𝐋𝐔).σ
        (textLabelCode (plusTDatum X 𝐑 𝐞𝐱)) (plusRD_readerCount_pos X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
        (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a)) presP (c1EntLiftP X))
      r' nb)
    ((ofFiniteDomain (prodBitEncoding (arrItemsBits (𝐏).R.letters (c1SharedN X) (c1ArrDn X))
        (stkBits (α := Equiv.Perm 𝐕))) (finTypeBits (Fin r' → Fin nb)) (fun q => fun _ => noneF q.1 q.2)).comp
      ((arrP.comp (c1EntAddrP X)).fanout (c1EntLiftP X)))

set_option maxHeartbeats 16000000 in
/-- **The clause `hLm` at an entry without a local tensor** (Lemma 14.36, with Lemma 14.37): at an entry
`.local p none b` of the list at the root with seams whose shortened arrangement code is printed by `arrP` and bounded,
the member printed for every local label spans, with a nonzero scalar, the local matrix of the identity on the source
of the decoded arrangement at the label `1`. -/
theorem c1BankP_hLm_none {nb : ℕ} [NeZero nb] (r' : ℕ) (brep : Fin nb → (𝐌).LMat)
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
    (hnone : ∀ (B : ArrBItems (𝐏).R.letters (c1SharedN X) (c1ArrDn X)) (ρ : Equiv.Perm 𝐕),
      ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
        𝐋𝐌 (c1SrcOf 𝐄𝐦 B) ρ (Expr.id (S := 𝐄𝐦) (c1SrcOf 𝐄𝐦 B)) (1 : (plusTDatum X 𝐑 𝐞𝐱).Perms) =
          c • brep (noneF B ρ))
    {x : Input D} {r : Record} {t : ℕ} (ht : t < (plusRunList' X H.concrete 𝐬𝐜 x).length)
    {p : Word} {b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)}
    (hδ : (𝐋𝐭 x t ht).1 = .local p none b)
    (harrP : arrP.run (x, t) = itemsClip (arrCanon (𝐓𝐋𝐔).σ (𝐚 r b, [[]])).1)
    (hbnd : ArrCode.Bnd (c1ArrDn X) (c1SharedN X) (arrCanon (𝐓𝐋𝐔).σ (𝐚 r b, [[]]))) :
    ∀ l : Fin r', ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      𝐋𝐌 (decodeArr 𝐄𝐦 (𝐚 r b) [[]]).1 (𝐋𝐭 x t ht).2.2.1 (Expr.id (S := 𝐄𝐦) (decodeArr 𝐄𝐦 (𝐚 r b) [[]]).1)
          (1 : (plusTDatum X 𝐑 𝐞𝐱).Perms) =
        a • brep ((c1BankP X r' bankQ nodesL noneF arrP qsP presP).run (𝐈 x t ht) l) := by
  intro l
  have htag : (c1EntTagP (X := X)).run (𝐈 x t ht) = 0 := by
    rw [c1EntTagP_run]
    show discTag (𝐋𝐭 x t ht).1 = 0
    rw [hδ]
    rfl
  have hrun : (c1BankP X r' bankQ nodesL noneF arrP qsP presP).run (𝐈 x t ht) l =
      noneF (itemsClip (arrCanon (𝐓𝐋𝐔).σ (𝐚 r b, [[]])).1) (𝐋𝐭 x t ht).2.2.1 := by
    simp only [c1BankP, ifProgram_run, isNatProgram_run, htag, Program.comp_run, Program.fanout_run,
      ofFiniteDomain_run, c1EntAddrP_run, c1EntLiftP_run]
    rw [harrP]
    rfl
  rw [hrun]
  obtain ⟨c, hc, hE⟩ := hnone (itemsClip (arrCanon (𝐓𝐋𝐔).σ (𝐚 r b, [[]])).1) (𝐋𝐭 x t ht).2.2.1
  rw [c1SrcOf_itemsClip 𝐄𝐦 (𝐓𝐋𝐔).σ (𝐚 r b, [[]]) hbnd] at hE
  exact ⟨c, hc, hE⟩

set_option maxHeartbeats 16000000 in
/-- **The clause `hLm` at an entry with a local tensor** (Lemma 14.36, with Lemma 14.37): at an entry
`.local p (some l) b` of the list at the root with seams standing in a closed text, at a split `comp eΛ₀ eb₀` of the
expansion of its disc, with the nodes and the bank of `c1BankSeam_exists` (`hsome`), where the mask printed by `qsP`
and the prescription printed by `presP` agree with those of the key at the coordinates of the local tensor and the
listed turns cover the readers that are kept, with their names those of the prescription printed: the member printed
for every local label spans, with a nonzero scalar, the local matrix of the local tensor of the key at the explicit
labels of the local label. -/
theorem c1BankP_hLm_some {nb : ℕ} [NeZero nb] (r' : ℕ) (brep : Fin nb → (𝐌).LMat)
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
                ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
                  𝐋𝐌 u ρ ((𝐔).toMirrors (dropReads (fun j => qs.getD j false) eΛ))
                    ((𝐔).labelsToMirrors (dropReads (fun j => qs.getD j false) eΛ) μ) = c • brep ⟨_, h⟩)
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
    (hqs : ∀ j < Expr.arity eΛ₀, (qsP.run (𝐈 x t ht)).getD j false = Q (j + 1))
    (hpres : ∀ (l' : Fin r') (k : ℕ), k < Expr.arity eΛ₀ →
      presP.run (k, ((l' : ℕ), 𝐈 x t ht)) = c1PresOf tt.E tt.ps codeF nameF l' (k + 1 + hex.choose.o))
    (hcov : ∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i →
      (∀ j : Fin tt.ps.length, tt.ps.get j ≠ i + 1 + hex.choose.o) →
      (∃ z, (𝐓𝐋𝐔).kindAt 1 tt.E (i + 1 + hex.choose.o) = .reader z) →
        ∃ m ∈ js, wc.getD m 0 = i + 1 + hex.choose.o)
    (hnm : ∀ (l' : Fin r'), ∀ m ∈ js, nmF l' m = nameF l' (wc.getD m 0)) :
    ∀ l' : Fin r', ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      𝐋𝐌 hex.choose.u (𝐋𝐭 x t ht).2.2.1 (c1KeyLam hw lw b' (c1PlusLam Q eΛ₀) (c1PlusBody Q eΛ₀ eb₀) harr)
          (c1MuLamOf tt.E hw lw b' Q harr hex.choose.o (𝐋𝐭 x t ht).2.2.1 codeF (c1NameOfTurns wc js nmF) l') =
        a • brep ((c1BankP X r' bankQ nodesL noneF arrP qsP presP).run (𝐈 x t ht) l') := by
  intro l'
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
  exact c1BankVecP_keyLam_turns X brep nodesL bankQ (c1EntAddrP X) (c1EntRhoP X) qsP presP (c1EntLiftP X)
    (𝐈 x t ht) (c1EntAddrP_run X _) eΛ₀ eb₀ hnodes hn hbq (𝐋𝐭 x t ht).2.2.1 (c1EntRhoP_run X _) hw lw b' Q harr
    hex.choose.o (𝐋𝐭 x t ht).2.2.1 codeF nameF wc js nmF hqs hpres hcov hnm (c1EntLiftP_run X _) l'

end SymPlGH.Paper.Section14Record
