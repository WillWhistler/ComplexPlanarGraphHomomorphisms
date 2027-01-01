module

public import SymPlGH.Paper.Section14PlusC1GivenPremisesCanon
public import SymPlGH.Paper.Section14PlusC1GivenLam

/-!
# The fact `hgiven` of an entry of Rule 1 with or without a local tensor, the arrangement code printed with its fronts shortened (Lemma 14.50, in the proof of Lemma 14.36)

The fact `hgiven` of an entry of Rule 1 for a disc `.local p lam b` with any `lam`, the arrangement code of its body
printed with its fronts shortened, where the tables of the items and tails do not change when the code is shortened
(`c1PcInP_givenGLC`, `c1PcInP_givenLC'`), and from its premises (`PlusC1GivenPremisesLC`, `plusC1Given_of_premisesLC`);
with a local tensor these are the premises `PlusC1GivenPremisesC` (`PlusC1GivenPremisesC.toLC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run)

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

open SymPlGH.Paper.StepsDiscs

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
local notation "𝐌" => plusML X 𝐑 𝐞𝐱
local notation "𝐕" => ClassVariant D DL DR C
variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐃𝐱" => Disc Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)
local notation "𝐎" => Equiv.Perm 𝐕 × Fin (𝐌).blocks

local notation "𝐔" => plusRD X 𝐑 𝐞𝐱
local notation "𝐈𝐧" => C1CandIn 𝐏 (𝐎) (Input D)
local notation "𝐈𝐧𝐁" => c1CandBits 𝐏 (𝐎) (InputBits D)

open SymPlGH.Evaluation.Summation (FramePiece frameDefBits)

local notation "𝐥𝐨" => (plusX X 𝐑 𝐞𝐱).letterOf
local notation "𝐄" => (𝐔).withMirrors.signature
local notation "𝐚" r:max b:max => arrBodyItems 𝐂 (Record.program r) 𝐥𝐨 b
local notation "𝐚𝐜" r:max b:max => arrCanon (𝐓𝐋𝐔).σ (arrBodyItems 𝐂 (Record.program r) 𝐥𝐨 b, [[]])
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐞𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦" => routeMatM (plusCore X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

variable {N Dn : ℕ} (arrP : Program (Input D × ℕ) (ArrBItems (𝐏).R.letters N Dn) (prodBitEncoding (InputBits D) NB)
  (arrItemsBits (𝐏).R.letters N Dn))
  {r nb : ℕ} [NeZero r] (bankP : Program 𝐈𝐧 (Fin r → Fin nb) 𝐈𝐧𝐁 (finTypeBits (Fin r → Fin nb)))
  {Ex : Type} [Fintype Ex] [DecidableEq Ex] (exP : Program 𝐈𝐧 Ex 𝐈𝐧𝐁 (finTypeBits Ex))
  (ep : Program (Input D) (List (DiscEntry 𝐏 × (𝐎))) (InputBits D)
      (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (dir : Fin r → (𝐌).PRow) (topC : Fin r → (plusTDatum X 𝐑 𝐞𝐱).Perms) (brep : Fin nb → (𝐌).LMat)
  (itemsF : ArrCode (𝐔).letters → Ex → Equiv.Perm 𝐕 → Fin r →
    List (C1RItem 𝐄 (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) (Equiv.Perm 𝐕) (𝐌).blocks))
  (tailF : ArrCode (𝐔).letters → Ex → Equiv.Perm 𝐕 → Fin r → C1RTail 𝐄 (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝))
  (baseP : Program 𝐈𝐧 ℕ 𝐈𝐧𝐁 NB) (lP : Program (ℕ × 𝐈𝐧) ℕ (prodBitEncoding NB 𝐈𝐧𝐁) NB)

section Generic

variable (S : Section14Concrete X Cp) (dsc : Input D → 𝐃𝐱) (wk : Input D → List (List Step × WrapKey))

local notation "𝐋" x => plusRunListG X S dsc x
local notation "𝐲" x:max i:max hi:max =>
  (((i, plusRunEntryG X wk x ((𝐋 x)[i]'hi)), x) : 𝐈𝐧)

set_option maxHeartbeats 4000000 in
/-- **The fact `hgiven` of an entry of Rule 1, with or without a local tensor, at any root valid at the outcome** (Lemma 14.50, in the proof of Lemma 14.36), the arrangement code printed with its fronts shortened and the tables of the items and tails not changed by the shortening: at an
outcome, at a key of the list of the keys whose disc is a construction (C1) with a local tensor in its port, whose
arrangement code is bounded and printed by the program of the arrangement, with the facts of the key restricted to the
earlier stations at the arrangement code of its body, the local tensor `Λ'` whose local matrices are nonzero multiples
of the members printed by the bank program, the items and tails of the local labels those of the tables, and the
relations of the indices of the local labels and of the direction relations of the candidate rows: the pieces printed
are the pieces of the symbolic pieces of its shape, those using a later row dropped, and the set of the nonzero values
is their union. -/
theorem c1PcInP_givenGLC {x : Input D} {r₀ : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r₀, root))
    (hv : (dsc x).Valid (plusKinds 𝐂 r₀.program))
    (he : ep.run x = (𝐋 x).map (plusRunEntryG X wk x))
    {i : ℕ} (hi : i < (𝐋 x).length)
    {p : Word} {lam : Option (Term Letter (Section14Composite.Piece 𝐏))} {b : Body Letter (Section14Composite.Piece 𝐏)}
    (hδ : (𝐋 x)[i].1 = .local p lam b)
    (ha : arrP.run (x, i) = itemsClip (𝐚𝐜 r₀ b).1)
    (hb : ArrCode.Bnd Dn N (𝐚𝐜 r₀ b))
    (hI : ∀ a e ρ, itemsF (arrCanon (𝐓𝐋𝐔).σ a) e ρ = itemsF a e ρ)
    (hT : ∀ a e ρ, tailF (arrCanon (𝐓𝐋𝐔).σ a) e ρ = tailF a e ρ)
    {u : List (Fin (𝐔).letters)} {Λ' : Expr 𝐄 u (decodeArr 𝐄 (𝐚 r₀ b) [[]]).1}
    {μΛF : Fin r → Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) Λ'}
    {Z : Type} {dom : Z → Prop} {val : Z → (𝐌).PRow} {μΛ : Z → Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) Λ'}
    {kk : Z → (plusTDatum X 𝐑 𝐞𝐱).Perms}
    {lab : Z → (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.Local (𝐫𝐝) (plusTDatum X 𝐑 𝐞𝐱).Perms}
    {fill : Z → (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.Filling (𝐫𝐝) (plusTDatum X 𝐑 𝐞𝐱).Perms} {loc : Z → Fin r}
    {innerV : Fin (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.holes → Fin (𝐌).blocks → Z → (𝐌).PRow}
    {innerTop : Fin (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.holes → Z → (plusTDatum X 𝐑 𝐞𝐱).Perms}
    {code : Fin (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.holes → Fin (𝐌).blocks → Z → Fin r}
    (F : SafeC1Facts (plusMLs X 𝐑 𝐞𝐱) (𝐓𝐋𝐔) (𝐦) (plusTwist X 𝐑 𝐞𝐱) (𝐡𝐫) (plusAct X 𝐑 𝐞𝐱) dir topC
      (𝐋 x)[i].2.2.1 (𝐋 x)[i].2.2.2 (𝐚 r₀ b) [[]] Λ' μΛF
      (itemsF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1) (tailF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1)
      (fun l _ => c1CondOf (plusTD_laws X 𝐑 𝐞𝐱) (𝐓𝐋𝐔) (𝐦) (plusTwist X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
        (𝐋 x)[i].2.2.1 (𝐚 r₀ b) [[]] Λ' μΛF (itemsF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1)
        (tailF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1) l)
      dom val μΛ kk lab fill loc innerV innerTop code
      (fun j c => plusRunIndexG X S dsc x ((𝐋 x)[i].2.1 ++ childArmPos false lam.isSome
        ((bodyDiscPaths b).getD j.val (.bend [], [])).2)
        (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2 j, c) < i))
    (hLm : ∀ l, ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ u (𝐋 x)[i].2.2.1 * 1) (𝐋 x)[i].2.2.1 Λ' (μΛF l) 1 1) =
        a • brep (bankP.run (𝐲 x i hi) l))
    (Rl : ℕ → Z → Prop)
    (hlabel : ∀ l : Fin r, lP.run ((l : ℕ), 𝐲 x i hi) < plusDiscIdx (r := r) (baseP.run (𝐲 x i hi)) i)
    (hL : ∀ (l : Fin r) z, Rl (lP.run ((l : ℕ), 𝐲 x i hi)) z ↔ dom z ∧ loc z = l)
    (hD : ∀ j c, plusRunIndexG X S dsc x ((𝐋 x)[i].2.1 ++ childArmPos false lam.isSome
        ((bodyDiscPaths b).getD j.val (.bend [], [])).2)
        (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2 j, c) < i →
      ∀ (κ : Fin r) z, Rl (plusDirIdx (baseP.run (𝐲 x i hi)) (plusRunIndexG X S dsc x ((𝐋 x)[i].2.1 ++
        childArmPos false lam.isSome ((bodyDiscPaths b).getD j.val (.bend [], [])).2)
        (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2 j, c)) κ) z ↔
        dom z ∧ innerV j c z ≠ 0 ∧ code j c z = κ) :
    ∃ pcs, (c1PcInP X arrP bankP exP ep dir topC brep itemsF tailF baseP lP).run (𝐲 x i hi) = some pcs ∧
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ k ∈ pc.2, k < plusDiscIdx (r := r) (baseP.run (𝐲 x i hi)) i) ∧
      ∀ z, (dom z ∧ val z ≠ 0) ↔ dom z ∧ ∃ pc ∈ pcs, ∀ k ∈ pc.2, Rl k z := by
  have ha' : (c1ArrInP X arrP).run (𝐲 x i hi) = itemsClip (𝐚𝐜 r₀ b).1 := by rw [c1ArrInP_run]; exact ha
  have hs : (c1ShapeP X arrP bankP exP).run (𝐲 x i hi) =
      ((itemsClip (𝐚𝐜 r₀ b).1, exP.run (𝐲 x i hi)), bankP.run (𝐲 x i hi), (𝐋 x)[i].2.2.1, (𝐋 x)[i].2.2.2) := by
    rw [c1ShapeP_run]; rw [ha]; rfl
  have hA : c1ArrOf (itemsClip (N := N) (Dn := Dn) (𝐚𝐜 r₀ b).1) = 𝐚𝐜 r₀ b :=
    c1ArrOf_itemsClip (𝐚𝐜 r₀ b).1 hb.1.2 hb.1.1
  have hrec := c1ArrCanon_recode X (𝐚 r₀ b)
  have hdir : ∀ (j : Fin (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.holes) (c : Fin (𝐌).blocks) (κ : Fin r),
      (rawC1DirP (𝐌).blocks r baseP (c1CandRowP ep (c1ArrInP X arrP)) c1CandParentP).run
        (((j : ℕ), (c : ℕ), (κ : ℕ)), 𝐲 x i hi) =
      plusDirIdx (baseP.run (𝐲 x i hi)) (plusRunIndexG X S dsc x ((𝐋 x)[i].2.1 ++ childArmPos false lam.isSome
        ((bodyDiscPaths b).getD j.val (.bend [], [])).2)
        (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2 j, c)) κ :=
    fun j c κ => c1CandDirP_runGC X ep S dsc wk (c1ArrInP X arrP) h hv he hi hδ ha' hb j c κ baseP
  have G := safeC1_given_sym (plusTwist_laws X 𝐑 𝐞𝐱) (plusTwistsLetters X 𝐑 𝐞𝐱) F (fun l => brep (bankP.run (𝐲 x i hi) l))
    hLm Fin.val (fun l => lP.run (l, 𝐲 x i hi))
    (fun d => (rawC1DirP (𝐌).blocks r baseP (c1CandRowP ep (c1ArrInP X arrP)) c1CandParentP).run (d, 𝐲 x i hi))
    Rl (plusDiscIdx (r := r) (baseP.run (𝐲 x i hi)) i) hlabel
    (fun j c κ => (Iff.of_eq (congrArg (· < plusDiscIdx (r := r) (baseP.run (𝐲 x i hi)) i) (hdir j c κ))).trans
      (safeC1Dir_lt_iff κ)) hL
    (fun j c hok κ z => (Iff.of_eq (congrArg (fun k => Rl k z) (hdir j c κ))).trans (hD j c hok κ z))
  refine ⟨_, c1PcInP_run X arrP bankP exP ep dir topC brep itemsF tailF baseP lP (𝐲 x i hi), ?_⟩
  rw [hs]
  simp only [c1Tab]
  rw [hA, hI, hT]
  erw [c1KeySymM_congr_code (l₁ := 𝐚 r₀ b) (t₁ := [[]]) (hp := hrec.2.1) (hh := hrec.2.2) ..]
  exact G


end Generic

section Seam

local notation "𝐋" x => plusRunList' X H.concrete (plusSeamCands X) x
local notation "𝐲" x:max i:max hi:max =>
  (((i, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[i]'hi)), x) : 𝐈𝐧)


set_option maxHeartbeats 4000000 in
/-- **The fact `hgiven` of an entry of Rule 1, with or without a local tensor, at the root with seams** (Lemma 14.50, in the proof of Lemma 14.36), the arrangement code printed with its fronts shortened and the tables of the items and tails not changed by the shortening: at an
outcome, at a key of the list of the keys whose disc is a construction (C1) with a local tensor in its port, whose
arrangement code is bounded and printed by the program of the arrangement, with the facts of the key restricted to the
earlier stations at the arrangement code of its body, the local tensor `Λ'` whose local matrices are nonzero multiples
of the members printed by the bank program, the items and tails of the local labels those of the tables, and the
relations of the indices of the local labels and of the direction relations of the candidate rows: the pieces printed
are the pieces of the symbolic pieces of its shape, those using a later row dropped, and the set of the nonzero values
is their union. -/
theorem c1PcInP_givenLC' {x : Input D} {r₀ : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r₀, root))
    (he : ep.run x = (𝐋 x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {i : ℕ} (hi : i < (𝐋 x).length)
    {p : Word} {lam : Option (Term Letter (Section14Composite.Piece 𝐏))} {b : Body Letter (Section14Composite.Piece 𝐏)}
    (hδ : (𝐋 x)[i].1 = .local p lam b)
    (ha : arrP.run (x, i) = itemsClip (𝐚𝐜 r₀ b).1)
    (hb : ArrCode.Bnd Dn N (𝐚𝐜 r₀ b))
    (hI : ∀ a e ρ, itemsF (arrCanon (𝐓𝐋𝐔).σ a) e ρ = itemsF a e ρ)
    (hT : ∀ a e ρ, tailF (arrCanon (𝐓𝐋𝐔).σ a) e ρ = tailF a e ρ)
    {u : List (Fin (𝐔).letters)} {Λ' : Expr 𝐄 u (decodeArr 𝐄 (𝐚 r₀ b) [[]]).1}
    {μΛF : Fin r → Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) Λ'}
    {Z : Type} {dom : Z → Prop} {val : Z → (𝐌).PRow} {μΛ : Z → Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) Λ'}
    {kk : Z → (plusTDatum X 𝐑 𝐞𝐱).Perms}
    {lab : Z → (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.Local (𝐫𝐝) (plusTDatum X 𝐑 𝐞𝐱).Perms}
    {fill : Z → (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.Filling (𝐫𝐝) (plusTDatum X 𝐑 𝐞𝐱).Perms} {loc : Z → Fin r}
    {innerV : Fin (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.holes → Fin (𝐌).blocks → Z → (𝐌).PRow}
    {innerTop : Fin (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.holes → Z → (plusTDatum X 𝐑 𝐞𝐱).Perms}
    {code : Fin (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.holes → Fin (𝐌).blocks → Z → Fin r}
    (F : SafeC1Facts (plusMLs X 𝐑 𝐞𝐱) (𝐓𝐋𝐔) (𝐦) (plusTwist X 𝐑 𝐞𝐱) (𝐡𝐫) (plusAct X 𝐑 𝐞𝐱) dir topC
      (𝐋 x)[i].2.2.1 (𝐋 x)[i].2.2.2 (𝐚 r₀ b) [[]] Λ' μΛF
      (itemsF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1) (tailF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1)
      (fun l _ => c1CondOf (plusTD_laws X 𝐑 𝐞𝐱) (𝐓𝐋𝐔) (𝐦) (plusTwist X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
        (𝐋 x)[i].2.2.1 (𝐚 r₀ b) [[]] Λ' μΛF (itemsF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1)
        (tailF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1) l)
      dom val μΛ kk lab fill loc innerV innerTop code
      (fun j c => plusRunIndex' X H.concrete (plusSeamCands X) x ((𝐋 x)[i].2.1 ++ childArmPos false lam.isSome
        ((bodyDiscPaths b).getD j.val (.bend [], [])).2)
        (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2 j, c) < i))
    (hLm : ∀ l, ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ u (𝐋 x)[i].2.2.1 * 1) (𝐋 x)[i].2.2.1 Λ' (μΛF l) 1 1) =
        a • brep (bankP.run (𝐲 x i hi) l))
    (Rl : ℕ → Z → Prop)
    (hlabel : ∀ l : Fin r, lP.run ((l : ℕ), 𝐲 x i hi) < plusDiscIdx (r := r) (baseP.run (𝐲 x i hi)) i)
    (hL : ∀ (l : Fin r) z, Rl (lP.run ((l : ℕ), 𝐲 x i hi)) z ↔ dom z ∧ loc z = l)
    (hD : ∀ j c, plusRunIndex' X H.concrete (plusSeamCands X) x ((𝐋 x)[i].2.1 ++ childArmPos false lam.isSome
        ((bodyDiscPaths b).getD j.val (.bend [], [])).2)
        (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2 j, c) < i →
      ∀ (κ : Fin r) z, Rl (plusDirIdx (baseP.run (𝐲 x i hi)) (plusRunIndex' X H.concrete (plusSeamCands X) x ((𝐋 x)[i].2.1 ++
        childArmPos false lam.isSome ((bodyDiscPaths b).getD j.val (.bend [], [])).2)
        (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2 j, c)) κ) z ↔
        dom z ∧ innerV j c z ≠ 0 ∧ code j c z = κ) :
    ∃ pcs, (c1PcInP X arrP bankP exP ep dir topC brep itemsF tailF baseP lP).run (𝐲 x i hi) = some pcs ∧
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ k ∈ pc.2, k < plusDiscIdx (r := r) (baseP.run (𝐲 x i hi)) i) ∧
      ∀ z, (dom z ∧ val z ≠ 0) ↔ dom z ∧ ∃ pc ∈ pcs, ∀ k ∈ pc.2, Rl k z :=
  c1PcInP_givenGLC X (S := H.concrete) (dsc := plusRunDisc' X H.concrete (plusSeamCands X))
    (wk := plusRunWrapKeys' X H.concrete (plusSeamCands X))
    arrP bankP exP ep dir topC brep itemsF tailF baseP lP h (plusRunDisc'_valid X H h) he hi hδ ha hb hI hT F hLm Rl hlabel
    hL hD

set_option maxHeartbeats 4000000 in
/-- **The premises of the fact `hgiven` of an entry of Rule 1, with or without a local tensor, at the root with seams**, at the record `r₀` of an outcome,
a domain `dom`, values `val` and members `Rl`: the disc of the key is a construction (C1), with a local tensor in its
port or none, its arrangement code bounded and printed by the program of the arrangement, and for some local tensor `Λ'` with
its labels, the facts of the key restricted to the earlier stations, the local matrices nonzero multiples of the
members printed by the bank program, and the relations of the indices of the local labels and of the direction
relations of the candidate rows (the premises of `c1PcInP_givenLC'`). -/
def PlusC1GivenPremisesLC (x : Input D) (r₀ : Record) {i : ℕ} (hi : i < (𝐋 x).length) {Z : Type} (dom : Z → Prop)
    (val : Z → (𝐌).PRow) (Rl : ℕ → Z → Prop) : Prop :=
  ∃ (p : Word) (lam : Option (Term Letter (Section14Composite.Piece 𝐏))) (b : Body Letter (Section14Composite.Piece 𝐏)),
    (𝐋 x)[i].1 = .local p lam b ∧ arrP.run (x, i) = itemsClip (𝐚𝐜 r₀ b).1 ∧ ArrCode.Bnd Dn N (𝐚𝐜 r₀ b) ∧
    ∃ (u : List (Fin (𝐔).letters)) (Λ' : Expr 𝐄 u (decodeArr 𝐄 (𝐚 r₀ b) [[]]).1)
      (μΛF : Fin r → Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) Λ')
      (μΛ : Z → Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) Λ') (kk : Z → (plusTDatum X 𝐑 𝐞𝐱).Perms)
      (lab : Z → (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.Local (𝐫𝐝) (plusTDatum X 𝐑 𝐞𝐱).Perms)
      (fill : Z → (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.Filling (𝐫𝐝) (plusTDatum X 𝐑 𝐞𝐱).Perms) (loc : Z → Fin r)
      (innerV : Fin (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.holes → Fin (𝐌).blocks → Z → (𝐌).PRow)
      (innerTop : Fin (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.holes → Z → (plusTDatum X 𝐑 𝐞𝐱).Perms)
      (code : Fin (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.holes → Fin (𝐌).blocks → Z → Fin r),
    SafeC1Facts (plusMLs X 𝐑 𝐞𝐱) (𝐓𝐋𝐔) (𝐦) (plusTwist X 𝐑 𝐞𝐱) (𝐡𝐫) (plusAct X 𝐑 𝐞𝐱) dir topC
      (𝐋 x)[i].2.2.1 (𝐋 x)[i].2.2.2 (𝐚 r₀ b) [[]] Λ' μΛF
      (itemsF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1) (tailF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1)
      (fun l _ => c1CondOf (plusTD_laws X 𝐑 𝐞𝐱) (𝐓𝐋𝐔) (𝐦) (plusTwist X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
        (𝐋 x)[i].2.2.1 (𝐚 r₀ b) [[]] Λ' μΛF (itemsF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1)
        (tailF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1) l)
      dom val μΛ kk lab fill loc innerV innerTop code
      (fun j c => plusRunIndex' X H.concrete (plusSeamCands X) x ((𝐋 x)[i].2.1 ++ childArmPos false lam.isSome
        ((bodyDiscPaths b).getD j.val (.bend [], [])).2)
        (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2 j, c) < i) ∧
    (∀ l, ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ u (𝐋 x)[i].2.2.1 * 1) (𝐋 x)[i].2.2.1 Λ' (μΛF l) 1 1) =
        a • brep (bankP.run (𝐲 x i hi) l)) ∧
    (∀ l : Fin r, lP.run ((l : ℕ), 𝐲 x i hi) < plusDiscIdx (r := r) (baseP.run (𝐲 x i hi)) i) ∧
    (∀ (l : Fin r) z, Rl (lP.run ((l : ℕ), 𝐲 x i hi)) z ↔ dom z ∧ loc z = l) ∧
    ∀ j c, plusRunIndex' X H.concrete (plusSeamCands X) x ((𝐋 x)[i].2.1 ++ childArmPos false lam.isSome
        ((bodyDiscPaths b).getD j.val (.bend [], [])).2)
        (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2 j, c) < i →
      ∀ (κ : Fin r) z, Rl (plusDirIdx (baseP.run (𝐲 x i hi)) (plusRunIndex' X H.concrete (plusSeamCands X) x
        ((𝐋 x)[i].2.1 ++ childArmPos false lam.isSome ((bodyDiscPaths b).getD j.val (.bend [], [])).2)
        (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2 j, c)) κ) z ↔
        dom z ∧ innerV j c z ≠ 0 ∧ code j c z = κ

set_option maxHeartbeats 4000000 in
/-- **The fact `hgiven` of an entry of Rule 1 at the root with seams from its premises** (`c1PcInP_givenLC'`). -/
theorem plusC1Given_of_premisesLC {x : Input D} {r₀ : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r₀, root))
    (he : ep.run x = (𝐋 x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {i : ℕ} (hi : i < (𝐋 x).length) {Z : Type} {dom : Z → Prop} {val : Z → (𝐌).PRow} {Rl : ℕ → Z → Prop}
    (hI : ∀ a e ρ, itemsF (arrCanon (𝐓𝐋𝐔).σ a) e ρ = itemsF a e ρ)
    (hT : ∀ a e ρ, tailF (arrCanon (𝐓𝐋𝐔).σ a) e ρ = tailF a e ρ)
    (hP : PlusC1GivenPremisesLC X H arrP bankP exP dir topC brep itemsF tailF baseP lP x r₀ hi dom val Rl) :
    ∃ pcs, (c1PcInP X arrP bankP exP ep dir topC brep itemsF tailF baseP lP).run (𝐲 x i hi) = some pcs ∧
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ k ∈ pc.2, k < plusDiscIdx (r := r) (baseP.run (𝐲 x i hi)) i) ∧
      ∀ z, (dom z ∧ val z ≠ 0) ↔ dom z ∧ ∃ pc ∈ pcs, ∀ k ∈ pc.2, Rl k z := by
  obtain ⟨p, lam, b, hδ, ha, hb, u, Λ', μΛF, μΛ, kk, lab, fill, loc, innerV, innerTop, code, F, hLm, hlabel, hL, hD⟩ :=
    hP
  exact c1PcInP_givenLC' X H arrP bankP exP ep dir topC brep itemsF tailF baseP lP h he hi hδ ha hb hI hT F hLm Rl hlabel hL hD


set_option maxHeartbeats 4000000 in
/-- **The premises with a local tensor are premises with or without one.** -/
theorem PlusC1GivenPremisesC.toLC {x : Input D} {r₀ : Record} {i : ℕ} {hi : i < (𝐋 x).length} {Z : Type}
    {dom : Z → Prop} {val : Z → (𝐌).PRow} {Rl : ℕ → Z → Prop}
    (hP : PlusC1GivenPremisesC X H arrP bankP exP dir topC brep itemsF tailF baseP lP x r₀ hi dom val Rl) :
    PlusC1GivenPremisesLC X H arrP bankP exP dir topC brep itemsF tailF baseP lP x r₀ hi dom val Rl := by
  obtain ⟨p, lΛ, b, hδ, rest⟩ := hP
  exact ⟨p, some lΛ, b, hδ, rest⟩

end Seam

end SymPlGH.Paper.Section14Record
