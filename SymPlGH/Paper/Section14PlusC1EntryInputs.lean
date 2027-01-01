module

public import SymPlGH.Paper.Section14PlusC1TurnWitN
public import SymPlGH.Paper.Section14PlusC1LamPorts
public import SymPlGH.Paper.Section14PlusC1LeafWords
public import SymPlGH.Paper.Section14PlusC1LegExC
public import SymPlGH.Paper.Section14PlusC1ColourTest
public import SymPlGH.Paper.Section14PlusC1EntrySearch
public import SymPlGH.Paper.Section14PlusC1TurnIdx

/-!
# The program facts of the entries of Rule 1 at the root with seams, at one width bound (proof of Lemma 14.36)

One bound `c1SharedN` of the words serves every program of the entries of Rule 1 of the list at the root with seams:
the arrangement code with its fronts shortened is printed and bounded (`c1EntryArr_exists`, with at most `c1ArrDn`
items), the items and the last leg read at the shortened code do not change when the code is shortened
(`c1ItemsFC_hI`, `c1TailFC_hT`), the local tensor is printed (`c1EntryLam_exists`), the turns of its written-out
form with their carriers (`c1EntryLT_exists`) and the colour bits at the carriers (`c1EntryCol_exists`). With the
entry search, the positions and the turn indices, the turn index of `T` printed at every hidden turn of an entry is
witnessed (`c1EntryWit_exists`), given the letters of `T` at the cups of the hidden turns (`tlP`). The address, the lift
and its index are read off the input of an entry (`c1EntAddrP`, `c1EntLiftP`, `c1EntRhoP`).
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

/-- **The width bound of the entries of Rule 1**: the shortened arrangement codes and the local tensors. -/
def c1SharedN : ℕ := max (c1ArrN X) (c1LamN X)

/-! ## The address, the lift and its index of an entry -/

/-- The input and the index of an entry. -/
def c1EntAddrP : Program 𝐈𝐧 (Input D × ℕ) 𝐈𝐧𝐁 (prodBitEncoding (InputBits D) NB) :=
  (projectSecond _ _).fanout ((projectFirst _ _).comp (projectFirst _ _))

theorem c1EntAddrP_run (y : 𝐈𝐧) : (c1EntAddrP X).run y = (y.2, y.1.1) := by
  simp [c1EntAddrP]

/-- The lift of an entry. -/
def c1EntLiftP : Program 𝐈𝐧 (Equiv.Perm 𝐕) 𝐈𝐧𝐁 (stkBits (α := Equiv.Perm 𝐕)) :=
  (ofFiniteDomain (finTypeBits (𝐎)) (stkBits (α := Equiv.Perm 𝐕)) Prod.fst).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))

theorem c1EntLiftP_run (y : 𝐈𝐧) : (c1EntLiftP X).run y = y.1.2.2.1 := by
  simp [c1EntLiftP]

/-- The index of the lift of an entry. -/
def c1EntRhoP : Program 𝐈𝐧 ℕ 𝐈𝐧𝐁 NB :=
  (ofFiniteDomain (finTypeBits (𝐎)) NB (fun o => (Fintype.equivFin _ o.1 : ℕ))).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))

theorem c1EntRhoP_run (y : 𝐈𝐧) : (c1EntRhoP X).run y = (Fintype.equivFin _ y.1.2.2.1 : ℕ) := by
  simp [c1EntRhoP]

/-! ## The items read at the shortened code -/

theorem c1ItemsFC_hI {Dn M r' : ℕ} (r₁ r₂ : ℕ) :
    ∀ (a : ArrCode (𝐔).letters) (e : C1LegEx Dn M) (ρ : Equiv.Perm 𝐕),
      (fun l : Fin r' => c1ItemsFC X r₁ r₂ (arrCanon (𝐓𝐋𝐔).σ a) e ρ l) = fun l => c1ItemsFC X r₁ r₂ a e ρ l :=
  fun a e ρ => funext fun l => c1ItemsFC_canon X r₁ r₂ a e ρ l

theorem c1TailFC_hT {Dn M r' : ℕ} (r₁ r₂ : ℕ) :
    ∀ (a : ArrCode (𝐔).letters) (e : C1LegEx Dn M) (ρ : Equiv.Perm 𝐕),
      (fun l : Fin r' => c1TailFC X r₁ r₂ (arrCanon (𝐓𝐋𝐔).σ a) e ρ l) = fun l => c1TailFC X r₁ r₂ a e ρ l :=
  fun a e ρ => funext fun l => c1TailFC_canon X r₁ r₂ a e ρ l

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

/-! ## The shortened arrangement code -/

set_option maxHeartbeats 4000000 in
/-- **The shortened arrangement code of every entry of Rule 1 at the root with seams is printed and bounded**, at the
width bound `c1SharedN` and at most `c1ArrDn` items. -/
theorem c1EntryArr_exists :
    ∃ arrP : Program (Input D × ℕ) (ArrBItems (𝐏).R.letters (c1SharedN X) (c1ArrDn X))
        (prodBitEncoding (InputBits D) NB) (arrItemsBits (𝐏).R.letters (c1SharedN X) (c1ArrDn X)),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ t (ht : t < (plusRunList' X H.concrete 𝐬𝐜 x).length),
          ∀ (p : Word) (lam : Option (Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)))
            (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)),
            (plusRunList' X H.concrete 𝐬𝐜 x)[t].1 = .local p lam b →
            arrP.run (x, t) = itemsClip (arrCanon (𝐓𝐋𝐔).σ (arrBodyItems 𝐂 r.program 𝐥𝐨 b, [[]])).1 ∧
              ArrCode.Bnd (c1ArrDn X) (c1SharedN X) (arrCanon (𝐓𝐋𝐔).σ (arrBodyItems 𝐂 r.program 𝐥𝐨 b, [[]])) := by
  obtain ⟨arrP, harr⟩ := c1ArrItemsPSC_exists X H (c1SharedN X) (c1ArrDn X)
  exact ⟨arrP, fun x r root h t ht p lam b hb => ⟨harr x r root h t ht p lam b hb,
    c1ArrCanon_bnd X H (le_max_left _ _) le_rfl x r root h t ht p lam b hb⟩⟩

/-! ## The local tensor, its turns and its colour bits -/

set_option maxHeartbeats 4000000 in
/-- **The local tensor in the port of every entry of Rule 1 of the family of the disc with seams of the root**, as
one program, with no premise on its width. -/
theorem c1EntryLam_exists :
    ∃ lamC : Program (Input D × ℕ) (CExpr (plusDataAt X 𝐑 𝐞𝐱).R.signature) (prodBitEncoding (InputBits D) NB)
        compressBits,
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ tD : PlusDiscText X Cp r, tD.IsRoot' 𝐬𝐜 root →
          ∀ {t : ℕ} {u : Word} {l : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)}
            {b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)} {p : List Step},
            tD.Δ.family[t]? = some (Disc.local u (some l) b, p) →
            ∀ {a b' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} {el : Expr (plusRD X 𝐑 𝐞𝐱).signature a b'} {qs : List ℕ},
              CExpr.expandVars 𝐗 (runWs X Cp r) (flatten 𝐂 r.program l) = some (⟨a, b', el⟩, qs) →
              lamC.run (x, t) = flatten 𝐂 r.program l := by
  obtain ⟨lamC, hlamC⟩ := discLamCS_exists X H.concrete H.mapCosts
    (detTreeP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod)
      (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm) (c1SharedN X)
  refine ⟨lamC, fun x r root h tD hΔ t u l b p hfam a b' el qs hl => ?_⟩
  obtain ⟨hu, hw⟩ := c1LamPorts_bnd X H (le_max_right (c1ArrN X) _) x r root h tD.Δ hΔ t _ p hfam u l b rfl el qs hl
  exact hlamC x r root h tD.Δ hΔ t _ p hfam u l b rfl el qs hl hu hw

/-- The lengths of the words of the expansion, as a program of the input and an index. -/
def c1LensP : Program (Input D × ℕ) (List ℕ) (prodBitEncoding (InputBits D) NB) (listBitEncoding NB) :=
  wordLensProgram.comp ((plusDiscWsP X H.concrete).comp (projectFirst _ _))

set_option maxHeartbeats 4000000 in
/-- **The turns of the written-out local tensor of every entry of Rule 1 with their carriers**, as one program (the
premise `hLT` of `c1fP_witOnN`). -/
theorem c1EntryLT_exists :
    ∃ LTP : Program (Input D × ℕ) (List (ℕ × (ℕ × ℕ))) (prodBitEncoding (InputBits D) NB) (listBitEncoding c1TurnB),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ tD : PlusDiscText X Cp r, tD.IsRoot' 𝐬𝐜 root →
          ∀ {t : ℕ} {u : Word} {l : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)}
            {b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)} {p : List Step},
            tD.Δ.family[t]? = some (Disc.local u (some l) b, p) →
            ∀ {a b' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} {el : Expr (plusRD X 𝐑 𝐞𝐱).signature a b'} {qs : List ℕ},
              CExpr.expandVars 𝐗 (runWs X Cp r) (flatten 𝐂 r.program l) = some (⟨a, b', el⟩, qs) →
              LTP.run (x, t) = (wordCoords (runWs X Cp r) 𝐗 (plusWp X 𝐑 𝐞𝐱 (runWs X Cp r))
                (flatten 𝐂 r.program l)).zip (hidCarriers X 𝐑 𝐞𝐱 (runWs X Cp r) (flatten 𝐂 r.program l) 0) := by
  obtain ⟨lamC, hlamC⟩ := c1EntryLam_exists X H
  refine ⟨c1LocTurnsP (c1AnnP X lamC (c1LensP X H)) (c1LensP X H) (plusBndM X (c1SharedN X)),
    fun x r root h tD hΔ t u l b p hfam a b' el qs hl => ?_⟩
  obtain ⟨hu, hw⟩ := c1LamPorts_bnd X H (le_max_right (c1ArrN X) _) x r root h tD.Δ hΔ t _ p hfam u l b rfl el qs hl
  refine c1LocTurnsP_eq' X lamC (c1LensP X H) (plusBndM X (c1SharedN X)) (runWs X Cp r) (x, t)
    (hlamC x r root h tD hΔ hfam hl) ?_ hl ?_
  · simp only [c1LensP, Program.comp_run, projectFirst_run, plusDiscWsP_run X H.concrete h, wordLensProgram_run]
    rfl
  · exact c1LeafWords_bnd X H (c1SharedN X) x r root h tD.Δ hΔ t _ p hfam u l b rfl el qs hl hu hw

set_option maxHeartbeats 4000000 in
/-- **The colour bits at the carriers of the written-out local tensor of every entry of Rule 1**, as one program, with
no premise on its width. -/
theorem c1EntryCol_exists :
    ∃ colP : Program ((ℕ × ℕ) × (Input D × ℕ)) Bool
        (prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding (InputBits D) NB)) BB,
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ tD : PlusDiscText X Cp r, tD.IsRoot' 𝐬𝐜 root →
          ∀ {t : ℕ} {u : Word} {l : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)}
            {b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)} {p : List Step},
            tD.Δ.family[t]? = some (Disc.local u (some l) b, p) →
            ∀ {a b' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} {el : Expr (plusRD X 𝐑 𝐞𝐱).signature a b'} {qs : List ℕ},
              CExpr.expandVars 𝐗 (runWs X Cp r) (flatten 𝐂 r.program l) = some (⟨a, b', el⟩, qs) →
              ∀ z ∈ hidCarriers X 𝐑 𝐞𝐱 (runWs X Cp r) (flatten 𝐂 r.program l) 0,
                colP.run (z, (x, t)) = colAt 𝐂 r.program (leavesFrom (flatten 𝐂 r.program l) 0) z := by
  obtain ⟨colP, hcol⟩ := c1ColP_exists X H (c1SharedN X)
  refine ⟨colP, fun x r root h tD hΔ t u l b p hfam a b' el qs hl => ?_⟩
  obtain ⟨hu, hw⟩ := c1LamPorts_bnd X H (le_max_right (c1ArrN X) _) x r root h tD.Δ hΔ t _ p hfam u l b rfl el qs hl
  exact hcol x r root h tD hΔ hfam hl hu hw

/-! ## The witnessed turn indices -/

set_option maxHeartbeats 16000000 in
open Classical in
/-- **The turn index of `T` printed at every hidden turn of an entry of Rule 1 is witnessed** (`PlusTurnWitOnN`, on
every set `Z` of tuples of `T`), by the programs of the entry search, of the positions, of the turns of the local
tensors and of the turn indices, given the letters of `T` at the cups of the hidden turns (`tlP`, with their images
under `lm` the letters of the disc at cups of nodes of the program). -/
theorem c1EntryWit_exists :
    ∃ (entP : Program (Input D × ℕ) (ℕ × ℕ) (prodBitEncoding (InputBits D) NB) (prodBitEncoding NB NB))
      (posP : Program (Input D × ℕ) (List Step) (prodBitEncoding (InputBits D) NB) stepsBits)
      (LTP : Program (Input D × ℕ) (List (ℕ × (ℕ × ℕ))) (prodBitEncoding (InputBits D) NB) (listBitEncoding c1TurnB))
      (tiP : Program (Input D × (ℕ × ℕ)) ℕ (prodBitEncoding (InputBits D) (prodBitEncoding NB NB)) NB),
      ∀ (tlP : Program (Input D × (List Step × ℕ)) (ℕ × ℕ)
          (prodBitEncoding (InputBits D) (prodBitEncoding stepsBits NB)) (prodBitEncoding NB NB))
        {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
        (tT : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' 𝐬𝐜 root)
        (Z : plusTextTupleOf tT.hE → Prop) (lm : ℕ × ℕ → ℕ × ℕ)
        {tix : ℕ} {u : Word} {l : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)}
        {b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)} {p : List Step}
        (hfamt : tD.Δ.family[tix]? = some (Disc.local u (some l) b, p))
        {a b' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} {el : Expr (plusRD X 𝐑 𝐞𝐱).signature a b'} {qs : List ℕ}
        (hl : CExpr.expandVars 𝐗 (runWs X Cp r) (flatten 𝐂 r.program l) = some (⟨a, b', el⟩, qs))
        (htl : ∀ {jloc : ℕ} {a : Letter}, (jloc, CExpr.cup (𝐂.leafAddr r.program a, false)) ∈
            leavesFrom (flatten 𝐂 r.program l) 0 → a ∈ 𝐂.letters → 𝐂.isColour a = false →
          lm (tlP.run (x, (p, jloc))) = (compressedBase (flatten 𝐂 r.program
            (Disc.term (plusKinds 𝐂 r.program) tD.Δ)) (p ++ [.compL]) 0 + jloc, 0) ∧
            ∃ w bb, ((tlP.run (x, (p, jloc))).1, CExpr.cup (w, bb)) ∈ leavesFrom (runText X Cp r) 0 ∧
              w < 𝐂.n0 r.program ∧ (portWordAt (runWs X Cp r) (w, bb))[(tlP.run (x, (p, jloc))).2]? = some a)
        {m : ℕ} (hm : m ∈ c1HidTurns (wordCoords (runWs X Cp r) 𝐗 (plusWp X 𝐑 𝐞𝐱 (runWs X Cp r))
            (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) tD.Δ)))
          (plusColourCoords X 𝐑 𝐞𝐱 𝐂 r.program (runWs X Cp r)
            (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) tD.Δ)))
          (offAt tD.E p) (Expr.arity el)),
        PlusTurnWitOnN X tT tD Z lm ((wordCoords (runWs X Cp r) 𝐗 (plusWp X 𝐑 𝐞𝐱 (runWs X Cp r))
            (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) tD.Δ))).getD m 0)
          ((c1fP entP posP LTP tlP tiP).run (x, (wordCoords (runWs X Cp r) 𝐗 (plusWp X 𝐑 𝐞𝐱 (runWs X Cp r))
            (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) tD.Δ))).getD m 0)) := by
  obtain ⟨entP, hent⟩ := c1EntP_exists X H
  obtain ⟨posP, hpos⟩ := c1PosP_exists X H
  obtain ⟨LTP, hLT⟩ := c1EntryLT_exists X H
  obtain ⟨tiP, hti⟩ := c1TurnIdxP_exists X H.concrete
  refine ⟨entP, posP, LTP, tiP, fun tlP x r root h tT tD hΔ Z lm tix u l b p hfamt a b' el qs hl htl m hm => ?_⟩
  exact c1fP_witOnN X H entP posP LTP tlP tiP h tT tD hΔ Z lm hfamt hl
    (hent x r root h tD hΔ hfamt hl) (hpos x r root h tD hΔ hfamt) (hLT x r root h tD hΔ hfamt hl) htl
    (hti x r root h) hm

end SymPlGH.Paper.Section14Record
