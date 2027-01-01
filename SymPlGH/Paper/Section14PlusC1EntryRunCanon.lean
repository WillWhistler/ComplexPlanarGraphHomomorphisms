module

public import SymPlGH.Paper.Section14PlusC1EntryRunSeam
public import SymPlGH.Paper.Section14PlusDiscFamilyBoundHelp
public import SymPlGH.Paper.Section14PlusC1ArrCanon

/-!
# The pieces of an entry of Rule 1 read at the arrangement code with its fronts shortened (Lemma 14.50, in the proof of Lemma 14.36)

A front is a string of factors of any length (Section 14.10), so the arrangement code of the body of an entry of Rule 1
is printed with its fronts shortened (`arrCanon`): the shortened code has the same children, the same decoded port and
the same number of holes. The candidate rows and the direction indices of an entry read at the shortened code are those
at the code (`c1CandRowP_slotGC`, `c1CandDirP_runGC`), and where the tables of the items and tails do not change when the
code is shortened (as for `c1ItemsFC`, `c1TailFC`), the facts `hgiven` and `hstep` of an entry of Rule 1 hold with the
shortened code printed (`c1PcInP_givenGC`, `c1Out_stepGC`, `c1PcInP_givenC'`, `c1Out_stepC'`), with the same conclusions.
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
local notation "𝐚𝐜'" l:max => arrCanon (𝐓𝐋𝐔).σ (l, [[]])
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

/-- **Shortening the fronts keeps the children, the decoded port and the number of holes.** -/
theorem c1ArrCanon_recode (l : List (ArrItem (𝐔).letters)) :
    childArmPaths (𝐚𝐜' l).1 = childArmPaths l ∧
    (decodeArr 𝐄 (𝐚𝐜' l).1 (𝐚𝐜' l).2).1 = (decodeArr 𝐄 l [[]]).1 ∧
    (decodeArr 𝐄 (𝐚𝐜' l).1 (𝐚𝐜' l).2).2.2.holes = (decodeArr 𝐄 l [[]]).2.2.holes :=
  c1_recode_structure 𝐄 (arrItemCanon (𝐓𝐋𝐔).σ) (fun _ v p q => ⟨frontCanon (𝐓𝐋𝐔).σ v, p, q, rfl⟩)
    (fun _ w => ⟨w, rfl⟩) l [[]]

/-- The items read at the shortened code do not change when the code is shortened, as tables. -/
theorem c1ItemsFC_canonF {Dn' M' r' : ℕ} (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (e : C1LegEx Dn' M')
    (ρ : Equiv.Perm 𝐕) :
    (c1ItemsFC X r₁ r₂ (arrCanon (𝐓𝐋𝐔).σ a) e ρ : Fin r' → _) = c1ItemsFC X r₁ r₂ a e ρ :=
  funext (c1ItemsFC_canon X r₁ r₂ a e ρ)

/-- The last legs read at the shortened code do not change when the code is shortened, as tables. -/
theorem c1TailFC_canonF {Dn' M' r' : ℕ} (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (e : C1LegEx Dn' M')
    (ρ : Equiv.Perm 𝐕) :
    (c1TailFC X r₁ r₂ (arrCanon (𝐓𝐋𝐔).σ a) e ρ : Fin r' → _) = c1TailFC X r₁ r₂ a e ρ :=
  funext (c1TailFC_canon X r₁ r₂ a e ρ)

section Generic

variable (S : Section14Concrete X Cp) (dsc : Input D → 𝐃𝐱) (wk : Input D → List (List Step × WrapKey))

local notation "𝐋" x => plusRunListG X S dsc x
local notation "𝐲" x:max i:max hi:max =>
  (((i, plusRunEntryG X wk x ((𝐋 x)[i]'hi)), x) : 𝐈𝐧)
local notation "𝐅" r:max b:max => (decodeArr 𝐄 (arrBodyItems 𝐂 (Record.program r) 𝐥𝐨 b) [[]]).2.2

open SymPlGH.Record.Direct.CoreProg (inProgram inProgram_run)

set_option maxHeartbeats 1800000 in
/-- The exact candidate row lookup of an entry of Rule 1 at a root valid at the outcome, with the arrangement code
printed with its fronts shortened. -/
theorem c1CandRowP_slotGC {eA : BitEncoding (ArrBItems (𝐔).letters N Dn)}
    (aP : Program 𝐈𝐧 (ArrBItems (𝐔).letters N Dn) 𝐈𝐧𝐁 eA)
    {x : Input D} {r₀ : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r₀, root)) (hv : (dsc x).Valid (plusKinds 𝐂 r₀.program))
    (he : ep.run x = (𝐋 x).map (plusRunEntryG X wk x))
    {i : ℕ} (hi : i < (𝐋 x).length)
    {p : Word} {lam : Option (Term Letter (Section14Composite.Piece 𝐏))} {b : Body Letter (Section14Composite.Piece 𝐏)}
    (hδ : (𝐋 x)[i].1 = .local p lam b)
    (ha : aP.run (𝐲 x i hi) = itemsClip (𝐚𝐜 r₀ b).1)
    (hb : ArrCode.Bnd Dn N (𝐚𝐜 r₀ b)) (j : Fin (𝐅 r₀ b).holes) (c : Fin (𝐌).blocks) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let pp := (𝐋 x)[i].2.1 ++ childArmPos false lam.isSome e.2
    let ρ := c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r₀ b) j
    ((c1CandRowP ep aP).run (𝐲 x i hi))[j.val * (𝐌).blocks + c.val]? =
      some (plusRunIndexG X S dsc x pp (ρ, c)) := by
  intro e pp ρ
  let y := 𝐲 x i hi
  have hentry : (c1CandEntryP (eI := InputBits D) (P := 𝐏) (Ω := 𝐎)).run y =
      discEntryOf (wk x) (.local p lam b, (𝐋 x)[i].2.1) := by
    change discEntryOf (wk x) ((𝐋 x)[i].1, (𝐋 x)[i].2.1) = _
    rw [hδ]
  have hpath : ((rawC1PathsP c1CandEntryP aP).run y)[j.val]? = some pp :=
    rawC1PathsP_slot_of_paths _ aP y _ p lam b _ hentry 𝐂 r₀.program 𝐥𝐨 𝐄 ha hb.1.2 hb.1.1
      (c1ArrCanon_recode X (𝐚 r₀ b)).1 j
  have hbody : ChildBody (𝐋 x)[i].1 false lam b := ⟨p,hδ⟩
  have hoff := (childRunGeometryG X S dsc h hv hi hbody j).2.2
  exact rawC1RowP_plus_slotG X S dsc wk (inProgram ep) (rawC1PathsP c1CandEntryP aP)
    y x he hpath (ρ,c) hoff

set_option maxHeartbeats 1800000 in
/-- The raw direction index of an entry of Rule 1 at a root valid at the outcome, including unreached blocks, with the
arrangement code printed with its fronts shortened. -/
theorem c1CandDirP_runGC {eA : BitEncoding (ArrBItems (𝐔).letters N Dn)}
    (aP : Program 𝐈𝐧 (ArrBItems (𝐔).letters N Dn) 𝐈𝐧𝐁 eA)
    {x : Input D} {r₀ : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r₀, root)) (hv : (dsc x).Valid (plusKinds 𝐂 r₀.program))
    (he : ep.run x = (𝐋 x).map (plusRunEntryG X wk x))
    {i : ℕ} (hi : i < (𝐋 x).length)
    {p : Word} {lam : Option (Term Letter (Section14Composite.Piece 𝐏))} {b : Body Letter (Section14Composite.Piece 𝐏)}
    (hδ : (𝐋 x)[i].1 = .local p lam b)
    (ha : aP.run (𝐲 x i hi) = itemsClip (𝐚𝐜 r₀ b).1)
    (hb : ArrCode.Bnd Dn N (𝐚𝐜 r₀ b)) (j : Fin (𝐅 r₀ b).holes) (c : Fin (𝐌).blocks)
    {r' : ℕ} (κ : Fin r') (baseP : Program 𝐈𝐧 ℕ 𝐈𝐧𝐁 NB) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let pp := (𝐋 x)[i].2.1 ++ childArmPos false lam.isSome e.2
    let ρ := c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r₀ b) j
    (rawC1DirP (𝐌).blocks r' baseP (c1CandRowP ep aP) c1CandParentP).run
      ((j.val, c.val, κ.val), 𝐲 x i hi) =
        plusDirIdx (baseP.run (𝐲 x i hi)) (plusRunIndexG X S dsc x pp (ρ,c)) κ := by
  intro e pp ρ
  exact rawC1DirP_run _ _ _ _ _ _ _ _ _ (c1CandRowP_slotGC X ep S dsc wk aP h hv he hi hδ ha hb j c)

set_option maxHeartbeats 4000000 in
/-- **The fact `hgiven` of an entry of Rule 1 at any root valid at the outcome** (Lemma 14.50, in the proof of Lemma 14.36), the arrangement code printed with its fronts shortened and the tables of the items and tails not changed by the shortening: at an
outcome, at a key of the list of the keys whose disc is a construction (C1) with a local tensor in its port, whose
arrangement code is bounded and printed by the program of the arrangement, with the facts of the key restricted to the
earlier stations at the arrangement code of its body, the local tensor `Λ'` whose local matrices are nonzero multiples
of the members printed by the bank program, the items and tails of the local labels those of the tables, and the
relations of the indices of the local labels and of the direction relations of the candidate rows: the pieces printed
are the pieces of the symbolic pieces of its shape, those using a later row dropped, and the set of the nonzero values
is their union. -/
theorem c1PcInP_givenGC {x : Input D} {r₀ : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r₀, root))
    (hv : (dsc x).Valid (plusKinds 𝐂 r₀.program))
    (he : ep.run x = (𝐋 x).map (plusRunEntryG X wk x))
    {i : ℕ} (hi : i < (𝐋 x).length)
    {p : Word} {lΛ : Term Letter (Section14Composite.Piece 𝐏)} {b : Body Letter (Section14Composite.Piece 𝐏)}
    (hδ : (𝐋 x)[i].1 = .local p (some lΛ) b)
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
      (fun j c => plusRunIndexG X S dsc x ((𝐋 x)[i].2.1 ++ childArmPos false true
        ((bodyDiscPaths b).getD j.val (.bend [], [])).2)
        (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2 j, c) < i))
    (hLm : ∀ l, ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ u (𝐋 x)[i].2.2.1 * 1) (𝐋 x)[i].2.2.1 Λ' (μΛF l) 1 1) =
        a • brep (bankP.run (𝐲 x i hi) l))
    (Rl : ℕ → Z → Prop)
    (hlabel : ∀ l : Fin r, lP.run ((l : ℕ), 𝐲 x i hi) < plusDiscIdx (r := r) (baseP.run (𝐲 x i hi)) i)
    (hL : ∀ (l : Fin r) z, Rl (lP.run ((l : ℕ), 𝐲 x i hi)) z ↔ dom z ∧ loc z = l)
    (hD : ∀ j c, plusRunIndexG X S dsc x ((𝐋 x)[i].2.1 ++ childArmPos false true
        ((bodyDiscPaths b).getD j.val (.bend [], [])).2)
        (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2 j, c) < i →
      ∀ (κ : Fin r) z, Rl (plusDirIdx (baseP.run (𝐲 x i hi)) (plusRunIndexG X S dsc x ((𝐋 x)[i].2.1 ++
        childArmPos false true ((bodyDiscPaths b).getD j.val (.bend [], [])).2)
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
      plusDirIdx (baseP.run (𝐲 x i hi)) (plusRunIndexG X S dsc x ((𝐋 x)[i].2.1 ++ childArmPos false true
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


set_option maxHeartbeats 4000000 in
/-- **The fact `hstep` of an entry of Rule 1 at any root** (Lemma 14.50, in the proof of Lemma 14.36), the arrangement code printed with its fronts shortened and the tables of the items and tails not changed by the shortening: with the
facts of the key restricted to the earlier stations and the members printed by the bank program, every nonzero value
is a nonzero multiple of the direction of the code `c1Out` of the shape of the key at its local label and any codes of
the candidate keys (at most `Hb` of them) agreeing with the codes of the keys at the stations of the actual chain. -/
theorem c1Out_stepGC (Hb : ℕ) {x : Input D} {r₀ : Record} {i : ℕ} (hi : i < (𝐋 x).length)
    {b : Body Letter (Section14Composite.Piece 𝐏)}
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
    {ok : Fin (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.holes → Fin (𝐌).blocks → Prop}
    (F : SafeC1Facts (plusMLs X 𝐑 𝐞𝐱) (𝐓𝐋𝐔) (𝐦) (plusTwist X 𝐑 𝐞𝐱) (𝐡𝐫) (plusAct X 𝐑 𝐞𝐱) dir topC
      (𝐋 x)[i].2.2.1 (𝐋 x)[i].2.2.2 (𝐚 r₀ b) [[]] Λ' μΛF
      (itemsF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1) (tailF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1)
      (fun l _ => c1CondOf (plusTD_laws X 𝐑 𝐞𝐱) (𝐓𝐋𝐔) (𝐦) (plusTwist X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
        (𝐋 x)[i].2.2.1 (𝐚 r₀ b) [[]] Λ' μΛF (itemsF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1)
        (tailF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1) l)
      dom val μΛ kk lab fill loc innerV innerTop code ok)
    (hLm : ∀ l, ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ u (𝐋 x)[i].2.2.1 * 1) (𝐋 x)[i].2.2.1 Λ' (μΛF l) 1 1) =
        a • brep (bankP.run (𝐲 x i hi) l))
    (hrange : ∀ z, dom z → lineDir (routeLetters X).K.K (val z) ∈ Set.range dir) {z : Z} (hz : dom z)
    (hne : val z ≠ 0) (cs : List (Fin r)) (hlen : cs.length ≤ Hb)
    (hcs : ∀ j : Fin (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.holes, cs.getD ((j : ℕ) * (𝐌).blocks + (c1HoleSts (𝐓𝐋𝐔) (𝐡𝐫) (𝐋 x)[i].2.2.1 (𝐋 x)[i].2.2.2 (𝐚 r₀ b) [[]]
        (lab z) j : ℕ)) 0 =
      code j (c1HoleSts (𝐓𝐋𝐔) (𝐡𝐫) (𝐋 x)[i].2.2.1 (𝐋 x)[i].2.2.2 (𝐚 r₀ b) [[]] (lab z) j) z) :
    ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      val z = a • dir (c1Out X 𝐑 𝐞𝐱 dir topC brep itemsF tailF Hb ((c1ShapeP X arrP bankP exP).run (𝐲 x i hi)) (loc z) cs) := by
  have hs : (c1ShapeP X arrP bankP exP).run (𝐲 x i hi) =
      ((itemsClip (𝐚𝐜 r₀ b).1, exP.run (𝐲 x i hi)), bankP.run (𝐲 x i hi), (𝐋 x)[i].2.2.1, (𝐋 x)[i].2.2.2) := by
    rw [c1ShapeP_run]; rw [ha]; rfl
  have hA : c1ArrOf (itemsClip (N := N) (Dn := Dn) (𝐚𝐜 r₀ b).1) = 𝐚𝐜 r₀ b :=
    c1ArrOf_itemsClip (𝐚𝐜 r₀ b).1 hb.1.2 hb.1.1
  have hrec := c1ArrCanon_recode X (𝐚 r₀ b)
  have G := safeC1_step_M (plusTwist_laws X 𝐑 𝐞𝐱) (plusTwistsLetters X 𝐑 𝐞𝐱) F
    (fun l => brep (bankP.run (𝐲 x i hi) l)) hLm hrange hz hne
    (fun j c => cs.getD ((j : ℕ) * (𝐌).blocks + (c : ℕ)) 0) hcs
  rw [hs]
  simp only [c1Out, hlen, ite_true]
  rw [hA, hI, hT]
  obtain ⟨a, ha0, hG⟩ := G
  refine ⟨a, ha0, hG.trans ?_⟩
  congr 2
  exact (c1ChainLineM_congr_code (cs := fun m c => cs.getD (m * (𝐌).blocks + c) 0) (l₁ := 𝐚 r₀ b)
    (t₁ := [[]]) (hp := hrec.2.1) (hh := hrec.2.2) ..).symm

end Generic

section Seam

local notation "𝐋" x => plusRunList' X H.concrete (plusSeamCands X) x
local notation "𝐲" x:max i:max hi:max =>
  (((i, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[i]'hi)), x) : 𝐈𝐧)

set_option maxHeartbeats 4000000 in
/-- **The fact `hgiven` of an entry of Rule 1 at the root with seams** (Lemma 14.50, in the proof of Lemma 14.36), the arrangement code printed with its fronts shortened and the tables of the items and tails not changed by the shortening: at an
outcome, at a key of the list of the keys whose disc is a construction (C1) with a local tensor in its port, whose
arrangement code is bounded and printed by the program of the arrangement, with the facts of the key restricted to the
earlier stations at the arrangement code of its body, the local tensor `Λ'` whose local matrices are nonzero multiples
of the members printed by the bank program, the items and tails of the local labels those of the tables, and the
relations of the indices of the local labels and of the direction relations of the candidate rows: the pieces printed
are the pieces of the symbolic pieces of its shape, those using a later row dropped, and the set of the nonzero values
is their union. -/
theorem c1PcInP_givenC' {x : Input D} {r₀ : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r₀, root))
    (he : ep.run x = (𝐋 x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {i : ℕ} (hi : i < (𝐋 x).length)
    {p : Word} {lΛ : Term Letter (Section14Composite.Piece 𝐏)} {b : Body Letter (Section14Composite.Piece 𝐏)}
    (hδ : (𝐋 x)[i].1 = .local p (some lΛ) b)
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
      (fun j c => plusRunIndex' X H.concrete (plusSeamCands X) x ((𝐋 x)[i].2.1 ++ childArmPos false true
        ((bodyDiscPaths b).getD j.val (.bend [], [])).2)
        (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2 j, c) < i))
    (hLm : ∀ l, ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ u (𝐋 x)[i].2.2.1 * 1) (𝐋 x)[i].2.2.1 Λ' (μΛF l) 1 1) =
        a • brep (bankP.run (𝐲 x i hi) l))
    (Rl : ℕ → Z → Prop)
    (hlabel : ∀ l : Fin r, lP.run ((l : ℕ), 𝐲 x i hi) < plusDiscIdx (r := r) (baseP.run (𝐲 x i hi)) i)
    (hL : ∀ (l : Fin r) z, Rl (lP.run ((l : ℕ), 𝐲 x i hi)) z ↔ dom z ∧ loc z = l)
    (hD : ∀ j c, plusRunIndex' X H.concrete (plusSeamCands X) x ((𝐋 x)[i].2.1 ++ childArmPos false true
        ((bodyDiscPaths b).getD j.val (.bend [], [])).2)
        (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2 j, c) < i →
      ∀ (κ : Fin r) z, Rl (plusDirIdx (baseP.run (𝐲 x i hi)) (plusRunIndex' X H.concrete (plusSeamCands X) x ((𝐋 x)[i].2.1 ++
        childArmPos false true ((bodyDiscPaths b).getD j.val (.bend [], [])).2)
        (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2 j, c)) κ) z ↔
        dom z ∧ innerV j c z ≠ 0 ∧ code j c z = κ) :
    ∃ pcs, (c1PcInP X arrP bankP exP ep dir topC brep itemsF tailF baseP lP).run (𝐲 x i hi) = some pcs ∧
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ k ∈ pc.2, k < plusDiscIdx (r := r) (baseP.run (𝐲 x i hi)) i) ∧
      ∀ z, (dom z ∧ val z ≠ 0) ↔ dom z ∧ ∃ pc ∈ pcs, ∀ k ∈ pc.2, Rl k z :=
  c1PcInP_givenGC X (S := H.concrete) (dsc := plusRunDisc' X H.concrete (plusSeamCands X))
    (wk := plusRunWrapKeys' X H.concrete (plusSeamCands X))
    arrP bankP exP ep dir topC brep itemsF tailF baseP lP h (plusRunDisc'_valid X H h) he hi hδ ha hb hI hT F hLm Rl hlabel
    hL hD


set_option maxHeartbeats 4000000 in
/-- **The fact `hstep` of an entry of Rule 1 at the root with seams** (Lemma 14.50, in the proof of Lemma 14.36), the arrangement code printed with its fronts shortened and the tables of the items and tails not changed by the shortening: with the
facts of the key restricted to the earlier stations and the members printed by the bank program, every nonzero value
is a nonzero multiple of the direction of the code `c1Out` of the shape of the key at its local label and any codes of
the candidate keys (at most `Hb` of them) agreeing with the codes of the keys at the stations of the actual chain. -/
theorem c1Out_stepC' (Hb : ℕ) {x : Input D} {r₀ : Record} {i : ℕ} (hi : i < (𝐋 x).length)
    {b : Body Letter (Section14Composite.Piece 𝐏)}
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
    {ok : Fin (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.holes → Fin (𝐌).blocks → Prop}
    (F : SafeC1Facts (plusMLs X 𝐑 𝐞𝐱) (𝐓𝐋𝐔) (𝐦) (plusTwist X 𝐑 𝐞𝐱) (𝐡𝐫) (plusAct X 𝐑 𝐞𝐱) dir topC
      (𝐋 x)[i].2.2.1 (𝐋 x)[i].2.2.2 (𝐚 r₀ b) [[]] Λ' μΛF
      (itemsF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1) (tailF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1)
      (fun l _ => c1CondOf (plusTD_laws X 𝐑 𝐞𝐱) (𝐓𝐋𝐔) (𝐦) (plusTwist X 𝐑 𝐞𝐱) (plusAct X 𝐑 𝐞𝐱)
        (𝐋 x)[i].2.2.1 (𝐚 r₀ b) [[]] Λ' μΛF (itemsF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1)
        (tailF (𝐚 r₀ b, [[]]) (exP.run (𝐲 x i hi)) (𝐋 x)[i].2.2.1) l)
      dom val μΛ kk lab fill loc innerV innerTop code ok)
    (hLm : ∀ l, ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ u (𝐋 x)[i].2.2.1 * 1) (𝐋 x)[i].2.2.1 Λ' (μΛF l) 1 1) =
        a • brep (bankP.run (𝐲 x i hi) l))
    (hrange : ∀ z, dom z → lineDir (routeLetters X).K.K (val z) ∈ Set.range dir) {z : Z} (hz : dom z)
    (hne : val z ≠ 0) (cs : List (Fin r)) (hlen : cs.length ≤ Hb)
    (hcs : ∀ j : Fin (decodeArr 𝐄 (𝐚 r₀ b) [[]]).2.2.holes, cs.getD ((j : ℕ) * (𝐌).blocks + (c1HoleSts (𝐓𝐋𝐔) (𝐡𝐫) (𝐋 x)[i].2.2.1 (𝐋 x)[i].2.2.2 (𝐚 r₀ b) [[]]
        (lab z) j : ℕ)) 0 =
      code j (c1HoleSts (𝐓𝐋𝐔) (𝐡𝐫) (𝐋 x)[i].2.2.1 (𝐋 x)[i].2.2.2 (𝐚 r₀ b) [[]] (lab z) j) z) :
    ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      val z = a • dir (c1Out X 𝐑 𝐞𝐱 dir topC brep itemsF tailF Hb ((c1ShapeP X arrP bankP exP).run (𝐲 x i hi)) (loc z) cs) :=
  c1Out_stepGC X (S := H.concrete) (dsc := plusRunDisc' X H.concrete (plusSeamCands X))
    (wk := plusRunWrapKeys' X H.concrete (plusSeamCands X))
    arrP bankP exP dir topC brep itemsF tailF Hb hi ha hb hI hT F hLm hrange hz hne cs hlen hcs

end Seam

end SymPlGH.Paper.Section14Record
