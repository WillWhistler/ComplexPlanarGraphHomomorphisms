module

public import SymPlGH.Paper.Section14PlusC1TurnWitN
public import SymPlGH.Paper.Section14PlusC1EntryInputs
public import SymPlGH.Paper.Section14PlusC1CupTl
public import SymPlGH.Paper.Section14PlusC1LamArity
public import SymPlGH.Paper.Section14PlusC1Q1Data
public import SymPlGH.Paper.Section14PlusC1Q1Root
public import SymPlGH.Paper.Section14PlusC1Q1DescProg
public import SymPlGH.Paper.Section14PlusC1EntryJs
public import SymPlGH.Paper.Section14PlusDiscSeamFamily
public import SymPlGH.Paper.Section14PlusHidTurnIdx

/-!
# The entries of the hidden turns of an entry of Rule 1, as a program (proof of Lemma 14.36, Lemma 14.47)

At an entry `.local p (some l) b` of the list at the root with seams, the index of the entry in the family of the disc
with seams of the root is printed (`c1TixP`), and so are the entries of the hidden turns of the local tensor: for every
turn of the written-out local tensor off the colour, in the order of the turns, the entry `c1Q1DescP` of the letter of
`T` at the cup of its carrier (`c1HidQ1P`), and the local coordinates of the hidden readers kept (`c1HidLJP`). At a
hidden turn of the window of the local tensor off the colour turns, the entry at the place of its local coordinate is
the entry of a letter of a cup of `T` off the colour carrying the turn index printed by `c1fP`, at which the coordinate
of the turn is witnessed (`c1HidTurn_desc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CompileProg (NB BB TB)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run mapWithProgram mapWithProgram_run takeP takeP_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false

/-- The stations. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The inputs of the programs of an entry. -/
local notation "𝐉" => (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D
/-- The encoding of the inputs of the programs of an entry. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)
/-- The catalogue of the expansion. -/
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
/-- The pieces. -/
local notation "𝐀" => Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))
/-- The list at the root with seams. -/
local notation "𝐋" => plusRunList' X H.concrete (plusSeamCands X)
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The text of the record. -/
local notation "𝐜𝐭" => runText X Cp r
/-- The flattening at the record. -/
local notation "𝐟𝐥" => flatten (concreteCat X) r.program
/-- The turn coordinates of the text. -/
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
/-- The letters carrying the turn coordinates of the text. -/
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
/-- The flattened term of the disc of the root. -/
local notation "𝐜𝐑" => flatten (concreteCat X) r.program (Disc.term (plusKinds (concreteCat X) r.program) tD.Δ)
/-- The turn coordinates of the flattened term of the disc of the root. -/
local notation "𝐖𝐜𝐑" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (𝐜𝐑)
/-- The turns of the written-out local tensor. -/
local notation "𝐋𝐓" l:max => (wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (flatten (concreteCat X) r.program l)).zip
  (hidCarriers X (routeTyping X) (concExtra X) (runWs X Cp r) (flatten (concreteCat X) r.program l) 0)
/-- The colour bits of the carriers of the written-out local tensor. -/
local notation "𝐜𝐨𝐥" l:max => colAt (concreteCat X) r.program (leavesFrom (flatten (concreteCat X) r.program l) 0)

/-! ## Two closed texts of the disc of the root are one -/

/-- **The closed text of the disc of the node `root` is unique.** -/
theorem plusDiscText_root_eq {r : Record} {root : ℕ} {tD tD' : PlusDiscText X Cp r}
    (h : tD.IsRoot' (plusSeamCands X) root) (h' : tD'.IsRoot' (plusSeamCands X) root) : tD = tD' := by
  obtain ⟨Δ, E, ps, hE⟩ := tD
  obtain ⟨Δ', E', ps', hE'⟩ := tD'
  have hΔ : Δ = Δ' := Option.some.inj (h.symm.trans h')
  subst hΔ
  have e := hE.symm.trans hE'
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  subst e2
  have : E = E' := by
    have := (Sigma.mk.inj_iff.mp e1).2
    have := (Sigma.mk.inj_iff.mp (eq_of_heq this)).2
    exact eq_of_heq this
  subst this
  rfl

/-! ## The index of an entry in the family -/

/-- The positions of the family of the disc with seams of the root, as a program. -/
def c1FamPosP : Program (Input D) (List (List Step)) (InputBits D) (listBitEncoding stepsBits) :=
  Classical.choose (plusFamilyPositionsS_exists X H)

/-- **The index of an entry in the family of the disc with seams of the root**, as a program: the place of its position
among the positions of the family. -/
def c1TixP : Program 𝐉 ℕ 𝐈𝐁 NB :=
  (firstIndexFramedList stepsBits).comp
    (((projectSecond (InputBits D) stepsBits).comp (c1EntXPosP X)).fanout
      ((c1FamPosP X H).comp (projectSecond _ (InputBits D))))

/-- The input and the index in the family of an entry. -/
def c1XtP : Program 𝐉 (Input D × ℕ) 𝐈𝐁 (prodBitEncoding (InputBits D) NB) :=
  (projectSecond _ (InputBits D)).fanout (c1TixP X H)

set_option maxHeartbeats 4000000 in
/-- **The index printed at an entry of the list at the root with seams is its index in the family**: at an entry
`(δ, p, ω)` of the list, `δ` is at the printed index of the family of every closed text of the disc of the root, at
the position `p`. -/
theorem c1TixP_run {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    {t : ℕ} (ht : t < (𝐋 x).length) :
    tD.Δ.family[(c1TixP X H).run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x)]? =
      some (((𝐋 x)[t]'ht).1, ((𝐋 x)[t]'ht).2.1) := by
  have hd : plusRunDisc' X H.concrete (plusSeamCands X) x = tD.Δ :=
    Option.some.inj ((plusRunDisc'_at_run X H h).symm.trans hΔ)
  have hmem : ((𝐋 x)[t]'ht) ∈ 𝐋 x := List.getElem_mem ht
  have hfam : (((𝐋 x)[t]'ht).1, ((𝐋 x)[t]'ht).2.1) ∈ tD.Δ.family := by
    rw [← hd]
    exact mem_family_of_mem_discPruned _ _ _ (mem_plusDiscList.mp hmem).1
  have hrun : (c1TixP X H).run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x) =
      (tD.Δ.family.map Prod.snd).idxOf ((𝐋 x)[t]'ht).2.1 := by
    simp only [c1TixP, c1FamPosP, Program.comp_run, Program.fanout_run, projectSecond_run, c1EntXPosP_run,
      firstIndexFramedList_run]
    rw [(Classical.choose_spec (plusFamilyPositionsS_exists X H)) x r root h, hd]
    rfl
  rw [hrun]
  have hin : ((𝐋 x)[t]'ht).2.1 ∈ tD.Δ.family.map Prod.snd := List.mem_map.mpr ⟨_, hfam, rfl⟩
  have hlt : (tD.Δ.family.map Prod.snd).idxOf ((𝐋 x)[t]'ht).2.1 < tD.Δ.family.length := by
    simpa using List.idxOf_lt_length_iff.mpr hin
  rw [List.getElem?_eq_getElem hlt]
  congr 1
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hfam
  have hnd := nodup_family tD.Δ
  have hk' : (tD.Δ.family.map Prod.snd).idxOf ((𝐋 x)[t]'ht).2.1 = k := by
    have : (tD.Δ.family.map Prod.snd)[k]'(by simpa using hk) = ((𝐋 x)[t]'ht).2.1 := by
      simp [hke]
    rw [← this]
    exact hnd.idxOf_getElem _ _
  simp only [hk', hke]

/-! ## The entries of the hidden turns -/

/-- The turns of the written-out local tensors, as a program on the entries of the family. -/
def c1LTP₀ : Program (Input D × ℕ) (List (ℕ × (ℕ × ℕ))) (prodBitEncoding (InputBits D) NB) (listBitEncoding c1TurnB) :=
  Classical.choose (c1EntryLT_exists X H)

/-- The colour bits of the carriers of the written-out local tensors, as a program. -/
def c1ColP₀ : Program ((ℕ × ℕ) × (Input D × ℕ)) Bool
    (prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding (InputBits D) NB)) BB :=
  Classical.choose (c1EntryCol_exists X H)

/-- The letters of `T` at the cup leaves of the local tensors, as a program. -/
def c1TlP₀ : Program (Input D × (List Step × ℕ)) (ℕ × ℕ)
    (prodBitEncoding (InputBits D) (prodBitEncoding stepsBits NB)) (prodBitEncoding NB NB) :=
  Classical.choose (c1Tl_exists X H H.mapCosts)

/-- **The bound of the numbers of labels of the local tensors** of the entries of Rule 1 (`c1LocalArity_bnd`). -/
def c1ArB : ℕ := Classical.choose (c1LocalArity_bnd X H)

/-- The turns of the written-out local tensor of an entry, as a program on the entries. -/
def c1HidLTP : Program 𝐉 (List (ℕ × (ℕ × ℕ))) 𝐈𝐁 (listBitEncoding c1TurnB) :=
  (c1LTP₀ X H).comp (c1XtP X H)

/-- The colour bit of a carrier of the written-out local tensor of an entry, as a program. -/
def c1HidColP : Program ((ℕ × ℕ) × 𝐉) Bool (prodBitEncoding (prodBitEncoding NB NB) 𝐈𝐁) BB :=
  (c1ColP₀ X H).comp ((projectFirst (prodBitEncoding NB NB) 𝐈𝐁).fanout
    ((c1XtP X H).comp (projectSecond (prodBitEncoding NB NB) 𝐈𝐁)))

/-- **The entry of the letter of `T` at the cup of a carrier** of the written-out local tensor of an entry, as a
program: `c1Q1DescP` at the letter printed by `c1TlP₀` at the position of the entry and the leaf of the carrier. -/
def c1HidKeyP : Program ((ℕ × ℕ) × 𝐉) ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ) (prodBitEncoding (prodBitEncoding NB NB) 𝐈𝐁)
    (prodBitEncoding OccB NB) :=
  let xz : Program ((ℕ × ℕ) × 𝐉) (Input D) (prodBitEncoding (prodBitEncoding NB NB) 𝐈𝐁) (InputBits D) :=
    (projectSecond _ (InputBits D)).comp (projectSecond (prodBitEncoding NB NB) 𝐈𝐁)
  let pz : Program ((ℕ × ℕ) × 𝐉) (List Step) (prodBitEncoding (prodBitEncoding NB NB) 𝐈𝐁) stepsBits :=
    (projectSecond (InputBits D) stepsBits).comp ((c1EntXPosP X).comp (projectSecond (prodBitEncoding NB NB) 𝐈𝐁))
  let jz : Program ((ℕ × ℕ) × 𝐉) ℕ (prodBitEncoding (prodBitEncoding NB NB) 𝐈𝐁) NB :=
    (projectFirst NB NB).comp (projectFirst (prodBitEncoding NB NB) 𝐈𝐁)
  (c1Q1DescP X H.concrete).comp (xz.fanout ((c1TlP₀ X H).comp (xz.fanout (pz.fanout jz))))

/-- **The entries of the hidden turns of an entry of Rule 1**, as a program: for every turn of the written-out local
tensor off the colour, in the order of the turns, the entry of the letter of `T` at the cup of its carrier (at most
`c1ArB` of them). -/
def c1HidQ1P : Program 𝐉 (List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) 𝐈𝐁 (listBitEncoding (prodBitEncoding OccB NB)) :=
  takeP (constant 𝐈𝐁 NB (c1ArB X H)) (c1Q1LP (c1HidLTP X H) (c1HidColP X H) (c1HidKeyP X H))

/-- **The local coordinates of the hidden readers kept of an entry of Rule 1**, as a program. -/
def c1HidLJP : Program 𝐉 (List ℕ) 𝐈𝐁 (listBitEncoding NB) :=
  c1HidLP (c1HidLTP X H) (c1HidColP X H)

theorem c1HidQ1P_length (y : 𝐉) : ((c1HidQ1P X H).run y).length ≤ c1ArB X H := by
  simp only [c1HidQ1P, takeP_run, constant_run, List.length_take]
  exact Nat.min_le_left _ _

theorem c1OffCol_congr {col col' : ℕ × ℕ → Bool} {LT : List (ℕ × (ℕ × ℕ))} (h : ∀ e ∈ LT, col e.2 = col' e.2) :
    c1OffCol col LT = c1OffCol col' LT := by
  unfold c1OffCol
  exact List.filter_congr fun e he => by rw [h e he]

set_option maxHeartbeats 16000000 in
/-- **The programs of the hidden turns at an entry of Rule 1**: at an entry `.local p (some l) b` of the list at the
root with seams, the entries printed are those of the letters of `T` at the cups of the carriers of the turns of the
written-out local tensor off the colour, in their order, and the local coordinates printed are those of the same turns. -/
theorem c1HidQ1P_run {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    {t : ℕ} (ht : t < (𝐋 x).length) {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀}
    (hδ : ((𝐋 x)[t]'ht).1 = .local u (some l) b) :
    (c1HidQ1P X H).run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x) =
        c1Q1L (𝐜𝐨𝐥 l) (fun z => (c1Q1DescP X H.concrete).run (x, (c1TlP₀ X H).run (x, (((𝐋 x)[t]'ht).2.1, z.1))))
          (𝐋𝐓 l) ∧
      (c1HidLJP X H).run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x) =
        c1HidL (𝐜𝐨𝐥 l) (𝐋𝐓 l) := by
  have hft := c1TixP_run X H h tD hΔ ht
  rw [hδ] at hft
  obtain ⟨a, b', el, qs, hl, -, -, -⟩ := c1LocalWindow_root X H h tD hΔ (List.mem_of_getElem? hft)
  have hLT : (c1HidLTP X H).run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x) = 𝐋𝐓 l := by
    simp only [c1HidLTP, c1XtP, c1LTP₀, Program.comp_run, Program.fanout_run, projectSecond_run]
    exact (Classical.choose_spec (c1EntryLT_exists X H)) x r root h tD hΔ hft hl
  have hcol : ∀ e ∈ 𝐋𝐓 l, (fun z => (c1HidColP X H).run (z, ((t, plusRunEntry' X H.concrete (plusSeamCands X) x
      ((𝐋 x)[t]'ht)), x))) e.2 = (𝐜𝐨𝐥 l) e.2 := by
    intro e he
    simp only [c1HidColP, c1XtP, c1ColP₀, Program.comp_run, Program.fanout_run, projectSecond_run, projectFirst_run]
    exact (Classical.choose_spec (c1EntryCol_exists X H)) x r root h tD hΔ hft hl e.2 (List.of_mem_zip he).2
  have hkey : ∀ z, (c1HidKeyP X H).run (z, ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x)) =
      (c1Q1DescP X H.concrete).run (x, (c1TlP₀ X H).run (x, (((𝐋 x)[t]'ht).2.1, z.1))) := by
    intro z
    simp only [c1HidKeyP, Program.comp_run, Program.fanout_run, projectSecond_run, projectFirst_run, c1EntXPosP_run]
    rfl
  have hlen : (c1Q1L (𝐜𝐨𝐥 l) (fun z => (c1Q1DescP X H.concrete).run (x, (c1TlP₀ X H).run
      (x, (((𝐋 x)[t]'ht).2.1, z.1)))) (𝐋𝐓 l)).length ≤ c1ArB X H := by
    have h1 : (c1Q1L (𝐜𝐨𝐥 l) (fun z => (c1Q1DescP X H.concrete).run (x, (c1TlP₀ X H).run
        (x, (((𝐋 x)[t]'ht).2.1, z.1)))) (𝐋𝐓 l)).length ≤ (𝐋𝐓 l).length := by
      unfold c1Q1L c1OffCol
      rw [List.length_map]
      exact List.length_filter_le _ _
    have h2 : (𝐋𝐓 l).length ≤ Expr.arity el := by
      rw [List.length_zip]
      exact (Nat.min_le_left _ _).trans (c1LocalTurns_length_le X l hl)
    have h3 : Expr.arity el ≤ c1ArB X H :=
      (Classical.choose_spec (c1LocalArity_bnd X H)) x r root h tD hΔ hft hl
    omega
  constructor
  · simp only [c1HidQ1P, takeP_run, constant_run, c1Q1LP_run, hLT]
    unfold c1Q1L
    rw [c1OffCol_congr hcol]
    simp only [hkey]
    rw [List.take_of_length_le]
    exact hlen
  · simp only [c1HidLJP, c1HidLP_run, hLT]
    unfold c1HidL
    rw [c1OffCol_congr hcol]

end SymPlGH.Paper.Section14Record
