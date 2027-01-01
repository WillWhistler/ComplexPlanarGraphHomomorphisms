module

public import SymPlGH.Paper.Section14PlusC1HidQ1
public import SymPlGH.Paper.Section14PlusC1BankSeam
public import SymPlGH.Paper.Section14PlusC3RootLink
public import SymPlGH.Paper.Section14PlusDiscFamilyStartRoot

/-!
# The mask of the colour turns at the entries of Rule 1 (Lemma 14.36)

The bank only reads a mask up to the arity of the local tensor.  Print the mask up to the
uniform bound on these arities and use the colour test on the turns of the entry.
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
/-- The turns of the written-out local tensor. -/
local notation "𝐋𝐓" l:max => (wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (flatten (concreteCat X) r.program l)).zip
  (hidCarriers X (routeTyping X) (concExtra X) (runWs X Cp r) (flatten (concreteCat X) r.program l) 0)
/-- The colour bits of the carriers of the written-out local tensor. -/
local notation "𝐜𝐨𝐥" l:max => colAt (concreteCat X) r.program (leavesFrom (flatten (concreteCat X) r.program l) 0)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐋𝐭" x:max t:max ht:max => (𝐋 x)[t]'ht
local notation "𝐈" x:max t:max ht:max => ((t, plusRunEntry' X H.concrete (plusSeamCands X) x (𝐋𝐭 x t ht)), x)

attribute [local irreducible] routeKeyData plusCore plusTD
set_option maxHeartbeats 6000000

/-- The colour mask used by the bank program at an entry. -/
def c1EntryQsP : Program 𝐉 (List Bool) 𝐈𝐁 (listBitEncoding BB) :=
  c1QsLP (c1HidLTP X H) (c1HidColP X H) (constant 𝐈𝐁 (listBitEncoding NB) (List.range (c1ArB X H)))

open Classical in
theorem c1EntryQsP_run {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    {t : ℕ} (ht : t < (𝐋 x).length) {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀}
    (hδ : (𝐋𝐭 x t ht).1 = .local u (some l) b)
    {a b' : List (Fin (𝐔).letters)} {el : Expr (𝐔).signature a b'} {qs : List ℕ}
    (hl : CExpr.expandVars 𝐗 (runWs X Cp r) (flatten 𝐂 r.program l) = some (⟨a, b', el⟩, qs))
    {j : ℕ} (hj : j < Expr.arity el) :
    ((c1EntryQsP X H).run (𝐈 x t ht)).getD j false =
      plusColourCoordsOn X r tD.toOn (j + 1 + offAt tD.E (𝐋𝐭 x t ht).2.1) := by
  have hft := c1TixP_run X H h tD hΔ ht
  rw [hδ] at hft
  have hLT : (c1HidLTP X H).run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x) = 𝐋𝐓 l := by
    simp only [c1HidLTP, c1XtP, c1LTP₀, Program.comp_run, Program.fanout_run, projectSecond_run]
    exact (Classical.choose_spec (c1EntryLT_exists X H)) x r root h tD hΔ hft hl
  have hcol : ∀ e ∈ 𝐋𝐓 l, (fun z => (c1HidColP X H).run (z, ((t, plusRunEntry' X H.concrete (plusSeamCands X) x
      ((𝐋 x)[t]'ht)), x))) e.2 = (𝐜𝐨𝐥 l) e.2 := by
    intro e he
    simp only [c1HidColP, c1XtP, c1ColP₀, Program.comp_run, Program.fanout_run, projectSecond_run, projectFirst_run]
    exact (Classical.choose_spec (c1EntryCol_exists X H)) x r root h tD hΔ hft hl e.2 (List.of_mem_zip he).2
  have h3 : Expr.arity el ≤ c1ArB X H :=
    (Classical.choose_spec (c1LocalArity_bnd X H)) x r root h tD hΔ hft hl
  have hroot := c1Qs_root X H h tD hΔ (List.mem_of_getElem? hft) hl hj
  simp only [c1EntryQsP, c1QsLP_run, hLT, constant_run, List.length_range]
  refine Eq.trans ?_ hroot
  rw [c1QsL_getD _ _ (lt_of_lt_of_le hj h3), c1QsL_getD _ _ hj]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨e, he, he1, hc⟩
    exact ⟨e, he, he1, (hcol e he).symm.trans hc⟩
  · rintro ⟨e, he, he1, hc⟩
    exact ⟨e, he, he1, (hcol e he).trans hc⟩

/-- The mask agrees on every index read by the local tensor of the entry. -/
theorem c1EntryQsP_hqs {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    {t : ℕ} (ht : t < (𝐋 x).length) {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀}
    (hδ : (𝐋𝐭 x t ht).1 = .local u (some l) b)
    (hex : ∃ d : PlusDiscAtDataOn X r tD.toOn, d.Valid (plusHidOn X r tD.toOn) (𝐋𝐭 x t ht))
    {w : List (Fin (𝐔).letters)} (eΛ₀ : Expr (𝐔).signature hex.choose.u w)
    (eb₀ : Expr (𝐔).signature w hex.choose.v) (he₀ : hex.choose.e = Expr.comp eΛ₀ eb₀) (Q : ℕ → Bool)
    (hQ : ∀ i, Q i = plusColourCoordsOn X r tD.toOn (i + hex.choose.o)) :
    ∀ j < Expr.arity eΛ₀, ((c1EntryQsP X H).run (𝐈 x t ht)).getD j false = Q (j + 1) := by
  obtain ⟨w₁, eΛ, eb, pΛ, pb, hexp, -, he⟩ := plusKeyC1_split X (plusHidOn X) hex hδ
  have hcomp : Expr.comp eΛ₀ eb₀ = Expr.comp eΛ eb := he₀.symm.trans he
  obtain ⟨rfl, h1, -⟩ := Expr.comp.inj hcomp
  obtain rfl := eq_of_heq h1
  intro j hj
  rw [hQ, c1DiscData_o X (plusHidOn X) hex]
  exact c1EntryQsP_run X H h tD hΔ ht hδ hexp hj

variable [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]
variable (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth)
local notation "rd" => plusRootRunOf X H.concrete
  (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))))
  (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program
    (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod)
    (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI))
  (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))
local notation "𝐭𝐃" x:max r:max tT:max => (rd x r tT).tD

/-- The mask premise of the bank at the data used for the root. -/
theorem c1EntryQsP_hqs_root {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (𝐋 x).length) {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀}
    (hδ : (𝐋𝐭 x t ht).1 = .local u (some l) b) (tT : PlusClosedText X Cp r) :
    ∀ (hex : ∃ d : PlusDiscAtDataOn X r (𝐭𝐃 x r tT), d.Valid (plusHidOn X r (𝐭𝐃 x r tT)) (𝐋𝐭 x t ht))
      {w : List (Fin (𝐔).letters)} (eΛ₀ : Expr (𝐔).signature hex.choose.u w)
      (eb₀ : Expr (𝐔).signature w hex.choose.v) (_he₀ : hex.choose.e = Expr.comp eΛ₀ eb₀) (Q : ℕ → Bool)
      (_hQ : ∀ i, Q i = plusColourCoordsOn X r (𝐭𝐃 x r tT) (i + hex.choose.o)),
      ∀ j < Expr.arity eΛ₀, ((c1EntryQsP X H).run (𝐈 x t ht)).getD j false = Q (j + 1) := by
  obtain ⟨tD, hΔ, -, hrd⟩ := plusRootRunOf_eq X H.concrete
    (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))))
    (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program
      (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod)
      (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI))
    (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h)) h tT
  rw [hrd]
  intro hex w eΛ₀ eb₀ he₀ Q hQ
  exact c1EntryQsP_hqs X H h tD hΔ ht hδ hex eΛ₀ eb₀ he₀ Q hQ


end SymPlGH.Paper.Section14Record
