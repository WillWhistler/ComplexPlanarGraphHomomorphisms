module

public import SymPlGH.Paper.Section14PlusPresData

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB TB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

attribute [local irreducible] routeKeyData c1TiP

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks

/-- The inputs of the programs of an entry. -/
local notation "𝐉" => (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D
/-- The encoding of the inputs of the programs of an entry. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)

variable (legPosP : Program (Input D × ℕ) (List ℕ) (prodBitEncoding (InputBits D) NB) (listBitEncoding NB))
  (lamC : Program (Input D × ℕ) (CExpr (plusRD X (routeTyping X) (concExtra X)).signature)
    (prodBitEncoding (InputBits D) NB) compressBits)
  (csP : Program (Input D) (List (List Step × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding stepsBits NB)))
  (posP : Program (Input D × ℕ) (List Step) (prodBitEncoding (InputBits D) NB) stepsBits)
  (kD : Program (Input D) (List CToken) (InputBits D) TB)
  (fP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB)
  (jsD : Program (Input D × List Step) (List ℕ) (prodBitEncoding (InputBits D) stepsBits)
    (listBitEncoding natBitEncoding))

/-- The key program of the entries of Rule 1. -/
local notation "𝐊𝐅" => c1KeyFinP' X H legPosP lamC csP posP kD fP jsD (c1CapLegP₀ X H) (c1HidQ1P X H)

/-- The data of the root. -/
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

/-- The entry at `t`. -/
local notation "𝐋𝐭" x:max t:max ht:max => (plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht
/-- The closed text of the data of the root. -/
local notation "𝐭𝐃" x:max r:max tT:max => (rd x r tT).tD
/-- The keys of the expansion of a record. -/
local notation "𝐤𝐓" r:max => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r
/-- The keys of the disc of the root with seams. -/
local notation "𝐤𝐃" r:max root:max => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root

/-- The entry at `t` with its index and the input: the input of the programs of the entry. -/
local notation "𝐲" x:max t:max ht:max => (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x) : 𝐉)
/-- The entries of the hidden turns and of the legs printed at the entry. -/
local notation "𝐐" x:max t:max ht:max => (c1KeyQ1P' X H legPosP (c1CapLegP₀ X H) (c1HidQ1P X H)).run (𝐲 x t ht)
/-- The pair indices printed at the entry. -/
local notation "𝐓𝐈" x:max t:max ht:max => (c1LegTiP X H legPosP lamC csP posP kD fP).run (𝐲 x t ht)
/-- The variables of `T` at the variables of the local tensor of the entry. -/
local notation "𝐉𝐒" x:max r:max root:max tT:max p:max =>
  (entryVarIds (entryVarCounts (plusRunDisc' X H.concrete (plusSeamCands X) x).family) p).map
    (c1VarIdxT (𝐤𝐓 r) (𝐤𝐃 r root) (PlusClosedText.ps tT).length)
/-- The place of the first code at a start in the name component of a key. -/
local notation "𝐏𝟏" ti:max js:max => (List.length (List.filter (fun i => i % 2 == 0) ti)) +
  (List.length (List.filter (fun i => i % 2 == 1) ti)) + List.length js

open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run lengthProgram lengthProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP_run)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐀" => Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
local notation "𝐪𝐏" => c1KeyQ1P' X H legPosP (c1CapLegP₀ X H) (c1HidQ1P X H)
local notation "𝐭𝐏" => c1LegTiP X H legPosP lamC csP posP kD fP
local notation "𝐣𝐏" => c1EntJsTP X H jsD kD
local notation "𝐥𝐏" => lamC.comp (c1XtP X H)
local notation "𝐰𝐏" => (legFvRootLensP X H).comp (projectSecond (prodBitEncoding NB (prodBitEncoding (discEntryBits (plusDataAt X (routeTyping X) (concExtra X))) (finTypeBits 𝐎))) (InputBits D))

variable (r₁ r₂ r' Kp M : ℕ) [NeZero r'] (s₀ : (𝐓𝐃).sorts) (s₁ : Fin 𝐝)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000


/-- At a local tensor of the closed disc of the root, the entry program prints the prescription
for the codes and names read from the key in `plusC1_hprog_final`. -/
theorem c1PresEntryP_run
    (hlp : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length), ∀ (p : Word)
        (lam : Option (Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))))
        (b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))),
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht).1 = .local p lam b →
        legPosP.run (x, t) = c1LegPosE (arrBodyItems (concreteCat X) r.program
          (plusX X (routeTyping X) (concExtra X)).letterOf b) [[]])
    (hlam : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      ∀ {t : ℕ} {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step},
        tD.Δ.family[t]? = some (Disc.local u (some l) b, p) → lamC.run (x,t) = flatten 𝐂 r.program l)
    (hjs : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      ∀ p, jsD.run (x, p) = entryVarIds (entryVarCounts tD.Δ.family) p)
    (hD : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      kD.run x = (𝐤𝐃 r root).map keyTok)
    (hMB : c1LegDk X + (c1ArB X H + (c1ArB X H + c1LegDk X)) ≤ M)
    (hKB : (c1ArB X H + c1LegDk X) * (2 * (discSlotsL (Sl := 𝐒𝐥)).length) ≤ Kp)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p : Word} {l : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hδ : (𝐋𝐭 x t ht).1 = .local p (some l) b)
    (tT : PlusClosedText X Cp r) (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
    (hex : ∃ d : PlusDiscAtDataOn X r (𝐭𝐃 x r tT), d.Valid (plusHidOn X r (𝐭𝐃 x r tT)) (𝐋𝐭 x t ht))
    {w : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)}
    (eΛ₀ : Expr (plusRD X (routeTyping X) (concExtra X)).signature hex.choose.u w)
    (eb₀ : Expr (plusRD X (routeTyping X) (concExtra X)).signature w hex.choose.v)
    (he₀ : hex.choose.e = Expr.comp eΛ₀ eb₀) :
    ∀ (l' : Fin r') (k : ℕ), k < Expr.arity eΛ₀ →
      (c1PresEntryP X H legPosP lamC csP posP kD fP jsD r₁ r₂ r' Kp M s₀).run (k, ((l' : ℕ), 𝐲 x t ht)) =
        c1PresOf (𝐭𝐃 x r tT).E (𝐭𝐃 x r tT).ps
          (c1CodeF X r₁ r₂ (𝐊𝐅.run (𝐲 x t ht)).2.length (𝐓𝐈 x t ht).length
            (entryVarIds (entryVarCounts (plusRunDisc' X H.concrete (plusSeamCands X) x).family) (𝐋𝐭 x t ht).2.1))
          (c1NameF X r₁ r₂ (c1Q1Atoms X (𝐐 x t ht)).length (𝐊𝐅.run (𝐲 x t ht)).2.length
            (𝐏𝟏 (𝐓𝐈 x t ht) (𝐉𝐒 x r root tT (𝐋𝐭 x t ht).2.1)) ((c1HidLJP X H).run (𝐲 x t ht))
            (((c1HidQ1P X H).run (𝐲 x t ht)).map fun e => c1StartSort X tT s₀ e.2) s₀ hex.choose.o)
          l' (k + 1 + hex.choose.o) := by
  obtain ⟨tD, hroot, -, hrd⟩ := plusRootRunOf_eq X H.concrete
    (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))))
    (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X)
      (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod))
      seamCtrA seamCtrI))
    (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h)) h tT
  have hdΔ : plusRunDisc' X H.concrete (plusSeamCands X) x = tD.Δ :=
    Option.some.inj ((plusRunDisc'_at_run X H h).symm.trans hroot)
  have ho : hex.choose.o = offAt tD.E (𝐋𝐭 x t ht).2.1 := by
    rw [c1DiscData_o X (plusHidOn X) hex, hrd]
    rfl
  obtain ⟨w₁, eΛ, eb, pΛ, pb, hexp, -, he⟩ := plusKeyC1_split X (plusHidOn X) hex hδ
  have hcomp : Expr.comp eΛ₀ eb₀ = Expr.comp eΛ eb := he₀.symm.trans he
  obtain ⟨rfl, h₁, -⟩ := Expr.comp.inj hcomp
  obtain rfl := eq_of_heq h₁
  have hft := c1TixP_run X H h tD hroot ht
  rw [hδ] at hft
  have hfam := List.mem_of_getElem? hft
  have hl : (𝐥𝐏).run (𝐲 x t ht) = flatten 𝐂 r.program l := by
    simp only [Program.comp_run, c1XtP, Program.fanout_run, projectSecond_run]
    exact hlam x r root h tD hroot hft
  have hw : (𝐰𝐏).run (𝐲 x t ht) = wordLens (𝐂.plusProgram r.program) := by
    obtain ⟨_, -, -, hw⟩ := legFvRootData_spec X H h tD hroot
    simpa only [Program.comp_run, projectSecond_run] using hw
  obtain ⟨-, hMl⟩ := c1KeyFin_key X H legPosP lamC csP posP kD fP jsD (c1CapLegP₀ X H)
    (c1HidQ1P X H) s₁ hlp hjs hD (Classical.choose_spec (c1LocalArity_bnd X H))
    (c1HidQ1P_length X H) hMB h tT hT ht hδ
  obtain ⟨hq1, -, hKl⟩ := c1KeyFin_q1 X H legPosP lamC csP posP kD fP jsD (c1CapLegP₀ X H)
    s₁ hlp hjs hKB h tT hT ht hδ
  have hjsl : (𝐣𝐏.run (𝐲 x t ht)).length =
      (entryVarIds (entryVarCounts tD.Δ.family) (𝐋𝐭 x t ht).2.1).length := by
    rw [c1EntJsTP_length, hjs x r root h tD hroot]
    rfl
  have hjsv : (𝐣𝐏.run (𝐲 x t ht)).length = pΛ.length := by
    obtain ⟨hv, _, hs⟩ := c1HidTurns_root_facts X H h tD hroot
    rw [hjsl, entryVarIds, List.length_range', (varPosition_local 𝐂 r.program hv hs hfam).2]
    exact CExpr.length_varKinds _ _ _ hexp
  have hhid : ((c1HidLJP X H).run (𝐲 x t ht)).length ≤ (𝐐 x t ht).length := by
    obtain ⟨hQ1,hHL⟩ := c1HidQ1P_run X H h tD hroot ht hδ
    rw [hq1, List.length_append, hQ1, hHL, c1Q1L, c1HidL, List.length_map, List.length_map]
    exact Nat.le_add_right _ _
  obtain ⟨hN, hsize⟩ := c1PresEntryP_bounds X H legPosP lamC csP posP kD fP jsD (𝐲 x t ht)
  have hmlt : (c1NNP 𝐪𝐏 𝐭𝐏 𝐣𝐏).run (𝐲 x t ht) < Kp + M + 1 := by
    rw [hN]
    exact Nat.lt_succ_of_le (hMl.trans (Nat.le_add_left _ _))
  have hA : (c1NAP X 𝐪𝐏).run (𝐲 x t ht) < Kp + M + 1 := by
    rw [c1NAP_run]
    exact Nat.lt_succ_of_le (hKl.trans (Nat.le_add_right _ _))
  have hv : ∀ j < pΛ.length, (lengthProgram 𝐭𝐏).run (𝐲 x t ht) + j < Kp + M + 1 := by
    intro j hj
    rw [lengthProgram_run]
    rw [hsize, hjsv] at hmlt
    exact Nat.lt_of_le_of_lt ((Nat.add_le_add_left hj.le _).trans (Nat.le_add_right _ _)) hmlt
  have hh : ∀ j < ((c1HidLJP X H).run (𝐲 x t ht)).length,
      (c1P1P 𝐭𝐏 𝐣𝐏).run (𝐲 x t ht) + j < Kp + M + 1 := by
    intro j hj
    rw [c1P1P_run, c1P0P_run, c1_filter_even_odd_length]
    rw [hsize] at hmlt
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (hj.le.trans hhid) _) hmlt
  have hpres := c1PresLP_hpres_root X H (𝐥𝐏) (𝐰𝐏) (c1HidLJP X H) (c1HidStartSortsP X H s₀)
    (c1NAP X 𝐪𝐏) (c1NNP 𝐪𝐏 𝐭𝐏 𝐣𝐏) (lengthProgram 𝐭𝐏) (c1P1P 𝐭𝐏 𝐣𝐏)
    h tD hroot hfam hexp r₁ r₂ r' (Kp + M + 1) (NeZero.pos r') (Nat.succ_pos _) s₀
    (𝐲 x t ht) hl hw hA hmlt hv hh
  rw [c1NAP_run, hN, lengthProgram_run, c1P1P_run, c1P0P_run, hjsl,
    c1HidStartSortsP_run X H s₀ _ h tT] at hpres
  intro l' k hk
  rw [ho, hdΔ, List.length_map, hrd]
  exact hpres l' k hk


end SymPlGH.Paper.Section14Record
