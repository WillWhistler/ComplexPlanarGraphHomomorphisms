module

public import SymPlGH.Paper.Section14PlusC1EntryTi
public import SymPlGH.Paper.Section14PlusC1LegExCLink

/-!
# The further names of the key of an entry of Rule 1 and the bounds of the data of its legs (proof of Lemma 14.36)

The name component of the key with names of an entry of Rule 1 lists, after the pair indices of its legs, the variables
of the expansion read at the variables of its local tensor (`c1EntJsP`, from the variable indices `entryVarIds` of the
entry) and the variables at the starts of its hidden turns. At the disc with seams of the root the variables of an entry
are at most the number of labels of the expansion of its local tensor (`c1EntVarCount_le_root`), and so are its turn
coordinates (`c1LocalTurns_length_le`). The pair indices of the legs are at most `Dn · N² + N²` (`c1LegTiP_length_le`),
at the bound `c1ArrDn` of the items and the width bound `c1SharedN` of the words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB TB)
open SymPlGH.Paper.MovingNames
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram mapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

/-- A list of distinct numbers below `n` has at most `n` entries. -/
theorem c1_nodup_length_le {l : List ℕ} {n : ℕ} (hnd : l.Nodup) (hlt : ∀ a ∈ l, a < n) : l.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hnd]
  calc l.toFinset.card ≤ (Finset.range n).card :=
        Finset.card_le_card fun a ha => Finset.mem_range.mpr (hlt a (List.mem_toFinset.mp ha))
    _ = n := Finset.card_range n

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
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐀" => Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))
local notation "𝐋" => plusRunList' X H.concrete (plusSeamCands X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐖" => runWs X Cp r
local notation "𝐟𝐥" => flatten 𝐂 r.program

/-! ## The numbers of the variables and of the turns of an entry -/

set_option maxHeartbeats 4000000 in
/-- **The variables of an entry of the disc with seams of the root are at most a bound of the numbers of labels of the
local tensors** of its entries of Rule 1. -/
theorem c1EntVarCount_le_root {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root) {B : ℕ}
    (hB : ∀ {t : ℕ} {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step},
      tD.Δ.family[t]? = some (Disc.local u (some l) b, p) →
      ∀ {a b' : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)}
        {el : Expr (plusRD X (routeTyping X) (concExtra X)).signature a b'} {qs : List ℕ},
        CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs) → Expr.arity el ≤ B) (p : List Step) :
    entryVarCount (entryVarCounts tD.Δ.family) p ≤ B := by
  obtain ⟨hv, _, hs⟩ := c1HidTurns_root_facts X H h tD hΔ
  by_cases hp : List.idxOf p ((entryVarCounts tD.Δ.family).map Prod.fst) < tD.Δ.family.length
  · set i := List.idxOf p ((entryVarCounts tD.Δ.family).map Prod.fst)
    obtain ⟨⟨d, p'⟩, hd⟩ : ∃ e, tD.Δ.family[i]? = some e := ⟨_, List.getElem?_eq_getElem hp⟩
    have hp' : p' = p := by
      have hl : i < ((entryVarCounts tD.Δ.family).map Prod.fst).length := by simpa [entryVarCounts] using hp
      have h1 : ((entryVarCounts tD.Δ.family).map Prod.fst)[i]? = some p' := by
        simp [entryVarCounts, hd]
      have h2 := List.getElem_idxOf hl
      rw [List.getElem?_eq_getElem hl] at h1
      exact (Option.some.inj h1).symm.trans h2
    subst hp'
    have hdm : (d, p') ∈ tD.Δ.family := List.mem_of_getElem? hd
    rw [(varPosition_disc 𝐂 r.program hv hs hdm).2]
    cases d with
    | «local» u lam b =>
      cases lam with
      | none => simp [siteVarWeight, discLocals]
      | some l =>
        obtain ⟨hl₁, hcnt⟩ := varPosition_local 𝐂 r.program hv hs hdm
        rw [← (varPosition_disc 𝐂 r.program hv hs hdm).2, hcnt]
        obtain ⟨a, b', el, qs, hl, -, -, -⟩ := c1LocalWindow_root X H h tD hΔ hdm
        have hspec := CExpr.expandVars_spec _ _ _ hl
        exact (le_of_eq (CExpr.length_varKinds _ _ _ hl)).trans
          ((c1_nodup_length_le (hspec.1.imp ne_of_lt) hspec.2).trans (hB hd hl))
    | wrap => simp [siteVarWeight, discLocals]
    | bend => simp [siteVarWeight, discLocals]
    | pairing => simp [siteVarWeight, discLocals]
    | bendFront => simp [siteVarWeight, discLocals]
  · unfold entryVarCount
    rw [List.getD_eq_default _ _ (by simpa [entryVarCounts] using hp)]
    exact Nat.zero_le _

/-- **The turn coordinates of a local tensor are at most its number of labels.** -/
theorem c1LocalTurns_length_le {r : Record} (l : Term Letter 𝐀)
    {a b' : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)}
    {el : Expr (plusRD X (routeTyping X) (concExtra X)).signature a b'} {qs : List ℕ}
    (hl : CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs)) :
    (wordCoords 𝐖 𝐗 (plusWp X (routeTyping X) (concExtra X) 𝐖) (𝐟𝐥 l)).length ≤ Expr.arity el :=
  c1_nodup_length_le
    (nodup_wordCoords 𝐗 𝐖 (turnCoords_lt (fun _ => rfl)) (fun g _ => turnCoords_nodup 𝐗 _ 𝐖 g) (𝐟𝐥 l) hl)
    (wordCoords_lt 𝐖 (turnCoords_lt (fun _ => rfl)) (𝐟𝐥 l) hl)

/-! ## The variables of the expansion read at the variables of an entry -/

variable (jsD : Program (Input D × List Step) (List ℕ) (prodBitEncoding (InputBits D) stepsBits)
    (listBitEncoding natBitEncoding))
  (kD : Program (Input D) (List CToken) (InputBits D) TB)

/-- The input and the position of an entry. -/
def c1EntXPosP : Program 𝐉 (Input D × List Step) 𝐈𝐁 (prodBitEncoding (InputBits D) stepsBits) :=
  (projectSecond _ (InputBits D)).fanout ((legFvRootPathP X).comp ((Program.identity 𝐈𝐁).fanout (constant 𝐈𝐁 NB 0)))

theorem c1EntXPosP_run (y : 𝐉) : (c1EntXPosP X).run y = (y.2, y.1.2.1.2.2.1) := by
  simp [c1EntXPosP, legFvRootPathP]

/-- **The variables of the expansion read at the variables of the local tensor of an entry**, as a program: at every
variable index of the entry (`jsD` at its position), the variable of the expansion with the same key. -/
def c1EntJsP : Program 𝐉 (List ℕ) 𝐈𝐁 (listBitEncoding NB) :=
  mapWithProgram (jsD.comp (c1EntXPosP X))
    ((optionGetD NB 0).comp ((plusHidKappaVP X H.concrete kD).comp
      (((projectSecond _ (InputBits D)).comp (projectSecond NB 𝐈𝐁)).fanout (projectFirst NB 𝐈𝐁))))

theorem c1EntJsP_run (y : 𝐉) :
    (c1EntJsP X H jsD kD).run y = (jsD.run (y.2, y.1.2.1.2.2.1)).map fun w =>
      ((plusHidKappaVP X H.concrete kD).run (y.2, w)).getD 0 := by
  simp only [c1EntJsP, mapWithProgram_run, Program.comp_run, c1EntXPosP_run, optionGetD_run, Program.fanout_run,
    projectFirst_run, projectSecond_run]

set_option maxHeartbeats 4000000 in
/-- **The variables of the expansion read at an entry of the list at the root with seams are at most the bound of the
numbers of labels of the local tensors.** -/
theorem c1EntJsP_length_le
    (hjs : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      ∀ p, jsD.run (x, p) = entryVarIds (entryVarCounts tD.Δ.family) p)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root) {B : ℕ}
    (hB : ∀ {t : ℕ} {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step},
      tD.Δ.family[t]? = some (Disc.local u (some l) b, p) →
      ∀ {a b' : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)}
        {el : Expr (plusRD X (routeTyping X) (concExtra X)).signature a b'} {qs : List ℕ},
        CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs) → Expr.arity el ≤ B)
    (k : ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) :
    ((c1EntJsP X H jsD kD).run (k, x)).length ≤ B := by
  rw [c1EntJsP_run, List.length_map, hjs x r root h tD hΔ, entryVarIds, List.length_range']
  exact c1EntVarCount_le_root X H h tD hΔ hB _

/-! ## The bound of the pair indices of the legs -/

variable (legPosP : Program (Input D × ℕ) (List ℕ) (prodBitEncoding (InputBits D) NB) (listBitEncoding NB))
  (lamC : Program (Input D × ℕ) (CExpr (plusRD X (routeTyping X) (concExtra X)).signature)
    (prodBitEncoding (InputBits D) NB) compressBits)
  (csP : Program (Input D) (List (List Step × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding stepsBits NB)))
  (posP : Program (Input D × ℕ) (List Step) (prodBitEncoding (InputBits D) NB) stepsBits)
  (fP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB)

/-- **The bound of the number of the legs of the entries of Rule 1**: `c1ArrDn · N² + N²` at `N = c1SharedN`. -/
def c1LegDk : ℕ := c1ArrDn X * (c1SharedN X * c1SharedN X) + c1SharedN X * c1SharedN X

set_option maxHeartbeats 4000000 in
/-- **The pair indices of the legs of an entry of the list at the root with seams are at most `c1LegDk`.** -/
theorem c1LegTiP_length_le
    (hlp : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋 x).length), ∀ (p : Word) (lam : Option (Term Letter 𝐀)) (b : Body Letter 𝐀),
        ((𝐋 x)[t]'ht).1 = .local p lam b →
        legPosP.run (x, t) = c1LegPosE (arrBodyItems 𝐂 r.program (plusX X (routeTyping X) (concExtra X)).letterOf b) [[]])
    (rotT : Record → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : Record → ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) (hS : PlusRootStarts X H.concrete)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {tT : PlusClosedText X Cp r} (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
    {t : ℕ} (ht : t < (𝐋 x).length) {pt : Word} {lam : Option (Term Letter 𝐀)} {b : Body Letter 𝐀}
    (hδ : ((𝐋 x)[t]'ht).1 = .local pt lam b) :
    (c1LegPosE (arrBodyItems 𝐂 r.program (plusX X (routeTyping X) (concExtra X)).letterOf b) [[]]).length ≤ c1LegDk X ∧
    ((c1LegTiP X H legPosP lamC csP posP kD fP).run
      ((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x)).length ≤ c1LegDk X := by
  have hbnd := c1ArrCanon_bnd X H (N := c1SharedN X) (Dn := c1ArrDn X) (le_max_left _ _) le_rfl x r root h t ht pt lam b hδ
  have hk := c1LegPosE_length_canon_bnd _ _ hbnd
  refine ⟨hk, ?_⟩
  rw [c1LegTiP_run X H legPosP lamC csP posP kD fP hlp rotT rotD s₁ hS h hT ht hδ, List.length_map]
  exact hk

end SymPlGH.Paper.Section14Record
