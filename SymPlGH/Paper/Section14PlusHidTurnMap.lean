module

public import SymPlGH.Paper.Section14PlusHidRootAtom
public import SymPlGH.Paper.Section14PlusTextDiscBridge
public import SymPlGH.Paper.Section14PlusTableReadH

/-!
# The names at the turns of the disc of the root read off the expansion (Lemma 14.36, Lemma 14.55 (b))

The names of the runs at the turn coordinates of the closed text `D` of the disc of the root are read at the closed
text `T` of the expansion, through a bridge `B` from `T` to `D`: each queried coordinate `j` of `D` has a pair index
`τ j` of `T` (`2 m` for the turn index `m`, `2 j' + 1` for the variable `j'`, `plusPairIdx`), and on the support of
the table of `T` the name of `D` at `j` at the tuple `B.tuple z` is the name of `T` at `τ j` (`PlusTurnMap`).

* `plusPairName`: the name at a pair index of a closed text: the turn of the chains at an even index, the code of the
  variable at an odd one (the names of the pair keys, `hidR`);
* `hidR_plusHidM`: at the closed text of the expansion of a record, `hidR` at the names of the runs is `plusPairName`;
* `hidR_plusHidR_eq`: at an outcome, on `Inv`, the names from the search give `plusPairName` at every read index;
* `plusHidTauP`, `plusHidTauP_run`: the program of the names of the root at the pair index of a query;
* `plusHidTauP_eq`: **the program prints the names of the disc of the root at its queried coordinates**, on the support
  of the table of `T`, from `PlusTurnMap` and the read turn indices of its targets.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)

/-! ## The names at the pair indices of a closed text -/

section Generic

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

/-- **The name at a pair index of a closed text**: at the even index `2 m` the turn of the chains at the turn index `m`,
at the odd index `2 j + 1` the code of the variable `j`; the code of `1` beyond them. -/
def plusPairName (ws : WordProgram) {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
    {ps : List ℕ} (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) (z : plusTextTupleOf hE)
    (i : ℕ) : Fin (textLabelCount (plusTDatum X R ex)) :=
  if i % 2 = 0 then ((plusDiscTurns ws hE z)[i / 2]?).getD (textLabelCode (plusTDatum X R ex) 1)
  else (List.ofFn (plusCodes ws hE z)).getD (i / 2) (textLabelCode (plusTDatum X R ex) 1)

/-- **The pair index of a coordinate** of a closed text with the variables at the coordinates `ps` and the turn
coordinates `wc`: `2 j + 1` at the variable `j`, `2 m` at the turn index `m`. -/
def plusPairIdx (ps wc : List ℕ) (c : ℕ) : Option ℕ :=
  if c ∈ ps then some (2 * ps.idxOf c + 1) else if c ∈ wc then some (2 * wc.idxOf c) else none

theorem plusPairIdx_var {ps wc : List ℕ} {c : ℕ} (h : c ∈ ps) : plusPairIdx ps wc c = some (2 * ps.idxOf c + 1) := by
  simp [plusPairIdx, h]

theorem plusPairIdx_turn {ps wc : List ℕ} {c : ℕ} (h : c ∉ ps) (hw : c ∈ wc) :
    plusPairIdx ps wc c = some (2 * wc.idxOf c) := by
  simp [plusPairIdx, h, hw]

variable {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}
  {hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT)}
  {hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)}

/-- **The names of the disc at its queried coordinates are read off the expansion** along the pair indices `τ`: every
queried coordinate `j` (`Q j`) of `D` has a pair index of `T`, and on the support of the table of `T` the name of the
runs of `D` at `j` at the tuple `B.tuple z` is the name of `T` at that pair index. -/
structure PlusTurnMap (B : PlusTextBridge hT hD) (τ : ℕ → Option ℕ) (Q : ℕ → Prop) : Prop where
  total : ∀ j, Q j → (τ j).isSome
  name : ∀ z : plusTextTupleOf hT, plusLiftedTable wsT hT z ≠ 0 → ∀ j i, Q j → τ j = some i →
    plusTextHidOf wsD hD (B.tuple z) j = plusPairName wsT hT z i

end Generic

/-! ## At the closed text of the expansion of a record -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
/-- The slot width of the expansion. -/
local notation "𝐬𝐰" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The input of the program: an input, a query index and a tuple. -/
local notation "𝐉𝐁" => prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐬𝐰))

/-- **At the closed text of the expansion of a record, the extended names at the names of the runs are the names at
the pair indices.** -/
theorem hidR_plusHidM (r : Record) (t : PlusClosedText X Cp r) (z : PlusTextTuple X r t) (i : ℕ) :
    hidR X (plusHidM X) r t z i = plusPairName (runWs X Cp r) t.hE z i := by
  unfold hidR plusHidM plusRootAtom plusPairName
  rfl

variable (x₀ : 𝐒𝐥)

/-- **At an outcome, on `Inv`, the extended names from the search are the names at the pair indices**, at every odd
index and at every even index whose turn index is read. -/
theorem hidR_plusHidR_eq {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (words : List GroupWordNode) {z : PlusTextTuple X r t}
    (hz : plusInv (le_refl _) 𝐗 (runWs X Cp r) t.hE words z) {i : ℕ}
    (hok : i % 2 = 0 → PlusHidTurnOK X Cp r (i / 2)) :
    hidR X (plusHidR X x₀) r t z i = plusPairName (runWs X Cp r) t.hE z i := by
  rw [← hidR_plusHidM X r t z i]
  unfold hidR
  by_cases he : i % 2 = 0
  · simp only [he, ↓reduceIte]
    exact plusHidR_eq_of_outcome X S x₀ h t words hz (hok he)
  · simp only [he, ↓reduceIte]

variable (τP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB)

/-- **The program of the names of the root at the pair index of a query**: the program of the extended names from the
search (`plusHidRootP`) at the pair index printed by `τP` at the input and the index of the query. -/
def plusHidTauP : Program ((Input D × ℕ) × List (Fin 𝐬𝐰)) (Fin 𝐝) 𝐉𝐁 (finBitEncoding 𝐝) :=
  (plusHidRootP X S x₀).comp (((plusQxP X).fanout (τP.comp ((plusQxP X).fanout (plusQlP X)))).fanout (plusQzP X))

/-- **The program prints the extended names from the search at the pair index of the query**, on the domain of every
closed text of an outcome. -/
theorem plusHidTauP_run (words : List GroupWordNode) {x : Input D} {r : Record} {t : PlusClosedText X Cp r}
    (ho : plusFoldText X S x = some ⟨r, t⟩) {z : PlusTextTuple X r t}
    (hz : plusInv (le_refl _) 𝐗 (runWs X Cp r) t.hE words z) (j : ℕ) :
    (plusHidTauP X S x₀ τP).run ((x, j), List.ofFn z) = hidR X (plusHidR X x₀) r t z (τP.run (x, j)) := by
  unfold plusHidTauP
  simp only [plusQxP, plusQlP, plusQzP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  exact plusHidRootP_hhid X S x₀ words x r t ho z hz (τP.run (x, j))

/-- **The program prints the names of the disc of the root at its queried coordinates** (the fact `hhid` of the query
of the fold at the keys stated through the disc `D`; Lemma 14.36, Lemma 14.55 (b)): at a closed text `t` of an outcome
and a bridge `B` from `t` to a closed text of `D` whose names at the queried coordinates are read along the pair
indices `τ` (`PlusTurnMap`), when `τP` prints these pair indices and their even targets are read turn indices, on the
support of the table of `t`. -/
theorem plusHidTauP_eq (words : List GroupWordNode) {x : Input D} {r : Record} {t : PlusClosedText X Cp r}
    (ho : plusFoldText X S x = some ⟨r, t⟩) {wsD : WordProgram}
    {cD : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    {ED : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {psD : List ℕ}
    {hD : CExpr.expandVars 𝐗 wsD cD = some (⟨[], [], ED⟩, psD)} (B : PlusTextBridge t.hE hD)
    {τ : ℕ → Option ℕ} {Q : ℕ → Prop} (hTM : PlusTurnMap B τ Q)
    (hτ : ∀ j, Q j → ∀ i, τ j = some i → τP.run (x, j) = i)
    (hok : ∀ j, Q j → ∀ i, τ j = some i → i % 2 = 0 → PlusHidTurnOK X Cp r (i / 2))
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) 𝐗 (runWs X Cp r) t.hE words z)
    (hl : plusLiftedTable (runWs X Cp r) t.hE z ≠ 0) {j : ℕ} (hj : Q j) :
    (plusHidTauP X S x₀ τP).run ((x, j), List.ofFn z) = plusTextHidOf wsD hD (B.tuple z) j := by
  obtain ⟨root, hout⟩ := plusFoldText_outcome X S ho
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (hTM.total j hj)
  rw [plusHidTauP_run X S x₀ τP words ho hz j, hτ j hj i hi,
    hidR_plusHidR_eq X S x₀ hout t words hz (hok j hj i hi), hTM.name z hl j i hj hi]

end Route

end SymPlGH.Paper.Section14Record
