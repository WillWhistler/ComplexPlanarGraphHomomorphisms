module

public import SymPlGH.Paper.Section14RecordPlusValueLaws
public import SymPlGH.Paper.Section14RecordPlusDatumCatalogue
public import SymPlGH.Paper.Section14RecordKitShapes
public import SymPlGH.Paper.Section14RecordDetachedReversed
public import SymPlGH.Paper.Section14RecordKitKeys
public import SymPlGH.Even.Direct.White.WhitePetalFuseFactors
public import SymPlGH.Paper.Section14RecordPlusDatumTransport
public import SymPlGH.Paper.Section14RecordPlusTransFold
public import SymPlGH.Paper.Section14RecordKitDetachedReadsKit

/-!
# The kit of the values of the record at the matrix of the datum

The record of Lemma 14.23 reads its nodes through a kit of values (`RecordKit`). At the matrix of the datum
(`recordKit`) its wire types are those of `routeBlocks`, and its values are read off the local tensors of the expansion
(`plusCatalogue`) on the strings of letters of the table that the wire types spell:

* a fixed tensor is the coupon of the catalogue that names it (`recordAlphabet`);
* the map `β` of a string `W` past a wire `w`, from `W w` to `N W`, and its inverse from `w W` to `W N` (`N` the
  wire of the transported current, `transWire`), for a wire spelled as one undualled current is the transport of the
  table at the spelled string, and its inverse the transport at the dual between the cup and the pairing; for a bank
  wire type (spelled as the dual of its current) the inverse is the transport of the current of the bank wire type
  `N` carried back across the dual of the spelled string, its current legs bent (`ReplayTable.FoldedExtraction.tauG`), from `w W`
  to `W N` (`recordTransport`);
* the map `φ_ψ` of a detached tree is the one of Lemma 14.22 seen from the face (`detachedMapR`),
  and the base vector of a bank wire
  type is the vacuum of its bank (`KitBanks.vac`);
* the fixed scalars are the constants `c_N` of (B2) at `vacScalar`, the scalars `d^{-1/2}` of the maps `φ_ψ` at
  `dispScalar`, the scalars of the entrance and the products of two scales of transports (`recordConst`).

`recordKit_laws` proves the laws of the kit at the expansion (`KitAtLaws`) from the facts of the catalogue on its
letters (`CatalogueDims`) and the reading of the maps `φ_ψ` as the expansion (`DetachedReads`).

Section 14.10 ('The expansion of the closed diagram') and the proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Cert (dimsOf)
open scoped BigOperators Classical

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The data of the expansion at the kit. -/
local notation "𝒫" => plusDataKit X (routeBlocks X) (routeBanks X)

/-- The catalogue of the expansion at the kit. -/
local notation "𝒞" => plusCatalogue X (routeBlocks X) (routeBanks X)

/-- The expansion of indices of strings of wire types. -/
local notation "eI" => expandI (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl

/-- **The fixed tensors of the kit**: on strings of wire types, the coupon of the catalogue that names the label at the
spelled strings, at the expanded indices; zero where the catalogue has none. -/
def recordAlphabet : Alphabet ℂ where
  dim := wholeDim (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl
  coupon t U W o i :=
    match (𝒞).fixed t U W with
    | some k => (couponVal k ((𝒞).flatW U) ((𝒞).flatW W)).f (eI W o) (eI U i)
    | none => 0

/-- The current of a wire type spelled as one undualled current. -/
abbrev transCurrent (w : ℕ) : ℕ := kitWireCurrent X (routeBlocks X) w

/-- **The wire of the transported current**: the bank wire type whose current is the current of `w` transported by the
spelled string `Y`, in the orientation that spells the current undualled; `w` itself if there is none. -/
def transWire (Y : Word) (w : ℕ) : Letter :=
  if h : ∃ b ∈ (routeBanks X).banks false ++ (routeBanks X).banks true, (routeExtraction X).vacLetter
      ((routeBanks X).vacOf b) = trW (routeTr (routeKeyData X (routeTyping X))) Y (transCurrent X w) then
    (h.choose, true)
  else (w, true)

/-- The source of the map `β` of `W` past the wire `w` (`inv = false`: `W w`) and of its inverse (`inv = true`:
`w W`), the wire in the orientation that spells its current undualled. -/
def transSrc (W : Word) (w : ℕ) (inv : Bool) : Word := if inv then [(w, false)] ++ W else W ++ [(w, false)]

/-- The target of the map `β` (`N W`) and of its inverse (`W N`), `N` the wire of the transported current. -/
def transTgt (W : Word) (w : ℕ) (inv : Bool) : Word :=
  if inv then W ++ [transWire X (WordNode.dualWord ((𝒞).flatW W)) w] else [transWire X ((𝒞).flatW W) w] ++ W

/-- The transport of the table that the map `β` of `W` past the wire `w` reads (`transV`), and its inverse
(`transInvV`), at the spelled string. -/
def transportVal (W : Word) (w : ℕ) (inv : Bool) : NVal :=
  if inv then (𝒞).transInvV (routeTable X (routeTyping X)).alphabet.dim ((𝒞).flatW W) (transCurrent X w)
  else (𝒞).transV ((𝒞).flatW W) (transCurrent X w)

/-- The map `β` of a string past a wire spelled as one undualled current: the transport of the table, at the expanded
indices. -/
def transportOf (W : Word) (w : ℕ) (inv : Bool) : NVal :=
  ⟨transSrc W w inv, transTgt X W w inv, fun o i =>
    (transportVal X W w inv).f (eI (transTgt X W w inv) o) (eI (transSrc W w inv) i)⟩

/-- The bank wire types of both sides. -/
abbrev bankWires : List ℕ := (routeBanks X).banks false ++ (routeBanks X).banks true

/-- The vacuum of the current of the bank wire type `w` carried back across the dual of the spelled string of `W`. -/
def rotTargetVac (W : Word) (w : ℕ) : ℕ :=
  (routeExtraction X).vacuumOf ((routeExtraction X).transported (WordNode.dualWord (expandW (routeBlocks X).wl W))
    ((routeExtraction X).vacLetter ((routeBanks X).vacOf w)))

/-- The bank wire type of the vacuum `rotTargetVac`, on the side of `w`. -/
def rotTarget (W : Word) (w : ℕ) : ℕ := bankBlock (sideOf (w / 4)) (rotTargetVac X W w)

/-- **The inverse map `β` of a string past a bank wire type**, from `w W` to `W N`: the transport of the current of
`N` across the spelled string, its current legs bent (`ReplayTable.FoldedExtraction.tauG`), at the expanded indices. -/
def bentTransport (W : Word) (w : ℕ) : NVal :=
  ⟨[(w, false)] ++ W, W ++ [(rotTarget X W w, false)], fun o i =>
    (routeLetters X).K.complexEmbedding ((routeExtraction X).tauG (expandW (routeBlocks X).wl W)
      (some (rotTargetVac X W w))
      (expandI (routeLetters X).dim (routeBlocks X).wl (W ++ [(rotTarget X W w, false)]) o)
      (expandI (routeLetters X).dim (routeBlocks X).wl ([(w, false)] ++ W) i))⟩

/-- **The map `β` of a string past a wire and its inverse**: at a bank wire type the inverse is the bent transport
(`bentTransport`) and the map `β` is zero (no rule reads it), at every other wire both are the transports of the
table (`transportOf`). -/
def recordTransport (W : Word) (w : ℕ) (inv : Bool) : NVal :=
  if w ∈ bankWires X then
    (if inv then bentTransport X W w else ⟨transSrc W w false, [], fun _ _ => 0⟩)
  else transportOf X W w inv

/-- **The scalars of the entrance** (Lemma 14.21), at the index `j`: at `0` the inverse of the constant `e` of the box
of an edge, at `i + 1` the scalar of the `i`-th key of the fixed list of keys (`keyScalar`); `1` beyond the list. -/
def entranceConst (r j : ℕ) : ℂ :=
  if j = 0 then (D.presentation.field.complexEmbedding (routeEnt X).econst)⁻¹
  else match (vertexKeys (framedFieldsOf D) r (routeEnt X).N)[j - 1]? with
    | some k => keyScalar X r k
    | none => 1

/-- **The scales of the transports** of the table, listed: the finitely many values of `transportScaleOf`. -/
def transportScales : List (routeLetters X).K.K :=
  ((routeLetters X).transportScaleOf_finite).toFinset.toList

theorem mem_transportScales (W : Word) (M : ℕ) :
    ((routeLetters X).transportScaleOf W M : (routeLetters X).K.K) ∈ transportScales X := by
  simp only [transportScales, Finset.mem_toList, Set.Finite.mem_toFinset]
  exact ⟨(W, M), rfl⟩

theorem transportScales_ne {z : (routeLetters X).K.K} (hz : z ∈ transportScales X) : z ≠ 0 := by
  simp only [transportScales, Finset.mem_toList, Set.Finite.mem_toFinset] at hz
  obtain ⟨p, rfl⟩ := hz
  exact Units.ne_zero _

/-- The scales of the transports with `1` (the scale of an absent side and of the empty string). -/
def rotScales : List (routeLetters X).K.K := 1 :: transportScales X

/-- The pairs of scales of `rotScales`. -/
def rotPairs : List ((routeLetters X).K.K × (routeLetters X).K.K) :=
  (rotScales X).flatMap fun a => (rotScales X).map fun b => (a, b)

theorem rotScales_ne {z : (routeLetters X).K.K} (hz : z ∈ rotScales X) : z ≠ 0 := by
  rcases List.mem_cons.1 hz with rfl | h
  · exact one_ne_zero
  · exact transportScales_ne X h

theorem mem_rotPairs {a b : (routeLetters X).K.K} (ha : a ∈ rotScales X) (hb : b ∈ rotScales X) :
    (a, b) ∈ rotPairs X :=
  List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩

theorem rotPairs_ne {p : (routeLetters X).K.K × (routeLetters X).K.K} (hp : p ∈ rotPairs X) :
    p.1 * p.2 ≠ 0 := by
  obtain ⟨a, ha, hp'⟩ := List.mem_flatMap.1 hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp'
  exact mul_ne_zero (rotScales_ne X ha) (rotScales_ne X hb)

/-- **The scales of the gather maps**: the scales of the normalizations of every quadruple of optional vacua of the
right, left, right and left banks. -/
def gatherScales : List (routeLetters X).K.K :=
  (gatherOptVacua X true).flatMap fun oR₁ => (gatherOptVacua X false).flatMap fun oL₁ =>
    (gatherOptVacua X true).flatMap fun oR₂ => (gatherOptVacua X false).map fun oL₂ =>
      (routeExtraction X).vnormScale ((routeExtraction X).fuseAddrsOf [] (routeExtraction X).vacLetters [] [])
        (gatherWords X) [(oR₁, true), (oL₁, false), (oR₂, true), (oL₂, false)]

theorem gatherScales_ne {z : (routeLetters X).K.K} (hz : z ∈ gatherScales X) : z ≠ 0 := by
  simp only [gatherScales, List.mem_flatMap, List.mem_map] at hz
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hz
  exact (routeExtraction X).vnormScale_ne_zero _

theorem mem_gatherScales {oR₁ oL₁ oR₂ oL₂ : Option ℕ} (h₁ : oR₁ ∈ gatherOptVacua X true)
    (h₂ : oL₁ ∈ gatherOptVacua X false) (h₃ : oR₂ ∈ gatherOptVacua X true) (h₄ : oL₂ ∈ gatherOptVacua X false) :
    (routeExtraction X).vnormScale ((routeExtraction X).fuseAddrsOf [] (routeExtraction X).vacLetters [] [])
      (gatherWords X) [(oR₁, true), (oL₁, false), (oR₂, true), (oL₂, false)] ∈ gatherScales X := by
  simp only [gatherScales, List.mem_flatMap, List.mem_map]
  exact ⟨oR₁, h₁, oL₁, h₂, oR₂, h₃, oL₂, h₄, rfl⟩

/-- **The fixed scalars of the kit**: at `4 b` the constant `c_N` of (B2) of the vacuum of the bank wire type `b`, at
`4 w + 1` the scalar `d^{-1/2}` of the map `φ_ψ` on the displacement wire `w` (Lemma 14.22), the scale of the candidate
of the island of its vacuum, at `4 j + 2` the scalar `j` of the entrance (`entranceConst`), at `4 (2 k) + 3` the
product of the `k`-th pair of scales of transports (`rotPairs`), the number of colours just after them (`qIdx`), and at
`4 (2 k + 1) + 3` the inverse of the `k`-th scale of the gather maps (`gatherScales`); `1` at the indices of no such
scalar. -/
def recordConst (r c : ℕ) : ℂ :=
  if c % 4 = 0 then
    (if c / 4 ∈ (routeBanks X).banks false ++ (routeBanks X).banks true then
      (routeLetters X).K.complexEmbedding ((routeExtraction X).vacScale ((routeBanks X).vacOf (c / 4))) else 1)
  else if c % 4 = 1 then (routeLetters X).K.complexEmbedding
    ((routeIslands X (sideOf (c / 4 / 4))).candidateScale (c / 4 / 4 / 2))
  else if c % 4 = 2 then entranceConst X r (c / 4)
  else if c / 4 % 2 = 0 then
    (match (rotPairs X)[c / 4 / 2]? with
      | some p => (routeLetters X).K.complexEmbedding (p.1 * p.2)
      | none => if c / 4 / 2 = (rotPairs X).length then (q : ℂ) else 1)
  else match (gatherScales X)[c / 4 / 2]? with
    | some z => ((routeLetters X).K.complexEmbedding z)⁻¹
    | none => 1

/-- **The kit of the values of the record at the matrix of the datum.** -/
def recordKit (r : ℕ) : RecordKit where
  A := recordAlphabet X
  const := recordConst X r
  transport := recordTransport X
  detached := detachedMapR X
  arity := 6
  base b := ⟨[], [(b, false)], fun o i => if i = [] then (routeBanks X).vac (b, false) (o.headD 0) else 0⟩
  wire b := (b, false)
  bank := (routeBanks X).bank
  gen := genMap (routeBlocks X)

/-- The fixed tensors of the kit stand at most at six letters: the boxes of the entrance stand at two (`w_f`, `ed`)
or three (`split_j`) wire types, the base vectors at one and the maps `R`, `R*` at three. -/
theorem recordKit_arity (r : ℕ) : 6 ≤ (recordKit X r).arity := le_rfl

variable (r : ℕ)

theorem recordKit_dim : (recordKit X r).A.dim = (kit (routeBlocks X)).dim := by
  funext c
  show (dimsOf (routeTable X (routeTyping X)).alphabet.dim ((routeBlocks X).wl c)).prod =
    (dimsOf (routeLetters X).dim ((routeBlocks X).wl c)).prod
  unfold dimsOf
  congr 1
  exact List.map_congr_left fun x hx => (routeTable X (routeTyping X)).dim_old ((routeBlocks X).old c x hx)

theorem recordConst_vac (b : ℕ) (hb : b ∈ (routeBanks X).banks false ++ (routeBanks X).banks true) :
    (recordKit X r).const (vacScalar b) =
      (routeLetters X).K.complexEmbedding ((routeExtraction X).vacScale ((routeBanks X).vacOf b)) := by
  unfold vacScalar
  have h₁ : 4 * b % 4 = 0 := by omega
  have h₂ : 4 * b / 4 = b := by omega
  simp only [recordKit, recordConst, h₁, h₂, ↓reduceIte, hb]

theorem recordConst_disp (w : ℕ) :
    (recordKit X r).const (dispScalar w) = (routeLetters X).K.complexEmbedding
      ((routeIslands X (sideOf (w / 4))).candidateScale (w / 4 / 2)) := by
  unfold dispScalar
  have h₁ : (4 * w + 1) % 4 = 1 := by omega
  have h₂ : (4 * w + 1) / 4 = w := by omega
  simp only [recordKit, recordConst, h₁, h₂, ↓reduceIte, one_ne_zero]
  rw [h₂]

theorem recordConst_edge (r : ℕ) :
    (recordKit X r).const edgeScalar = (D.presentation.field.complexEmbedding (routeEnt X).econst)⁻¹ := by
  simp [recordKit, recordConst, edgeScalar, entranceConst]

theorem recordConst_key (r i : ℕ) {k : Bool × List ℕ × ℕ}
    (hk : (vertexKeys (framedFieldsOf D) r (routeEnt X).N)[i]? = some k) :
    (recordKit X r).const (keyScalarIdx i) = keyScalar X r k := by
  have h₁ : keyScalarIdx i % 4 = 2 := by unfold keyScalarIdx; omega
  have h₂ : keyScalarIdx i / 4 = i + 1 := by unfold keyScalarIdx; omega
  simp only [recordKit, recordConst, h₁, h₂, entranceConst, Nat.add_sub_cancel, hk, ↓reduceIte,
    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.add_eq_zero, one_ne_zero, and_false]

/-- The index of the product of two scales of transports among the fixed scalars. -/
def rotPairIdx (a b : (routeLetters X).K.K) : ℕ := 4 * (2 * (rotPairs X).idxOf (a, b)) + 3

/-- The index of the inverse of a scale of a gather map among the fixed scalars. -/
def gatherIdx (z : (routeLetters X).K.K) : ℕ := 4 * (2 * (gatherScales X).idxOf z + 1) + 3

/-- **The product of two scales of transports is a fixed scalar of the kit.** -/
theorem recordConst_rotPair {a b : (routeLetters X).K.K} (ha : a ∈ rotScales X) (hb : b ∈ rotScales X) :
    (recordKit X r).const (rotPairIdx X a b) = (routeLetters X).K.complexEmbedding (a * b) := by
  have hm := mem_rotPairs X ha hb
  have hi := List.idxOf_lt_length_of_mem hm
  have h₁ : rotPairIdx X a b % 4 = 3 := by unfold rotPairIdx; omega
  have h₂ : rotPairIdx X a b / 4 / 2 = (rotPairs X).idxOf (a, b) := by unfold rotPairIdx; omega
  have h₃ : rotPairIdx X a b / 4 % 2 = 0 := by unfold rotPairIdx; omega
  simp only [recordKit, recordConst, h₁, h₂, h₃, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
    List.getElem?_eq_getElem hi, List.getElem_idxOf hi]
  simp

/-- The index of the number of colours among the fixed scalars. -/
def qIdx : ℕ := 4 * (2 * (rotPairs X).length) + 3

/-- **The number of colours is a fixed scalar of the kit.** -/
theorem recordConst_q : (recordKit X r).const (qIdx X) = (q : ℂ) := by
  have h₁ : qIdx X % 4 = 3 := by unfold qIdx; omega
  have h₂ : qIdx X / 4 / 2 = (rotPairs X).length := by unfold qIdx; omega
  have h₃ : qIdx X / 4 % 2 = 0 := by unfold qIdx; omega
  simp only [recordKit, recordConst, h₁, h₂, h₃, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
    List.getElem?_eq_none (le_refl _)]
  simp

/-- **The inverse of the scale of a gather map is a fixed scalar of the kit.** -/
theorem recordConst_gather {z : (routeLetters X).K.K} (hz : z ∈ gatherScales X) :
    (recordKit X r).const (gatherIdx X z) = ((routeLetters X).K.complexEmbedding z)⁻¹ := by
  have hi := List.idxOf_lt_length_of_mem hz
  have h₁ : gatherIdx X z % 4 = 3 := by unfold gatherIdx; omega
  have h₂ : gatherIdx X z / 4 / 2 = (gatherScales X).idxOf z := by unfold gatherIdx; omega
  have h₃ : gatherIdx X z / 4 % 2 = 1 := by unfold gatherIdx; omega
  simp only [recordKit, recordConst, h₁, h₂, h₃, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
    List.getElem?_eq_getElem hi, List.getElem_idxOf hi, one_ne_zero]
  simp

/-! ## The laws -/

/-- **The facts of the catalogue on the letters** that the dimensions of the kit read (`KitAtDims`): the letters of
the catalogue have the dimensions of the table in both orientations, the strings of the wire types are spelled in them,
and the cups and pairings of the datum are genuine. -/
def CatalogueDims : Prop :=
  (∀ a ∈ (𝒞).letters, (𝒫).R.letterDim ((𝒫).X.letterOf a) = (routeTable X (routeTyping X)).alphabet.dim a.1 ∧
      (𝒫).R.letterDim ((𝒫).X.letterOf (a.1, !a.2)) = (routeTable X (routeTyping X)).alphabet.dim a.1) ∧
    (∀ a, ∀ x ∈ (𝒞).wl a, x ∈ (𝒞).letters) ∧ GenuineTurns (𝒫).R.letterDim (𝒫).matC (𝒫).X (routeTable X (routeTyping X)).alphabet.dim

/-- **The maps `φ_ψ` of Lemma 14.22 read as the expansion** (`KitAtDetached` at `detachedMapR`): on a bank wire type,
for a tree whose readout leaves spell the strings of their nodes and whose box goes to the string of its dual items. -/
def DetachedReads : Prop :=
  ∀ (ws : WordProgram) (t : RTree) (w : ℕ), w ∈ bankWires X →
    ∀ (l : List Section14Record.Item) (tm : NVal), t.items = some l → t.SpellsV 𝒞 ws ((𝒞).side (w, false)) →
      (detachedMapR X t ws w).tgt = itemsWord ws (dualItems l) →
      (𝒞).treeV (routeTable X (routeTyping X)).alphabet.dim ws ((𝒞).side (w, false)) t = some tm →
      ReadsV (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl (detachedMapR X t ws w)
        ((𝒞).phiV (routeTable X (routeTyping X)).alphabet.dim (w, false) tm ((𝒞).portWords ws (dualItems l)))

theorem recordKit_dims (h : CatalogueDims X) :
    KitAtDims 𝒞 (routeTable X (routeTyping X)).alphabet.dim (recordKit X r) (routeBlocks X).wl where
  dim := rfl
  wl a := by obtain ⟨c, _ | _⟩ := a <;> rfl
  fits := h.1
  wl_mem := h.2.1
  turns := h.2.2

theorem recordAlphabet_coupon (t : ℕ) (U W : Word) (o i : List ℕ) :
    (recordKit X r).A.coupon t U W o i = match (𝒞).fixed t U W with
      | some k => (couponVal k ((𝒞).flatW U) ((𝒞).flatW W)).f (eI W o) (eI U i)
      | none => 0 := rfl

theorem recordKit_fixed : KitAtFixed 𝒞 (routeTable X (routeTyping X)).alphabet.dim (recordKit X r) (routeBlocks X).wl := by
  intro t U W k hk o i _ _
  rw [one_mul, RingHom.id_apply]
  show (recordKit X r).A.coupon t U W o i = _
  rw [recordAlphabet_coupon, hk]

/-- The transported currents of the bank stay in the bank. -/
theorem trW_bank (Y : Word) {M : ℕ} (hM : M ∈ (routeLetters X).bankLetterList) :
    trW (routeTr (routeKeyData X (routeTyping X))) Y M ∈ (routeLetters X).bankLetterList := by
  induction Y with
  | nil => exact hM
  | cons y Y ih => exact routeCur_closed X (routeTyping X) _ ih y

/-- Every current of the bank is the current of a bank wire type of the kit. -/
theorem exists_bankWire {M : ℕ} (hM : M ∈ (routeLetters X).bankLetterList) :
    ∃ b ∈ (routeBanks X).banks false ++ (routeBanks X).banks true,
      (routeExtraction X).vacLetter ((routeBanks X).vacOf b) = M := by
  obtain ⟨s, A, rfl⟩ := (routeLetters X).mem_bankLetterList.mp hM
  set ω := EvenTableInputs.labelNumber
    (.vacuum s A : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)) with hωd
  have hω : ω ∈ (routeTable X (routeTyping X)).vacua s :=
    (routeTableInputs X).vacuum_mem_vacua (route_fd X) (routeTyping X) s A
  refine ⟨bankBlock s ω, ?_, ?_⟩
  · have hb : bankBlock s ω ∈ (routeBanks X).banks s := List.mem_map_of_mem hω
    cases s
    · exact List.mem_append_left _ hb
    · exact List.mem_append_right _ hb
  · show (routeExtraction X).vacLetter (bankBlock s ω / 4 / 2) = _
    rw [(bankBlock_digits s ω).2.1, routeExtraction_vacLetter X s A]

/-- The spelling of the wire of the transported current. -/
theorem wl_transWire (Y : Word) {w M : ℕ} (hw : transCurrent X w = M)
    (hM : M ∈ (routeLetters X).bankLetterList) :
    (𝒞).wl (transWire X Y w) = [(trW (routeTr (routeKeyData X (routeTyping X))) Y M, false)] := by
  have hex := exists_bankWire X (trW_bank X Y hM)
  rw [← hw] at hex
  unfold transWire
  rw [dif_pos hex]
  obtain ⟨hmem, hspec⟩ := hex.choose_spec
  obtain ⟨s, hs⟩ : ∃ s, hex.choose ∈ (routeBanks X).banks s := by
    rcases List.mem_append.mp hmem with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  show flatLetter (routeBlocks X).wl (hex.choose, true) = _
  have hb := (routeBanks X).bankWord s _ hs
  simp only [flatLetter, ↓reduceIte]
  rw [hb, hspec, hw]
  simp [WordNode.dualWord]

/-- The current of a wire spelled undualled in its dual orientation. -/
theorem transCurrent_eq {w M : ℕ} (h : (𝒞).wl (w, false) = [(M, false)]) : transCurrent X w = M := by
  have e : (routeBlocks X).wl w = [(M, false)] := h
  simp [transCurrent, kitWireCurrent, e]

theorem recordKit_transport_src (W : Word) (w : ℕ) (inv : Bool) :
    ((recordKit X r).transport W w inv).src = transSrc W w inv := by
  show (recordTransport X W w inv).src = _
  unfold recordTransport
  split_ifs with h₁ h₂
  · subst h₂; rfl
  · rw [Bool.not_eq_true] at h₂; subst h₂; rfl
  · rfl

/-- Off the bank wire types the map `β` is the transport of the table. -/
theorem recordKit_transport_of_not {w : ℕ} (hw : w ∉ bankWires X) (W : Word) (inv : Bool) :
    (recordKit X r).transport W w inv = transportOf X W w inv := by
  show recordTransport X W w inv = _
  unfold recordTransport
  rw [if_neg hw]

/-- At a bank wire type the inverse map `β` is the bent transport. -/
theorem recordKit_transport_bank {w : ℕ} (hw : w ∈ bankWires X) (W : Word) :
    (recordKit X r).transport W w true = bentTransport X W w := by
  show recordTransport X W w true = _
  unfold recordTransport
  rw [if_pos hw, if_pos rfl]

theorem recordKit_transport : KitAtTransport 𝒞 (routeTable X (routeTyping X)).alphabet.dim (recordKit X r) (routeBlocks X).wl := by
  intro W w inv
  refine ⟨by rw [recordKit_transport_src]; cases inv <;> rfl, fun M hM hb => ?_⟩
  by_cases hw : w ∈ bankWires X
  · exfalso
    obtain ⟨s, hs⟩ : ∃ s, w ∈ (routeBanks X).banks s := by
      rcases List.mem_append.1 hw with h | h
      exacts [⟨false, h⟩, ⟨true, h⟩]
    have e : (routeBlocks X).wl w = [(M, false)] := hM
    rw [(routeBanks X).bankWord s w hs] at e
    simp at e
  rw [recordKit_transport_of_not X r hw]
  have hc := transCurrent_eq X hM
  cases inv
  · rw [if_neg Bool.false_ne_true]
    refine ⟨transWire X ((𝒞).flatW W) w, wl_transWire X _ hc hb, rfl, fun o i _ _ => ?_⟩
    rw [one_mul, RingHom.id_apply]
    show (transportVal X W w false).f _ _ = _
    simp only [transportVal, Bool.false_eq_true, ↓reduceIte, hc]
    rfl
  · rw [if_pos rfl]
    refine ⟨transWire X (WordNode.dualWord ((𝒞).flatW W)) w, wl_transWire X _ hc hb, rfl, fun o i _ _ => ?_⟩
    rw [one_mul, RingHom.id_apply]
    show (transportVal X W w true).f _ _ = _
    simp only [transportVal, ↓reduceIte, hc]
    rfl

theorem recordKit_past : KitAtPast 𝒞 (routeTable X (routeTyping X)).alphabet.dim (recordKit X r) (routeBlocks X).wl :=
  fun W w inv _ => recordKit_transport X r W w inv

theorem entranceConst_ne (r j : ℕ) : entranceConst X r j ≠ 0 := by
  have inj := D.presentation.field.complexEmbedding.injective
  unfold entranceConst
  split_ifs
  · exact inv_ne_zero fun h => (routeEnt X).econst_ne ((map_eq_zero_iff _ inj).1 h)
  · split
    · exact keyScalar_ne X r _
    · exact one_ne_zero

theorem recordConst_ne (r c : ℕ) : recordConst X r c ≠ 0 := by
  have inj := (routeLetters X).K.complexEmbedding.injective
  unfold recordConst
  repeat' split
  all_goals first
    | exact one_ne_zero
    | exact Nat.cast_ne_zero.2 (Fin.pos (Classical.arbitrary (Fin q))).ne'
    | exact entranceConst_ne X r _
    | exact fun h => Units.ne_zero _ ((map_eq_zero_iff _ inj).1 h)
    | exact fun h => rotPairs_ne X (List.mem_of_getElem? ‹(rotPairs X)[_]? = some _›) ((map_eq_zero_iff _ inj).1 h)
    | exact inv_ne_zero fun h => gatherScales_ne X (List.mem_of_getElem? ‹(gatherScales X)[_]? = some _›)
        ((map_eq_zero_iff _ inj).1 h)

theorem recordKit_const (r m : ℕ) : KitAtConst (recordKit X r) m := fun c _ => recordConst_ne X r c

/-- **The maps `φ_ψ` of the kit are those of Lemma 14.22**: the box of a detached tree on a displacement wire is the
map of the system of the candidate of the island, seen from the face (`detachedMapR`). -/
theorem recordKit_detached_eq : (recordKit X r).detached = detachedMapR X := rfl

/-- **The maps `φ_ψ` of the kit read only the nodes of the program below the tree.** -/
theorem recordKit_detachedLocal : (recordKit X r).DetachedLocal := by
  intro t ws more N hB hb
  show detachedMapR X t (ws ++ more) N = detachedMapR X t ws N
  have e := RTree.toCTree_append ws more hB nm0 nm0 t hb (fun _ _ _ _ => rfl)
  unfold detachedMapR detachedMap detachedG
  rw [e]

/-- The guard of the law of the detached trees holds only at the bank wire types. -/
theorem inclusion_bankWires {w : ℕ} (h : ((𝒞).inclusion ((𝒞).side (w, false)) (w, false)).isSome) :
    w ∈ bankWires X := by
  have hb := plusCatalogue_inclusion_bank X (routeBlocks X) (routeBanks X) h
  cases hs : (𝒞).side (w, false) <;> rw [hs] at hb
  · exact List.mem_append_left _ hb
  · exact List.mem_append_right _ hb

theorem recordKit_detached (h : DetachedReads X) :
    KitAtDetached 𝒞 (routeTable X (routeTyping X)).alphabet.dim (recordKit X r) (routeBlocks X).wl :=
  fun ws t w => ⟨detachedMapR_src t ws w, fun hi l tm hl hs ht hv => h ws t w (inclusion_bankWires X hi) l tm hl hs ht hv⟩

/-! ## The bent transports -/

/-- The expansion of the indices of strings of wire types at the dimensions of the letters of the route is the one at
the dimensions of the table. -/
theorem expandI_routeDim : ∀ (W : Word) (o : List ℕ),
    expandI (routeLetters X).dim (routeBlocks X).wl W o = eI W o
  | [], o => by cases o <;> rfl
  | _ :: _, [] => rfl
  | a :: W, i :: o => by
      have h : dimsOf (routeLetters X).dim ((routeBlocks X).wl a.1) =
          dimsOf (routeTable X (routeTyping X)).alphabet.dim ((routeBlocks X).wl a.1) := by
        unfold dimsOf
        exact List.map_congr_left fun x hx => ((routeTable X (routeTyping X)).dim_old ((routeBlocks X).old a.1 x hx)).symm
      simp only [expandI, wholeIdx, h, expandI_routeDim W o]

/-- The spelled string of a string of wire types is its expansion. -/
theorem flatW_expandW : ∀ W : Word, (𝒞).flatW W = expandW (routeBlocks X).wl W
  | [] => rfl
  | a :: W => by
      show (𝒞).wl a ++ (𝒞).flatW W = _
      rw [flatW_expandW W]
      obtain ⟨c, _ | _⟩ := a <;> rfl

/-- A vacuum belongs to one side only. -/
theorem vacua_side {s s' : Bool} {ω : ℕ} (h : ω ∈ (routeTable X (routeTyping X)).vacua s)
    (h' : ω ∈ (routeTable X (routeTyping X)).vacua s') : s = s' := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) (routeTyping X)
  obtain ⟨A, hA⟩ := (routeTableInputs X).mem_vacua fit s ω h
  obtain ⟨A', hA'⟩ := (routeTableInputs X).mem_vacua fit s' ω h'
  have e := TableLabel.number_injective (hA.symm.trans hA')
  simp only [TableLabel.vacuum.injEq] at e
  exact e.1

/-- **The inverse map `β` at a bank wire type is the transport with its current legs bent** (`KitAtBent`). -/
theorem recordKit_bent : KitAtBent 𝒞 (routeTable X (routeTyping X)).alphabet.dim (recordKit X r) (routeBlocks X).wl := by
  intro W w N hin hw hbk hrt
  have hwb : w ∈ bankWires X := inclusion_bankWires X hin
  obtain ⟨s, hs⟩ : ∃ s, w ∈ (routeBanks X).banks s := by
    rcases List.mem_append.1 hwb with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  obtain ⟨ω, hω, rfl⟩ := List.mem_map.1 hs
  have hvω : (routeBanks X).vacOf (bankBlock s ω) = ω := (bankBlock_digits s ω).2.1
  have hNω : (routeExtraction X).vacLetter ω = N := by
    have e : (routeBlocks X).wl (bankBlock s ω) = [(N, true)] := hw
    rw [(routeBanks X).bankWord s _ hs, hvω] at e
    simpa using e
  set Y := (𝒞).flatW W with hYdef
  have hYe : Y = expandW (routeBlocks X).wl W := flatW_expandW X W
  have hYo : ∀ a ∈ Y, a.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
    rw [hYe]; exact expandW_old (routeBlocks X) W
  have hYdo : ∀ a ∈ WordNode.dualWord Y, a.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
    intro a ha
    simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
    obtain ⟨⟨a', o⟩, hm2, rfl⟩ := ha
    exact hYo (a', o) hm2
  set M := (𝒞).trW (WordNode.dualWord Y) N with hMdef
  have hbM : M ∈ (routeLetters X).bankLetterList := hbk
  have hbN : N ∈ (routeLetters X).bankLetterList := hrt ▸ trW_bank X Y hbM
  obtain ⟨b', hb', hb'M⟩ := exists_bankWire X hbM
  obtain ⟨s', hs'⟩ : ∃ s', b' ∈ (routeBanks X).banks s' := by
    rcases List.mem_append.1 hb' with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  obtain ⟨ω', hω', rfl⟩ := List.mem_map.1 hs'
  rw [show (routeBanks X).vacOf (bankBlock s' ω') = ω' from (bankBlock_digits s' ω').2.1] at hb'M
  have eF : trW (routeTr (routeKeyData X (routeTyping X))) Y M = trW (routeLetters X).letterTr Y M :=
    (routeTrW X (routeTyping X) Y hYo M hbM).1
  have eD : trW (routeTr (routeKeyData X (routeTyping X))) (WordNode.dualWord Y) N =
      trW (routeLetters X).letterTr (WordNode.dualWord Y) N :=
    (routeTrW X (routeTyping X) _ hYdo N hbN).1
  obtain ⟨hmem, -⟩ := (routeExtraction X).transportMem s' ω' hω' (expandW (routeBlocks X).wl W)
    (expandW_old (routeBlocks X) W) (expandW_based (routeBlocks X) W)
  have hTN : (routeExtraction X).transported (expandW (routeBlocks X).wl W) ((routeExtraction X).vacLetter ω') = N := by
    rw [hb'M, ← hYe]
    show trW (routeLetters X).letterTr Y M = N
    rw [← eF]; exact hrt
  rw [hTN, ← hNω, (routeExtraction X).vacuumOf_letter s ω hω] at hmem
  have hss : s' = s := (vacua_side X hω hmem).symm
  subst hss
  have hrv : rotTargetVac X W (bankBlock s' ω) = ω' := by
    unfold rotTargetVac
    rw [hvω, hNω, ← hYe]
    show (routeExtraction X).vacuumOf (trW (routeLetters X).letterTr (WordNode.dualWord Y) N) = ω'
    rw [← eD, show trW (routeTr (routeKeyData X (routeTyping X))) (WordNode.dualWord Y) N = M from rfl, ← hb'M,
      (routeExtraction X).vacuumOf_letter s' ω' hω']
  have hrt' : rotTarget X W (bankBlock s' ω) = bankBlock s' ω' := by
    unfold rotTarget
    rw [hrv, (bankBlock_digits s' ω).2.2]
  rw [recordKit_transport_bank X r hwb W]
  refine ⟨rfl, (bankBlock s' ω', false), ?_, ?_, ?_⟩
  · show (routeBlocks X).wl (bankBlock s' ω') = _
    rw [(routeBanks X).bankWord s' _ (List.mem_map_of_mem hω'),
      show (routeBanks X).vacOf (bankBlock s' ω') = ω' from (bankBlock_digits s' ω').2.1, hb'M]
  · show W ++ [(rotTarget X W (bankBlock s' ω), false)] = _
    rw [hrt']
  · have htgt : (bentTransport X W (bankBlock s' ω)).tgt = W ++ [(bankBlock s' ω', false)] := by
      show W ++ [(rotTarget X W (bankBlock s' ω), false)] = _
      rw [hrt']
    intro o i ho hi
    rw [htgt] at ho
    change Valid _ ([(bankBlock s' ω, false)] ++ W) i at hi
    obtain ⟨oW, jj, rfl, hoW, hjj⟩ := valid_split _ ho
    obtain ⟨ii, iW, rfl, hii, hiW⟩ := valid_split _ hi
    obtain ⟨j, rfl, hj⟩ := valid_single hjj
    obtain ⟨i₀, rfl, hi₀⟩ := valid_single hii
    have lo := valid_length hoW
    have wlN : (routeBlocks X).wl (bankBlock s' ω) = [(N, true)] := by
      rw [(routeBanks X).bankWord s' _ hs, hvω, hNω]
    have wlM : (routeBlocks X).wl (bankBlock s' ω') = [(M, true)] := by
      rw [(routeBanks X).bankWord s' _ (List.mem_map_of_mem hω'),
        show (routeBanks X).vacOf (bankBlock s' ω') = ω' from (bankBlock_digits s' ω').2.1, hb'M]
    have hjM : j < (routeTable X (routeTyping X)).alphabet.dim M := by
      have : j < wholeDim (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl (bankBlock s' ω') := hj
      simpa [wholeDim, wlM, dimsOf] using this
    have hiN : i₀ < (routeTable X (routeTyping X)).alphabet.dim N := by
      have : i₀ < wholeDim (routeTable X (routeTyping X)).alphabet.dim (routeBlocks X).wl (bankBlock s' ω) := hi₀
      simpa [wholeDim, wlN, dimsOf] using this
    have eo : eI (W ++ [(bankBlock s' ω', false)]) (oW ++ [j]) = eI W oW ++ [j] := by
      rw [expandI_app W _ oW [j] lo]
      simp [expandI, wholeIdx, wlM, dimsOf, unflat_single]
    have ei : eI ([(bankBlock s' ω, false)] ++ W) ([i₀] ++ iW) = i₀ :: eI W iW := by
      simp [expandI, wholeIdx, wlN, dimsOf, unflat_single]
    have hu : Valid (routeTable X (routeTyping X)).alphabet.dim Y (eI W iW) := by
      rw [hYe]; exact valid_expandI hiW
    have hv : Valid (routeTable X (routeTyping X)).alphabet.dim Y (eI W oW) := by
      rw [hYe]; exact valid_expandI hoW
    have lv := valid_length hv
    have hT := reading_transV X (routeBlocks X) (routeBanks X) Y M hYo hbM
    have hTs : ((𝒞).transV Y M).src = Y ++ [(M, false)] := rfl
    have hTt : ((𝒞).transV Y M).tgt = (N, false) :: Y := by
      show [((𝒞).trW Y M, false)] ++ Y = _
      rw [show (𝒞).trW Y M = N from hrt]; rfl
    rw [one_mul, RingHom.id_apply, htgt]
    show _ = (currentBendV (routeTable X (routeTyping X)).alphabet.dim ((𝒞).transV Y M) Y N M).f
      (eI (W ++ [(bankBlock s' ω', false)]) (oW ++ [j])) (eI ([(bankBlock s' ω, false)] ++ W) ([i₀] ++ iW))
    rw [eo, ei, currentBendV_f _ _ Y N M hTs hTt hiN hjM hu hv]
    rw [hT.2.2 _ _ (by rw [hTt]; exact List.Forall₂.cons hiN hv)
      (by rw [hTs]; exact List.rel_append hu (List.Forall₂.cons hjM List.Forall₂.nil))]
    show (routeLetters X).K.complexEmbedding ((routeExtraction X).tauG (expandW (routeBlocks X).wl W)
      (some (rotTargetVac X W (bankBlock s' ω)))
      (expandI (routeLetters X).dim (routeBlocks X).wl (W ++ [(rotTarget X W (bankBlock s' ω), false)]) (oW ++ [j]))
      (expandI (routeLetters X).dim (routeBlocks X).wl ([(bankBlock s' ω, false)] ++ W) ([i₀] ++ iW))) = _
    rw [expandI_routeDim, expandI_routeDim, hrt', eo, ei, hrv, ← hYe]
    by_cases hY0 : Y = []
    · have hv0 : eI W oW = [] := List.eq_nil_of_length_eq_zero (by rw [lv, hY0]; rfl)
      have hu0 : eI W iW = [] := List.eq_nil_of_length_eq_zero (by rw [valid_length hu, hY0]; rfl)
      have hMN : M = N := by rw [← hrt, hY0]; rfl
      simp only [ReplayTable.FoldedExtraction.tauG, hY0, ↓reduceIte, hv0, hu0, List.nil_append]
      have hc := routeTransport_coupon X (routeTyping X) [] M
      simp only [List.nil_append] at hc
      rw [show trW (routeTr (routeKeyData X (routeTyping X))) [] M = trW (routeLetters X).letterTr [] M from rfl, hc]
      simp only [tableTransportFold, List.cons.injEq, and_true]
      by_cases hij : i₀ = j
      · subst hij; simp
      · have hji : ¬ j = i₀ := fun h => hij h.symm
        simp [hij, hji]
    · simp only [ReplayTable.FoldedExtraction.tauG, hY0, ↓reduceIte, hb'M]
      rw [← (routeTable X (routeTyping X)).alphabet_coupon_transportLabel]
      have hTr : (routeExtraction X).transported Y M = trW (routeTr (routeKeyData X (routeTyping X))) Y M := by
        show trW (routeLetters X).letterTr Y M = _
        rw [eF]
      rw [hTr]
      congr 2
      · simp [List.take_left' lv]
      · simp [List.drop_left' lv]

/-! ## The transport along a concatenation -/

/-- **The fold of the letter transports at a concatenation**: the contraction of the folds through the two
parts over the running current between them. -/
theorem tableTransportFold_append {K₀ : Type} [CommRing K₀] (dimOf : ℕ → ℕ) (tr : Letter → ℕ → ℕ)
    (leaf : Letter → ℕ → List ℕ → List ℕ → K₀) (X₂ : Word) (M : ℕ) (o₂ i₂ : List ℕ) :
    ∀ (X₁ : Word) (n : ℕ) (o₁ i₁ : List ℕ), n < dimOf (trW tr X₁ (trW tr X₂ M)) →
      o₁.length = X₁.length → i₁.length = X₁.length →
      tableTransportFold dimOf tr leaf (X₁ ++ X₂) M (n :: (o₁ ++ o₂)) (i₁ ++ i₂) =
        ∑ m : Fin (dimOf (trW tr X₂ M)),
          tableTransportFold dimOf tr leaf X₁ (trW tr X₂ M) (n :: o₁) (i₁ ++ [m.val]) *
            tableTransportFold dimOf tr leaf X₂ M (m.val :: o₂) i₂
  | [], n, o₁, i₁, hn, ho, hi => by
      rw [List.eq_nil_of_length_eq_zero ho, List.eq_nil_of_length_eq_zero hi]
      simp only [List.nil_append, tableTransportFold, trW, List.cons.injEq, and_true] at hn ⊢
      rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro b _ hb
        have : ¬ n = b.val := fun e => hb (Fin.ext e.symm)
        simp [this]
      · simp
  | x :: X₁, n, o₁, i₁, hn, ho, hi => by
      obtain ⟨a', o₁, rfl⟩ : ∃ a' o, o₁ = a' :: o := by
        cases o₁ with
        | nil => simp at ho
        | cons a' o => exact ⟨a', o, rfl⟩
      obtain ⟨a, i₁, rfl⟩ : ∃ a i, i₁ = a :: i := by
        cases i₁ with
        | nil => simp at hi
        | cons a i => exact ⟨a, i, rfl⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at ho hi
      simp only [List.cons_append, tableTransportFold]
      rw [trW_append tr X₁ X₂ M]
      have ih := fun (m : Fin (dimOf (trW tr X₁ (trW tr X₂ M)))) =>
        tableTransportFold_append dimOf tr leaf X₂ M o₂ i₂ X₁ m.val o₁ i₁ m.isLt ho hi
      simp only [ih, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

/-- **The transport of the catalogue is the fold of the letter transports**, read in `ℂ`. -/
theorem transV_eqOn_fold (Y : Word) (M : ℕ) (hY : ∀ a ∈ Y, a.1 ∈ (routeTable X (routeTyping X)).oldLetters)
    (hM : M ∈ (routeLetters X).bankLetterList) :
    NVal.EqOn (routeTable X (routeTyping X)).alphabet.dim ((𝒞).transV Y M)
      ⟨Y ++ [(M, false)], ((𝒞).trW Y M, false) :: Y, fun o i => (routeLetters X).K.complexEmbedding
        (tableTransportFold (routeLetters X).dim (routeLetters X).letterTr (routeLetters X).letterTransportEntry
          Y M o i)⟩ := by
  refine (reading_transV X (routeBlocks X) (routeBanks X) Y M hY hM).trans ⟨rfl, rfl, fun o i _ _ => ?_⟩
  dsimp only
  rw [(routeTrW X (routeTyping X) Y hY M hM).1, routeTransport_coupon]

theorem dim_bank {N : ℕ} (hN : N ∈ (routeLetters X).bankLetterList) :
    (routeLetters X).dim N = (routeTable X (routeTyping X)).alphabet.dim N :=
  ((routeTable X (routeTyping X)).dim_old (routeBankLetter_old X (routeTyping X) hN)).symm

/-- **The transport of the catalogue along a concatenation** (`KitAtTransFold`), at the matrix of the datum. -/
theorem recordKit_fold : KitAtTransFold 𝒞 (routeTable X (routeTyping X)).alphabet.dim where
  trW_nil _ := rfl
  trW_append Y Z M := trW_append _ Y Z M
  bank_trW Y _ h := trW_bank X Y h
  bank_letters _ h := mem_nameLetters.mpr (bank_name X (routeTyping X) h)
  transV_nil M hM := by
    refine (transV_eqOn_fold X [] M (fun _ h => absurd h List.not_mem_nil) hM).trans ⟨rfl, rfl, fun o i _ _ => ?_⟩
    show (routeLetters X).K.complexEmbedding (if o = i then 1 else 0) = if o = i then 1 else 0
    split_ifs <;> simp
  transV_append Y Z M hold hM := by
    have hY : ∀ a ∈ Y, a.1 ∈ (routeTable X (routeTyping X)).oldLetters :=
      fun a ha => hold a (List.mem_append_left _ ha)
    have hZ : ∀ a ∈ Z, a.1 ∈ (routeTable X (routeTyping X)).oldLetters :=
      fun a ha => hold a (List.mem_append_right _ ha)
    have hRb : (𝒞).trW Z M ∈ (routeLetters X).bankLetterList := trW_bank X Z hM
    have hR' : (𝒞).trW Z M = trW (routeLetters X).letterTr Z M := (routeTrW X (routeTyping X) Z hZ M hM).1
    have hN' : (𝒞).trW Y ((𝒞).trW Z M) = trW (routeLetters X).letterTr Y (trW (routeLetters X).letterTr Z M) := by
      rw [← hR']; exact (routeTrW X (routeTyping X) Y hY _ hRb).1
    have hNb : (𝒞).trW Y ((𝒞).trW Z M) ∈ (routeLetters X).bankLetterList := trW_bank X Y hRb
    refine (transV_eqOn_fold X (Y ++ Z) M hold hM).trans (NVal.EqOn.trans ?_
      (NVal.EqOn.comp (NVal.EqOn.tensor (NVal.EqOn.refl _) (transV_eqOn_fold X Z M hZ hM).symm)
        (NVal.EqOn.tensor (transV_eqOn_fold X Y _ hY hRb).symm (NVal.EqOn.refl _))
        (by simp [NVal.tensor, NVal.idOn])))
    rw [show (𝒞).trW (Y ++ Z) M = (𝒞).trW Y ((𝒞).trW Z M) from trW_append _ Y Z M]
    refine transNV_append_eqOn _ Y Z M ((𝒞).trW Z M) ((𝒞).trW Y ((𝒞).trW Z M)) _ _ _
      fun n oY oZ iY iZ m hn hoY _ hiY _ => ?_
    have hn' : n < (routeLetters X).dim (trW (routeLetters X).letterTr Y (trW (routeLetters X).letterTr Z M)) := by
      rw [← hN', dim_bank X hNb]; exact hn
    rw [List.append_assoc, tableTransportFold_append _ _ _ Z M oZ (iZ ++ [m]) Y n oY iY hn' (valid_length hoY)
      (valid_length hiY), map_sum]
    simp only [map_mul]
    rw [Fin.sum_univ_eq_sum_range (fun r => (routeLetters X).K.complexEmbedding
        (tableTransportFold (routeLetters X).dim (routeLetters X).letterTr (routeLetters X).letterTransportEntry Y
          (trW (routeLetters X).letterTr Z M) (n :: oY) (iY ++ [r])) *
        (routeLetters X).K.complexEmbedding
        (tableTransportFold (routeLetters X).dim (routeLetters X).letterTr (routeLetters X).letterTransportEntry Z M
          (r :: oZ) (iZ ++ [m]))),
      Fin.sum_univ_eq_sum_range (fun r => (routeLetters X).K.complexEmbedding
        (tableTransportFold (routeLetters X).dim (routeLetters X).letterTr (routeLetters X).letterTransportEntry Y
          ((𝒞).trW Z M) (n :: oY) (iY ++ [r])) *
        (routeLetters X).K.complexEmbedding
        (tableTransportFold (routeLetters X).dim (routeLetters X).letterTr (routeLetters X).letterTransportEntry Z M
          (r :: oZ) (iZ ++ [m]))), ← dim_bank X hRb, hR']

/-! ## The lengths of the strings of the wire types -/

/-- A bound on the lengths of the strings of the wire types: one more than the lengths of all class strings and
readout strings of the weights. -/
def routeWlBound : ℕ :=
  1 + ∑ s : Bool, ((Finset.range ((routeEnt X).N + 1)).sum fun j => ((routeEnt X).str s j).length) +
    ∑ s : Bool, ((Finset.range ((routeEnt X).fieldCount s)).sum fun n => ((routeEnt X).zword s n).length)

theorem routeWl_length_le (c : ℕ) : (routeWl X c).length ≤ routeWlBound X := by
  unfold routeWl routeWlBound
  have hstr : ∀ s j, j ≤ (routeEnt X).N → ((routeEnt X).str s j).length ≤
      ∑ s : Bool, ((Finset.range ((routeEnt X).N + 1)).sum fun j => ((routeEnt X).str s j).length) := by
    intro s j hj
    calc ((routeEnt X).str s j).length ≤
          (Finset.range ((routeEnt X).N + 1)).sum fun j => ((routeEnt X).str s j).length :=
          Finset.single_le_sum (f := fun j => ((routeEnt X).str s j).length) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
      _ ≤ _ := Finset.single_le_sum (f := fun s => (Finset.range ((routeEnt X).N + 1)).sum
            fun j => ((routeEnt X).str s j).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  have hz : ∀ s n, n < (routeEnt X).fieldCount s → ((routeEnt X).zword s n).length ≤
      ∑ s : Bool, ((Finset.range ((routeEnt X).fieldCount s)).sum fun n => ((routeEnt X).zword s n).length) := by
    intro s n hn
    calc ((routeEnt X).zword s n).length ≤
          (Finset.range ((routeEnt X).fieldCount s)).sum fun n => ((routeEnt X).zword s n).length :=
          Finset.single_le_sum (f := fun n => ((routeEnt X).zword s n).length) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr hn)
      _ ≤ _ := Finset.single_le_sum (f := fun s => (Finset.range ((routeEnt X).fieldCount s)).sum
            fun n => ((routeEnt X).zword s n).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  split_ifs with h0 h1 h2 h3 h4 h5
  · have := hstr (sideOf (c / 4)) (c / 4 / 2) h1.2; omega
  · simp
  · have := hz (sideOf (c / 4)) (c / 4 / 2) h3; omega
  · simp
  · simp; omega
  · simp
  · simp

/-- **Every letter of the kit is spelled in at most `routeWlBound` letters of the datum.** -/
theorem plusCatalogue_wl_bound :
    ∃ W, 1 ≤ W ∧ ∀ a, ((plusCatalogue X (routeBlocks X) (routeBanks X)).wl a).length ≤ W := by
  refine ⟨routeWlBound X, by unfold routeWlBound; omega, fun a => ?_⟩
  show (flatLetter (routeBlocks X).wl a).length ≤ _
  unfold flatLetter
  split
  · rw [SymPlGH.Record.Direct.length_dualWord]; exact routeWl_length_le X a.1
  · exact routeWl_length_le X a.1

/-- **The crossings of the colour depend only on the string** (`PassAppendLaw`), at the matrix of the datum: both are
the passage of the strand through the string. -/
theorem recordKit_pass : PassAppendLaw 𝒞 (routeTable X (routeTyping X)).alphabet.dim (fun a => a.1 ∈ (𝒞).oldNames) := by
  intro s Ys Zs he hy
  have hz : ∀ a ∈ Zs.reverse.reverse.flatten, a.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
    rw [List.reverse_reverse, ← he]; exact hy
  have hy' : ∀ a ∈ Ys.reverse.reverse.flatten, a.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
    rw [List.reverse_reverse]; exact hy
  refine ⟨by simp [PlusCatalogue.crossLeftV, crossLeftRevV_src, he], by simp [PlusCatalogue.crossLeftV,
    crossLeftRevV_tgt, he], fun o i ho hi => ?_⟩
  simp only [PlusCatalogue.crossLeftV, crossLeftRevV_tgt, crossLeftRevV_src, List.reverse_reverse] at ho hi
  obtain ⟨a, O, ha, vO, rfl⟩ := List.forall₂_cons_left_iff.mp ho
  obtain ⟨u, bb, rfl, vu, vb⟩ := valid_append_iff.mp hi
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (valid_length vb)
  have hb : b < (routeTable X (routeTyping X)).alphabet.dim ((𝒞).colourLetter s false).1 := by
    cases vb with | cons h _ => exact h
  have hdA : (routeTable X (routeTyping X)).alphabet.dim ((𝒞).colourLetter s false).1 = (routeTable X (routeTyping X)).q :=
    (routeTable X (routeTyping X)).dim_strand s
  unfold PlusCatalogue.crossLeftV
  rw [show a :: O = [a] ++ O from rfl,
    crossLeftRevV_f X (routeBlocks X) (routeBanks X) s Ys.reverse hy' (by rw [List.reverse_reverse]; exact vO)
      (by rw [List.reverse_reverse]; exact vu) (hdA ▸ ha) (hdA ▸ hb),
    crossLeftRevV_f X (routeBlocks X) (routeBanks X) s Zs.reverse hz (by rw [List.reverse_reverse, ← he]; exact vO)
      (by rw [List.reverse_reverse, ← he]; exact vu) (hdA ▸ ha) (hdA ▸ hb)]
  simp only [List.reverse_reverse, he]

/-- **The laws of the kit at the expansion** (Section 14.10), at the matrix of the datum. -/
theorem recordKit_laws (hd : CatalogueDims X) (hφ : DetachedReads X) (m : ℕ) :
    KitAtLaws 𝒞 (routeTable X (routeTyping X)).alphabet.dim (recordKit X r) (routeBlocks X).wl m where
  dims := recordKit_dims X r hd
  fixed := recordKit_fixed X r
  past := recordKit_past X r
  transport := recordKit_transport X r
  bent := recordKit_bent X r
  detached := recordKit_detached X r hφ
  const := recordKit_const X r m
  fold := recordKit_fold X
  pass := recordKit_pass X

end Route

end SymPlGH.Paper.Section14RecordKit
