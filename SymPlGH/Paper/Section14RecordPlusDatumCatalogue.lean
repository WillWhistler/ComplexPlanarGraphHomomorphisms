module

public import SymPlGH.Paper.Section14RecordPlusDatumPlus
public import SymPlGH.Paper.Section14RecordPlusDatumFlat
public import SymPlGH.Paper.Section14RecordPlusEntryDecoFlat
public import SymPlGH.Paper.Section14RecordKitRoute
public import SymPlGH.Even.Direct.White.WhitePetalFuseNorm

@[expose] public section

attribute [local simp] Function.swap

/-!
# The local tensors and crossings of the expansion in its datum

The letters of the kit at the matrix of the datum are wire types, strings of letters of the table of the route
(Lemma 14.13). The expansion of the closed diagram is read over the program of a record with its wire types spelled out
(`flat`), and its local tensors are coupons of the datum of the expansion (Section 14.10, 'The expansion of the closed
diagram'):

* a fixed tensor of the kit between two words: the occurrence of its label of the table between the spelled words;
* a listed readout of a side: the decoder of the table on the string of its wire type and the colour wire of the side,
  read as a map from the colour wire to the string with the entries of the decoder (`readoutKey`);
* the position of the map `β` of a single wire type past a displacement wire `[(M, true)]`, between the words of the
  transport of the spelled wire past the dual current, a reserved position with the zero table (the expansion reads
  `β` through the transports of the table);
* the inclusion of a displacement wire into the matrices of the colour wire of a side: the closure of the orthonormal
  chart of the vacuum of its bank (the row of the matrix on the dual colour leg), and its adjoint;
* the equality tensors of the colour of a side with one and three legs: COPY of the strand;
* the crossings of the colour wire of a side, or of its dual, with words (`plusX`), and the genuine cups and caps.

`kitExtra X B V` lists the transports of the wire types past the dual currents of the banks and the closures of the
orthonormal charts of the vacua; `plusDataKit X B V` is the
data of the expansion at the kit (`plusDataAt` with these transports), and `plusCatalogue X B V` its catalogue.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-! ## Coupons named by their keys and words -/

/-- The datum coupon of a coupon of the route. -/
def plusOldIdx (k : Fin (routeDatumAt X R).coupons) : Fin (plusCore X R ex).coupons :=
  EvenDatumCore'.oldIdx (routeDatumAt X R) (plusKeysAt X R ex) (plusWords (routeTable X R) (routeKeyData X R))
    (plusTable (routeTable X R) (routeKeyData X R)) k

/-- **The coupon of a key of the route catalogue** in the signature of the datum of the expansion. -/
def oldCoupon (key : CouponKey) (h : key ∈ (routeKeyData X R).keys (T := routeTable X R)) :
    Fin (plusRD X R ex).signature.coupons :=
  (plusCore X R ex).tableCoupon (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (plusOldIdx X R ex ((routeCouponsAt X R).idx key h))

theorem oldCoupon_words (key : CouponKey) (h : key ∈ (routeKeyData X R).keys (T := routeTable X R)) :
    (plusRD X R ex).signature.input (oldCoupon X R ex key h) =
        ((routeKeyData X R).words (T := routeTable X R) key).1.map (plusLo X R ex) ∧
      (plusRD X R ex).signature.output (oldCoupon X R ex key h) =
        ((routeKeyData X R).words (T := routeTable X R) key).2.map (plusLo X R ex) := by
  have hw : (plusCore X R ex).couponWords (plusOldIdx X R ex ((routeCouponsAt X R).idx key h)) =
      (routeKeyData X R).words (T := routeTable X R) key :=
    (EvenDatumCore'.oldIdx_words _ _ _ _ _).trans ((routeCouponsAt X R).idx_words key h)
  unfold oldCoupon
  rw [EvenDatumCore.tableCoupon_input, EvenDatumCore.tableCoupon_output, hw]
  exact ⟨rfl, rfl⟩

/-- **The coupon of a key of the route between two words**, when the key is in the catalogue with these words. -/
def oldAt (key : CouponKey) (u v : Word) : Option (Fin (plusRD X R ex).signature.coupons) :=
  if h : key ∈ (routeKeyData X R).keys (T := routeTable X R) ∧
      (routeKeyData X R).words (T := routeTable X R) key = (u, v) then some (oldCoupon X R ex key h.1)
  else none

theorem oldAt_words {key : CouponKey} {u v : Word} {k : Fin (plusRD X R ex).signature.coupons}
    (h : oldAt X R ex key u v = some k) :
    (plusRD X R ex).signature.input k = u.map (plusLo X R ex) ∧
      (plusRD X R ex).signature.output k = v.map (plusLo X R ex) := by
  unfold oldAt at h
  split_ifs at h with hk
  obtain rfl := Option.some.inj h
  have hw := oldCoupon_words X R ex key hk.1
  have e := hk.2
  exact ⟨hw.1.trans (by rw [e]), hw.2.trans (by rw [e])⟩

/-- **The coupon of an added key between two words**, when the key is added with these words. -/
def keyAt (key : PlusKey) (u v : Word) : Option (Fin (plusRD X R ex).signature.coupons) :=
  if h : key ∈ plusKeysAt X R ex ∧ plusWords (routeTable X R) (routeKeyData X R) key = (u, v) then
    some (keyCoupon X R ex key h.1)
  else none

theorem keyAt_words {key : PlusKey} {u v : Word} {k : Fin (plusRD X R ex).signature.coupons}
    (h : keyAt X R ex key u v = some k) :
    (plusRD X R ex).signature.input k = u.map (plusLo X R ex) ∧
      (plusRD X R ex).signature.output k = v.map (plusLo X R ex) := by
  unfold keyAt at h
  split_ifs at h with hk
  obtain rfl := Option.some.inj h
  rw [keyCoupon_input, keyCoupon_output, hk.2]
  exact ⟨rfl, rfl⟩

theorem keyAt_isSome {key : PlusKey} {u v : Word} (h : key ∈ plusKeysAt X R ex)
    (hw : plusWords (routeTable X R) (routeKeyData X R) key = (u, v)) : (keyAt X R ex key u v).isSome := by
  unfold keyAt
  rw [dite_eq_left_of_eq_true (eq_true ⟨h, hw⟩)]
  rfl

theorem oldAt_isSome {key : CouponKey} {u v : Word} (h : key ∈ (routeKeyData X R).keys (T := routeTable X R))
    (hw : (routeKeyData X R).words (T := routeTable X R) key = (u, v)) : (oldAt X R ex key u v).isSome := by
  unfold oldAt
  rw [dite_eq_left_of_eq_true (eq_true ⟨h, hw⟩)]
  rfl

/-! ## The catalogue at the kit -/

section Kit

variable (B : KitBlocks X) (V : KitBanks B)

local notation "𝕋" => routeTable X (routeTyping X)
local notation "κR" => routeKeyData X (routeTyping X)

/-- The current of a displacement wire: the letter of its string `[(M, true)]`. -/
def wireCurrent (w : ℕ) : ℕ := ((B.wl w).headD (0, false)).1

/-- **The position of the transport of a spelled string past a dual current** (the base vector's string `[(M, true)]`
of a bank wire): from `W M^∨` to `M'^∨ W`, `M'` the transported current, named by the transport of the table from `W M`
to `M' W`, or from `M'^∨ W` to `W M^∨` for the inverse; a reserved position with the zero table. -/
def transportKey (W : Word) (M : ℕ) (inv : Bool) : PlusKey :=
  .mate (𝕋).transportLabel (W ++ [(M, false)]) ((trW (routeTr κR) W M, false) :: W)
    (W ++ [(M, true)]) ((trW (routeTr κR) W M, true) :: W) inv

/-- **The closure of the orthonormal chart of the vacuum of a bank wire** of a side: the island label of the closure
of the chart `j_M` of the current of the vacuum (the chart of the island completion of the route), from the string
of the bank wire `[(M, true)]` to the two legs `[A^∨, A]` of the colour wire, the row of the matrix on `A^∨`; its
adjoint for `adj = true`. -/
def closureKey (s : Bool) (b : ℕ) (adj : Bool) : PlusKey :=
  .tab ((𝕋).islandLabel (.cl ((𝕋).L.strand s) 0 ((routeIslands X s).chart (V.vacOf b)))) (B.wl b)
    [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] adj

/-- **The position of the closure of the orthonormal chart of the vacuum of a bank wire at the undualled current**:
from the undualled string `[(M, false)]` of the bank wire to `[A^∨, A]`, or back for `adj = true`, named by the closure;
a reserved position with the zero table. -/
def closureKeyU (s : Bool) (b : ℕ) (adj : Bool) : PlusKey :=
  .retype ((𝕋).islandLabel (.cl ((𝕋).L.strand s) 0 ((routeIslands X s).chart (V.vacOf b)))) (B.wl b)
    [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] (WordNode.dualWord (B.wl b))
    [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] adj

/-! ### The fixed boxes of the entrance -/

/-- The label of a key of the route catalogue (`0` for a key that is no occurrence). -/
def keyLabel : CouponKey → ℕ
  | .occ l _ _ => l
  | _ => 0

/-- **The base of the labels of the boxes of the entrance**: above the label of every occurrence of the route. -/
def entBase : ℕ := ((κR).keys (T := 𝕋)).foldr (fun k m => max (keyLabel k) m) 0 + 1

/-- **The completed map of a box of the entrance**: the box without its two vacua, a map from the two bank wires to
the legs of the box (the second factor of the owner recipe `completedOwner`). -/
def entMap : Expr → Expr
  | .comp _ m => m
  | e => e

/-- **The label of the box `B_f` of the vertex state `n` of the side `s`** (the recipe `vnode s n` of the entrance). -/
def entVBoxTag (s : Bool) (n : ℕ) : ℕ := entBase X + 8 * (2 * n + s.toNat)

/-- **The label of the split box `J_j` of the side `s`** (the recipe `jn s j` of the entrance). -/
def entSplitTag (s : Bool) (j : ℕ) : ℕ := entBase X + 8 * (2 * j + s.toNat) + 1

/-- **The label of the box of an edge** (the recipe `edge` of the entrance). -/
def entEdgeTag : ℕ := entBase X + 2

/-- **The label of the completed map of the box `B_f`.** -/
def entVBoxMapTag (s : Bool) (n : ℕ) : ℕ := entBase X + 8 * (2 * n + s.toNat) + 4

/-- **The label of the completed map of the split box `J_j`.** -/
def entSplitMapTag (s : Bool) (j : ℕ) : ℕ := entBase X + 8 * (2 * j + s.toNat) + 5

/-- **The label of the completed map of the box of an edge.** -/
def entEdgeMapTag : ℕ := entBase X + 6

/-- **The recipe of the entrance named by a label** above the base. -/
def entRecipe (t : ℕ) : Option Expr :=
  if entBase X ≤ t then
    let k := t - entBase X
    if k % 8 = 0 then
      (if k / 8 / 2 < (routeEnt X).fieldCount (k / 8 % 2 = 1) then
        some ((routeEnt X).vnode (k / 8 % 2 = 1) (k / 8 / 2)) else none)
    else if k % 8 = 1 then
      (if k / 8 / 2 ≤ (routeEnt X).N then some ((routeEnt X).jn (k / 8 % 2 = 1) (k / 8 / 2)) else none)
    else if k = 2 then some (routeEnt X).edge
    else if k % 8 = 4 then
      (if k / 8 / 2 < (routeEnt X).fieldCount (k / 8 % 2 = 1) then
        some (entMap ((routeEnt X).vnode (k / 8 % 2 = 1) (k / 8 / 2))) else none)
    else if k % 8 = 5 then
      (if k / 8 / 2 ≤ (routeEnt X).N then some (entMap ((routeEnt X).jn (k / 8 % 2 = 1) (k / 8 / 2))) else none)
    else if k = 6 then some (entMap (routeEnt X).edge)
    else none
  else none

theorem entRecipe_eq (t : ℕ) (h : entBase X ≤ t) : entRecipe X t =
    let k := t - entBase X
    if k % 8 = 0 then
      (if k / 8 / 2 < (routeEnt X).fieldCount (k / 8 % 2 = 1) then
        some ((routeEnt X).vnode (k / 8 % 2 = 1) (k / 8 / 2)) else none)
    else if k % 8 = 1 then
      (if k / 8 / 2 ≤ (routeEnt X).N then some ((routeEnt X).jn (k / 8 % 2 = 1) (k / 8 / 2)) else none)
    else if k = 2 then some (routeEnt X).edge
    else if k % 8 = 4 then
      (if k / 8 / 2 < (routeEnt X).fieldCount (k / 8 % 2 = 1) then
        some (entMap ((routeEnt X).vnode (k / 8 % 2 = 1) (k / 8 / 2))) else none)
    else if k % 8 = 5 then
      (if k / 8 / 2 ≤ (routeEnt X).N then some (entMap ((routeEnt X).jn (k / 8 % 2 = 1) (k / 8 / 2))) else none)
    else if k = 6 then some (entMap (routeEnt X).edge)
    else none := by
  unfold entRecipe
  simp only [h, ↓reduceIte]

theorem side_of_toNat (s : Bool) (n : ℕ) : ((2 * n + s.toNat) % 2 = 1) = (s = true) ∧ (2 * n + s.toNat) / 2 = n := by
  cases s <;> simp
  omega

theorem entRecipe_vbox (s : Bool) {n : ℕ} (hn : n < (routeEnt X).fieldCount s) : entRecipe X (entVBoxTag X s n) = some ((routeEnt X).vnode s n) := by
  rw [entRecipe_eq X _ (by unfold entVBoxTag; omega)]
  have hk : entVBoxTag X s n - entBase X = 8 * (2 * n + s.toNat) := by unfold entVBoxTag; omega
  simp only [hk, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by norm_num : 0 < 8)]
  obtain ⟨h1, h2⟩ := side_of_toNat s n
  rw [h2]
  cases s <;> simp [hn]

theorem entRecipe_split (s : Bool) {j : ℕ} (hj : j ≤ (routeEnt X).N) : entRecipe X (entSplitTag X s j) = some ((routeEnt X).jn s j) := by
  rw [entRecipe_eq X _ (by unfold entSplitTag; omega)]
  have hk : entSplitTag X s j - entBase X = 8 * (2 * j + s.toNat) + 1 := by unfold entSplitTag; omega
  have h0 : (8 * (2 * j + s.toNat) + 1) % 8 = 1 := by omega
  have h1 : (8 * (2 * j + s.toNat) + 1) / 8 = 2 * j + s.toNat := by omega
  simp only [hk, h0, h1, one_ne_zero, ↓reduceIte]
  obtain ⟨-, h2⟩ := side_of_toNat s j
  rw [h2]
  cases s <;> simp [hj]

theorem entRecipe_edge : entRecipe X (entEdgeTag X) = some (routeEnt X).edge := by
  rw [entRecipe_eq X _ (by unfold entEdgeTag; omega)]
  have hk : entEdgeTag X - entBase X = 2 := by unfold entEdgeTag; omega
  simp only [hk]
  rfl

theorem entRecipe_vboxMap (s : Bool) {n : ℕ} (hn : n < (routeEnt X).fieldCount s) :
    entRecipe X (entVBoxMapTag X s n) = some (entMap ((routeEnt X).vnode s n)) := by
  rw [entRecipe_eq X _ (by unfold entVBoxMapTag; omega)]
  have hk : entVBoxMapTag X s n - entBase X = 8 * (2 * n + s.toNat) + 4 := by unfold entVBoxMapTag; omega
  have h0 : (8 * (2 * n + s.toNat) + 4) % 8 = 4 := by omega
  have h1 : (8 * (2 * n + s.toNat) + 4) / 8 = 2 * n + s.toNat := by omega
  have h3 : 8 * (2 * n + s.toNat) + 4 ≠ 2 := by omega
  simp only [hk, h0, h1, h3, ↓reduceIte, show (4 : ℕ) ≠ 0 by norm_num, show (4 : ℕ) ≠ 1 by norm_num]
  obtain ⟨-, h2⟩ := side_of_toNat s n
  rw [h2]
  cases s <;> simp [hn]

theorem entRecipe_splitMap (s : Bool) {j : ℕ} (hj : j ≤ (routeEnt X).N) :
    entRecipe X (entSplitMapTag X s j) = some (entMap ((routeEnt X).jn s j)) := by
  rw [entRecipe_eq X _ (by unfold entSplitMapTag; omega)]
  have hk : entSplitMapTag X s j - entBase X = 8 * (2 * j + s.toNat) + 5 := by unfold entSplitMapTag; omega
  have h0 : (8 * (2 * j + s.toNat) + 5) % 8 = 5 := by omega
  have h1 : (8 * (2 * j + s.toNat) + 5) / 8 = 2 * j + s.toNat := by omega
  have h3 : 8 * (2 * j + s.toNat) + 5 ≠ 2 := by omega
  simp only [hk, h0, h1, h3, ↓reduceIte, show (5 : ℕ) ≠ 0 by norm_num, show (5 : ℕ) ≠ 1 by norm_num,
    show (5 : ℕ) ≠ 4 by norm_num]
  obtain ⟨-, h2⟩ := side_of_toNat s j
  rw [h2]
  cases s <;> simp [hj]

theorem entRecipe_edgeMap : entRecipe X (entEdgeMapTag X) = some (entMap (routeEnt X).edge) := by
  rw [entRecipe_eq X _ (by unfold entEdgeMapTag; omega)]
  have hk : entEdgeMapTag X - entBase X = 6 := by unfold entEdgeMapTag; omega
  simp only [hk]
  rfl

/-! ### The gather maps of two base-vector forms -/

/-- The code of an optional vacuum: `0` for none, `ω + 1` for the vacuum `ω`. -/
def gatherOptCode : Option ℕ → ℕ
  | none => 0
  | some ω => ω + 1

/-- The optional vacuum of a code. -/
def gatherOptDecode (c : ℕ) : Option ℕ := if c = 0 then none else some (c - 1)

theorem gatherOptDecode_gatherOptCode (o : Option ℕ) : gatherOptDecode (gatherOptCode o) = o := by
  cases o <;> simp [gatherOptCode, gatherOptDecode]

/-- **The word program of the gather maps**: the words of the fusion of the vacua written after the empty program. -/
abbrev gatherWords : WordProgram := [] ++ (routeExtraction X).fuseMore [] (routeExtraction X).vacLetters [] []

/-- **The gather map of the vacua `N₁'`, `N₁`, `N₂'`, `N₂`** (of the right, left, right and left side, each optional):
the normalization of the list of the four factors, from the string of the base vectors of the two gathered vacua to
the string of the four (`exists_gather`). -/
def gatherExpr (oR₁ oL₁ oR₂ oL₂ : Option ℕ) : Expr :=
  (routeExtraction X).vnormE ((routeExtraction X).fuseAddrsOf [] (routeExtraction X).vacLetters [] [])
    (gatherWords X) [(oR₁, true), (oL₁, false), (oR₂, true), (oL₂, false)]

/-- The key of a gather map. -/
abbrev gatherKey (oR₁ oL₁ oR₂ oL₂ : Option ℕ) : PlusKey := .recipe (gatherExpr X oR₁ oL₁ oR₂ oL₂) (gatherWords X)

/-- **The label of the gather map** of four optional vacua. -/
def entGatherTag (oR₁ oL₁ oR₂ oL₂ : Option ℕ) : ℕ :=
  entBase X + 8 * Nat.pair (Nat.pair (gatherOptCode oR₁) (gatherOptCode oL₁)) (Nat.pair (gatherOptCode oR₂) (gatherOptCode oL₂)) + 3

/-- **The number `1` on the empty string**, as a recipe over the empty program. -/
abbrev unitKey : PlusKey := .recipe (.identity 0) []

/-- **The label of the number `1` on the empty string**: above the base, of the kind `7`. -/
def unitTag : ℕ := entBase X + 7

/-- **The gather map named by a label**, above the base and of the kind `3`; the number `1` at `unitTag`. -/
def gatherOf (t : ℕ) : Option PlusKey :=
  if entBase X ≤ t ∧ (t - entBase X) % 8 = 3 then
    some (gatherKey X (gatherOptDecode (Nat.unpair (Nat.unpair ((t - entBase X) / 8)).1).1)
      (gatherOptDecode (Nat.unpair (Nat.unpair ((t - entBase X) / 8)).1).2)
      (gatherOptDecode (Nat.unpair (Nat.unpair ((t - entBase X) / 8)).2).1)
      (gatherOptDecode (Nat.unpair (Nat.unpair ((t - entBase X) / 8)).2).2))
  else if t = unitTag X then some unitKey
  else none

theorem gatherOf_unit : gatherOf X (unitTag X) = some unitKey := by
  unfold gatherOf
  have h : ¬ (entBase X ≤ unitTag X ∧ (unitTag X - entBase X) % 8 = 3) := by unfold unitTag; omega
  rw [if_neg h, if_pos rfl]

theorem gatherOf_tag (oR₁ oL₁ oR₂ oL₂ : Option ℕ) :
    gatherOf X (entGatherTag X oR₁ oL₁ oR₂ oL₂) = some (gatherKey X oR₁ oL₁ oR₂ oL₂) := by
  have hk : entGatherTag X oR₁ oL₁ oR₂ oL₂ - entBase X =
      8 * Nat.pair (Nat.pair (gatherOptCode oR₁) (gatherOptCode oL₁)) (Nat.pair (gatherOptCode oR₂) (gatherOptCode oL₂)) + 3 := by
    unfold entGatherTag; omega
  have hd : (8 * Nat.pair (Nat.pair (gatherOptCode oR₁) (gatherOptCode oL₁)) (Nat.pair (gatherOptCode oR₂) (gatherOptCode oL₂)) + 3) / 8 =
      Nat.pair (Nat.pair (gatherOptCode oR₁) (gatherOptCode oL₁)) (Nat.pair (gatherOptCode oR₂) (gatherOptCode oL₂)) := by omega
  have hc : entBase X ≤ entGatherTag X oR₁ oL₁ oR₂ oL₂ ∧ (entGatherTag X oR₁ oL₁ oR₂ oL₂ - entBase X) % 8 = 3 :=
    ⟨by unfold entGatherTag; omega, by rw [hk]; omega⟩
  have h3 : (8 * Nat.pair (Nat.pair (gatherOptCode oR₁) (gatherOptCode oL₁)) (Nat.pair (gatherOptCode oR₂) (gatherOptCode oL₂)) + 3) % 8 = 3 :=
    by omega
  have hb : entBase X ≤ entGatherTag X oR₁ oL₁ oR₂ oL₂ := hc.1
  unfold gatherOf
  simp only [hb, hk, hd, h3, true_and, ↓reduceIte, Nat.unpair_pair, gatherOptDecode_gatherOptCode]

theorem gatherOf_entRecipe {t : ℕ} {key : PlusKey} (h : gatherOf X t = some key) : entRecipe X t = none := by
  unfold gatherOf at h
  split_ifs at h with hg hu
  swap
  · have hb : entBase X ≤ t := by rw [hu]; unfold unitTag; omega
    rw [entRecipe_eq X t hb]
    have hk : t - entBase X = 7 := by rw [hu]; unfold unitTag; omega
    simp [hk]
  rw [entRecipe_eq X t hg.1]
  have h0 : ¬ (t - entBase X) % 8 = 0 := by omega
  have h1 : ¬ (t - entBase X) % 8 = 1 := by omega
  have h2 : ¬ t - entBase X = 2 := by omega
  have h4 : ¬ (t - entBase X) % 8 = 4 := by omega
  have h5 : ¬ (t - entBase X) % 8 = 5 := by omega
  have h6 : ¬ t - entBase X = 6 := by omega
  simp only [h0, h1, h2, h4, h5, h6, ↓reduceIte]

/-- The optional vacua of a side. -/
def gatherOptVacua (s : Bool) : List (Option ℕ) := none :: ((𝕋).vacua s).map some

/-- **The keys of the gather maps**: every quadruple of optional vacua of the right, left, right and left side. -/
def gatherKeys : List PlusKey :=
  (gatherOptVacua X true).flatMap fun oR₁ => (gatherOptVacua X false).flatMap fun oL₁ =>
    (gatherOptVacua X true).flatMap fun oR₂ => (gatherOptVacua X false).map fun oL₂ => gatherKey X oR₁ oL₁ oR₂ oL₂

theorem gatherKey_mem {oR₁ oL₁ oR₂ oL₂ : Option ℕ} (h₁ : oR₁ ∈ gatherOptVacua X true) (h₂ : oL₁ ∈ gatherOptVacua X false)
    (h₃ : oR₂ ∈ gatherOptVacua X true) (h₄ : oL₂ ∈ gatherOptVacua X false) : gatherKey X oR₁ oL₁ oR₂ oL₂ ∈ gatherKeys X :=
  List.mem_flatMap.mpr ⟨_, h₁, List.mem_flatMap.mpr ⟨_, h₂, List.mem_flatMap.mpr ⟨_, h₃,
    List.mem_map.mpr ⟨_, h₄, rfl⟩⟩⟩⟩

/-- **The key of a recipe of the entrance**: the recipe over the word program of the fixed recipes. -/
abbrev entKey (e : Expr) : PlusKey := .recipe e (routeEnt X).fixedWords

/-- **The keys of the boxes of the entrance**: the boxes of the vertex states, the split boxes and the box of an
edge, each with its completed map. -/
def entKeys : List PlusKey :=
  ([false, true].flatMap fun s => (List.range ((routeEnt X).fieldCount s)).flatMap fun n =>
    [entKey X ((routeEnt X).vnode s n), entKey X (entMap ((routeEnt X).vnode s n))]) ++
  ([false, true].flatMap fun s => (List.range ((routeEnt X).N + 1)).flatMap fun j =>
    [entKey X ((routeEnt X).jn s j), entKey X (entMap ((routeEnt X).jn s j))]) ++
  [entKey X (routeEnt X).edge, entKey X (entMap (routeEnt X).edge)]

/-- **The keys of the listed readouts**: the decoder of every listed readout of a side on the string of its wire type
followed by the colour wire of the side, read from the colour wire to the string. -/
def readoutKey (s : Bool) (d : ℕ) : PlusKey :=
  .flip (B.label s d) (B.wl (B.block s d) ++ [colourAt X (routeTyping X) s false]) (B.wl (B.block s d)).length

/-- The keys of the listed readouts of both sides. -/
def readoutKeys : List PlusKey :=
  [false, true].flatMap fun s => (B.decs s).map (readoutKey X B s)

/-- **The further keys of the kit**: every wire type, in both orientations, transported past the dual current of every
bank, with the inverse; and the closures of the orthonormal charts of the vacua of the bank wires of both sides, with
their adjoints; the boxes of the entrance, the gather maps, the equality tensors of the colours with two legs, the unit
and the keys of the listed readouts. -/
def kitExtra : List PlusKey :=
  ((List.range B.nb).flatMap fun c => [false, true].flatMap fun o =>
    (V.banks false ++ V.banks true).flatMap fun b => [false, true].map fun inv =>
      transportKey X (flatLetter B.wl (c, o)) (wireCurrent X B b) inv) ++
  ([false, true].flatMap fun s => (V.banks s).flatMap fun b => [false, true].flatMap fun adj =>
    [closureKey X B V s b adj, closureKeyU X B V s b adj]) ++
  entKeys X ++ gatherKeys X ++
  ([.eqCap (colourAt X (routeTyping X) false false), .eqCap (colourAt X (routeTyping X) true false), unitKey] ++
    readoutKeys X B)

theorem transportKey_mem_kitExtra (c : ℕ) (hc : c < B.nb) (o : Bool) {w : ℕ}
    (hw : w ∈ V.banks false ++ V.banks true) (inv : Bool) :
    transportKey X (flatLetter B.wl (c, o)) (wireCurrent X B w) inv ∈ kitExtra X B V := by
  unfold kitExtra
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, List.mem_flatMap.mpr ⟨o, ?_,
      List.mem_flatMap.mpr ⟨w, hw, ?_⟩⟩⟩))))
  · cases o <;> simp
  · cases inv <;> simp

theorem closureKey_mem_kitExtra (s : Bool) {b : ℕ} (hb : b ∈ V.banks s) (adj : Bool) :
    closureKey X B V s b adj ∈ kitExtra X B V := by
  unfold kitExtra
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨s, ?_, List.mem_flatMap.mpr ⟨b, hb, ?_⟩⟩))))
  · cases s <;> simp
  · cases adj <;> simp

theorem closureKeyU_mem_kitExtra (s : Bool) {b : ℕ} (hb : b ∈ V.banks s) (adj : Bool) :
    closureKeyU X B V s b adj ∈ kitExtra X B V := by
  unfold kitExtra
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨s, ?_, List.mem_flatMap.mpr ⟨b, hb, ?_⟩⟩))))
  · cases s <;> simp
  · cases adj <;> simp

/-- **The data of the expansion at the kit**: `plusDataAt` at the typing of the route, with the transports of the
kit. -/
abbrev plusDataKit : PlusData := plusDataAt X (routeTyping X) (kitExtra X B V)

/-- The colour wire of a side: the strand of the side. -/
abbrev kitColour (s : Bool) : Letter := colourAt X (routeTyping X) s false

/-- **The letters of a spelled wire type are old letters of the table.** -/
theorem flatLetter_old (a b : Letter) (hb : b ∈ flatLetter B.wl a) : b.1 ∈ (𝕋).oldLetters := by
  obtain ⟨c, o⟩ := a
  cases o
  · exact B.old c b (by simpa [flatLetter] using hb)
  · simp only [flatLetter, ↓reduceIte, WordNode.dualWord, List.mem_map, List.mem_reverse] at hb
    obtain ⟨⟨b₁, b₂⟩, hb, rfl⟩ := hb
    exact B.old c (b₁, b₂) hb

/-- **The local tensors and crossings of the expansion at the kit** (Section 14.10, 'The expansion of the closed
diagram'). -/
def plusCatalogue : PlusCatalogue (plusDataKit X B V) where
  wl := flatLetter B.wl
  wl_dual a := flatLetter_dual B.wl a
  flat := flatD B.wl
  flatAddr := flatAddrD B.wl
  flat_word ws i _ := word_flatD B.wl ws i
  flatAddr_lt ws i h := flatAddrD_lt_flatD B.wl ws h
  letters := nameLetters (κR).names
  letters_dual a ha := mem_nameLetters.mpr (mem_nameLetters.mp ha : a.1 ∈ (κR).names)
  wl_listed a b hb := mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ (flatLetter_old X B a b hb))
  colour := kitColour X
  fixed t u v := match gatherOf X t with
    | some key => keyAt X (routeTyping X) (kitExtra X B V) key (flatWord B.wl u) (flatWord B.wl v)
    | none => match entRecipe X t with
      | some e => keyAt X (routeTyping X) (kitExtra X B V) (entKey X e) (flatWord B.wl u) (flatWord B.wl v)
      | none => oldAt X (routeTyping X) (kitExtra X B V) (.occ t (flatWord B.wl u) (flatWord B.wl v))
          (flatWord B.wl u) (flatWord B.wl v)
  fixed_words t u v k h := by
    revert h
    cases gatherOf X t with
    | some key => exact fun h => keyAt_words X (routeTyping X) (kitExtra X B V) h
    | none =>
      cases entRecipe X t with
      | some e => exact fun h => keyAt_words X (routeTyping X) (kitExtra X B V) h
      | none => exact fun h => oldAt_words X (routeTyping X) (kitExtra X B V) h
  readout s d := keyAt X (routeTyping X) (kitExtra X B V) (readoutKey X B s d)
    [kitColour X s] (flatLetter B.wl (B.block s d, false))
  readoutWire s d := (B.block s d, false)
  readout_words s d k h := keyAt_words X (routeTyping X) (kitExtra X B V) h
  past W w inv u v := keyAt X (routeTyping X) (kitExtra X B V)
    (transportKey X (flatWord B.wl W) (wireCurrent X B w) inv) (flatWord B.wl u) (flatWord B.wl v)
  past_words W w inv u v k h := keyAt_words X (routeTyping X) (kitExtra X B V) h
  inclusion s w := if w.1 ∈ V.banks s then keyAt X (routeTyping X) (kitExtra X B V)
    (if w.2 then closureKeyU X B V s w.1 false else closureKey X B V s w.1 false)
    (flatLetter B.wl w) [colourAt X (routeTyping X) s true, kitColour X s] else none
  inclusion_words s w k h := by
    by_cases hb : w.1 ∈ V.banks s
    · simp only [hb, ↓reduceIte] at h
      exact keyAt_words X (routeTyping X) (kitExtra X B V) h
    · simp only [hb, ↓reduceIte, reduceCtorEq] at h
  inclusionAdj s w := if w.1 ∈ V.banks s then keyAt X (routeTyping X) (kitExtra X B V)
    (if w.2 then closureKeyU X B V s w.1 true else closureKey X B V s w.1 true)
    [colourAt X (routeTyping X) s true, kitColour X s] (flatLetter B.wl w) else none
  inclusionAdj_words s w k h := by
    by_cases hb : w.1 ∈ V.banks s
    · simp only [hb, ↓reduceIte] at h
      exact keyAt_words X (routeTyping X) (kitExtra X B V) h
    · simp only [hb, ↓reduceIte, reduceCtorEq] at h
  eqOne s := oldAt X (routeTyping X) (kitExtra X B V) (.one (kitColour X s)) [] [kitColour X s]
  eqOne_words s k h := oldAt_words X (routeTyping X) (kitExtra X B V) h
  eqTwo s := keyAt X (routeTyping X) (kitExtra X B V) (.eqCap (kitColour X s))
    [colourAt X (routeTyping X) s true, kitColour X s] []
  eqTwo_words s k h := keyAt_words X (routeTyping X) (kitExtra X B V) h
  eqDup s := oldAt X (routeTyping X) (kitExtra X B V) (.dup (kitColour X s) (kitColour X s)) [kitColour X s]
    [kitColour X s, kitColour X s]
  eqDup_words s k h := oldAt_words X (routeTyping X) (kitExtra X B V) h
  side m := decide (m.1 ∈ V.banks true)
  trLabel := plusTrLabel X (routeTyping X)
  oldNames := (𝕋).oldLetters
  crossLabel := plusCrossLabel X (routeTyping X)
  cross_some s Y hY := plusX_cross_some X (routeTyping X) (kitExtra X B V) s Y hY
  bank M := M ∈ (routeLetters X).bankLetterList
  bank_dec M := inferInstanceAs (Decidable (M ∈ (routeLetters X).bankLetterList))
  trW := trW (routeTr κR)
  transLabel := plusTransLabel X (routeTyping X)
  trans_some Y M hY hM := plusX_transLabel_some X (routeTyping X) (kitExtra X B V) Y M hY hM
  colour_mem s := by
    obtain ⟨hL, hR, -⟩ := routeNames_phys X (routeTyping X)
    have h : ((𝕋).L.strand s) ∈ (κR).names := by cases s <;> assumption
    exact ⟨mem_nameLetters.mpr h, mem_nameLetters.mpr h⟩
  cup_some _ _ := rfl
  cap_some _ _ := rfl

/-- **The equality tensor of the colour of a side with one leg is in the catalogue.** -/
theorem plusCatalogue_eqOne_isSome (s : Bool) : ((plusCatalogue X B V).eqOne s).isSome := by
  have hmem : CouponKey.one (kitColour X s) ∈ (κR).keys (T := 𝕋) :=
    mem_keys_one (κR) (by cases s <;> simp [routeKeyData, routeKeyData₀, RouteKeyData.withDecoders,
      RouteKeyData.withClosures, kitColour, colourAt, colourLetter] <;>
      first | exact Or.inl rfl | exact Or.inr rfl)
  show (oldAt X (routeTyping X) (kitExtra X B V) _ _ _).isSome
  unfold oldAt
  rw [dite_eq_left_of_eq_true (eq_true ⟨hmem, rfl⟩)]
  rfl

/-- **The equality tensor of the colour of a side with three legs is in the catalogue.** -/
theorem plusCatalogue_eqDup_isSome (s : Bool) : ((plusCatalogue X B V).eqDup s).isSome := by
  have ha : kitColour X s ∈ (κR).railLetters := by
    cases s <;> simp [routeKeyData, routeKeyData₀, RouteKeyData.withDecoders, RouteKeyData.withClosures, kitColour,
      colourAt, colourLetter] <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hmem : CouponKey.dup (kitColour X s) (kitColour X s) ∈ (κR).keys (T := 𝕋) := mem_keys_dup (κR) ha ha rfl
  show (oldAt X (routeTyping X) (kitExtra X B V) _ _ _).isSome
  unfold oldAt
  rw [dite_eq_left_of_eq_true (eq_true ⟨hmem, rfl⟩)]
  rfl

set_option maxHeartbeats 1600000 in
/-- **The inclusion of every bank wire of a side is in the catalogue.** -/
theorem plusCatalogue_inclusion_isSome (s : Bool) {b : ℕ} (hb : b ∈ V.banks s) :
    ((plusCatalogue X B V).inclusion s (b, false)).isSome := by
  have hk := extra_mem_plusKeys (routeTable X (routeTyping X)) (κR) (kitExtra X B V)
    (closureKey_mem_kitExtra X B V s hb false)
  show (if b ∈ V.banks s then keyAt X (routeTyping X) (kitExtra X B V)
    (if false then closureKeyU X B V s b false else closureKey X B V s b false)
    (flatLetter B.wl (b, false)) [colourAt X (routeTyping X) s true, kitColour X s] else none).isSome = true
  simp only [hb, ↓reduceIte]
  exact keyAt_isSome X (routeTyping X) (kitExtra X B V) hk rfl

set_option maxHeartbeats 1600000 in
/-- **The adjoint of the inclusion of every bank wire of a side is in the catalogue.** -/
theorem plusCatalogue_inclusionAdj_isSome (s : Bool) {b : ℕ} (hb : b ∈ V.banks s) :
    ((plusCatalogue X B V).inclusionAdj s (b, false)).isSome := by
  have hk := extra_mem_plusKeys (routeTable X (routeTyping X)) (κR) (kitExtra X B V)
    (closureKey_mem_kitExtra X B V s hb true)
  show (if b ∈ V.banks s then keyAt X (routeTyping X) (kitExtra X B V)
    (if false then closureKeyU X B V s b true else closureKey X B V s b true)
    [colourAt X (routeTyping X) s true, kitColour X s] (flatLetter B.wl (b, false)) else none).isSome = true
  simp only [hb, ↓reduceIte]
  exact keyAt_isSome X (routeTyping X) (kitExtra X B V) hk rfl

set_option maxHeartbeats 1600000 in
/-- **The inclusion of every bank wire of a side at its undualled current is in the catalogue.** -/
theorem plusCatalogue_inclusionU_isSome (s : Bool) {b : ℕ} (hb : b ∈ V.banks s) :
    ((plusCatalogue X B V).inclusion s (b, true)).isSome := by
  have hk := extra_mem_plusKeys (routeTable X (routeTyping X)) (κR) (kitExtra X B V)
    (closureKeyU_mem_kitExtra X B V s hb false)
  show (if b ∈ V.banks s then keyAt X (routeTyping X) (kitExtra X B V)
    (if true then closureKeyU X B V s b false else closureKey X B V s b false)
    (flatLetter B.wl (b, true)) [colourAt X (routeTyping X) s true, kitColour X s] else none).isSome = true
  simp only [hb, ↓reduceIte]
  exact keyAt_isSome X (routeTyping X) (kitExtra X B V) hk rfl

set_option maxHeartbeats 1600000 in
/-- **The adjoint of the inclusion of every bank wire of a side at its undualled current is in the catalogue.** -/
theorem plusCatalogue_inclusionAdjU_isSome (s : Bool) {b : ℕ} (hb : b ∈ V.banks s) :
    ((plusCatalogue X B V).inclusionAdj s (b, true)).isSome := by
  have hk := extra_mem_plusKeys (routeTable X (routeTyping X)) (κR) (kitExtra X B V)
    (closureKeyU_mem_kitExtra X B V s hb true)
  show (if b ∈ V.banks s then keyAt X (routeTyping X) (kitExtra X B V)
    (if true then closureKeyU X B V s b true else closureKey X B V s b true)
    [colourAt X (routeTyping X) s true, kitColour X s] (flatLetter B.wl (b, true)) else none).isSome = true
  simp only [hb, ↓reduceIte]
  exact keyAt_isSome X (routeTyping X) (kitExtra X B V) hk rfl

/-- **An inclusion in the catalogue is that of a bank wire of its side.** -/
theorem plusCatalogue_inclusion_bank {s : Bool} {w : Letter} (h : ((plusCatalogue X B V).inclusion s w).isSome) :
    w.1 ∈ V.banks s := by
  by_contra hw
  have e : (plusCatalogue X B V).inclusion s w = none := by
    show (if w.1 ∈ V.banks s then _ else none) = none
    simp only [hw, ↓reduceIte]
  rw [e] at h
  exact absurd h (by simp)

/-- **An adjoint of an inclusion in the catalogue is that of a bank wire of its side.** -/
theorem plusCatalogue_inclusionAdj_bank {s : Bool} {w : Letter}
    (h : ((plusCatalogue X B V).inclusionAdj s w).isSome) : w.1 ∈ V.banks s := by
  by_contra hw
  have e : (plusCatalogue X B V).inclusionAdj s w = none := by
    show (if w.1 ∈ V.banks s then _ else none) = none
    simp only [hw, ↓reduceIte]
  rw [e] at h
  exact absurd h (by simp)

/-- **The inclusion of a bank wire at its side is in the catalogue.** -/
theorem plusCatalogue_inclusion_side_isSome {b : ℕ} (hb : b ∈ V.banks false ++ V.banks true) :
    ((plusCatalogue X B V).inclusion ((plusCatalogue X B V).side (b, false)) (b, false)).isSome := by
  by_cases h : b ∈ V.banks true
  · have hs : (plusCatalogue X B V).side (b, false) = true := decide_eq_true h
    rw [hs]
    exact plusCatalogue_inclusion_isSome X B V true h
  · have hs : (plusCatalogue X B V).side (b, false) = false := decide_eq_false h
    rw [hs]
    exact plusCatalogue_inclusion_isSome X B V false ((List.mem_append.mp hb).resolve_right h)

/-- **The adjoint of the inclusion of a bank wire of a side is in the catalogue at that side.** -/
theorem plusCatalogue_inclusionAdj_side_isSome {b b' : ℕ} (_hb : b ∈ V.banks false ++ V.banks true)
    (hb' : b' ∈ V.banks ((plusCatalogue X B V).side (b, false))) :
    ((plusCatalogue X B V).inclusionAdj ((plusCatalogue X B V).side (b, false)) (b', false)).isSome :=
  plusCatalogue_inclusionAdj_isSome X B V _ hb'

set_option maxHeartbeats 1600000 in
/-- **The map `β` of a single wire type past the bank wire of a vacuum is in the catalogue**: from the wire type
followed by the bank wire, `W (b, false)`, to the bank wire `b'` of the transported current followed by `W`
(`inv = false`), or back (`inv = true`). -/
theorem plusCatalogue_past_isSome (c : ℕ) (hc : c < B.nb) (o : Bool) {w b' : ℕ}
    (hw : w ∈ V.banks false ++ V.banks true) {M : ℕ} (hM : B.wl w = [(M, true)])
    (hb' : B.wl b' = [(trW (routeTr κR) (flatLetter B.wl (c, o)) M, true)]) (inv : Bool) :
    ((plusCatalogue X B V).past [(c, o)] w inv
      (if inv then [(b', false), (c, o)] else [(c, o), (w, false)])
      (if inv then [(c, o), (w, false)] else [(b', false), (c, o)])).isSome := by
  have hk := extra_mem_plusKeys (routeTable X (routeTyping X)) (κR) (kitExtra X B V)
    (transportKey_mem_kitExtra X B V c hc o hw inv)
  have hflat : flatWord B.wl [(c, o)] = flatLetter B.wl (c, o) := List.append_nil _
  have hcur : wireCurrent X B w = M := by simp [wireCurrent, hM]
  show (keyAt X (routeTyping X) (kitExtra X B V) (transportKey X (flatWord B.wl [(c, o)]) (wireCurrent X B w) inv)
    (flatWord B.wl (if inv then [(b', false), (c, o)] else [(c, o), (w, false)]))
    (flatWord B.wl (if inv then [(c, o), (w, false)] else [(b', false), (c, o)]))).isSome
  rw [hflat]
  refine keyAt_isSome X (routeTyping X) (kitExtra X B V) hk ?_
  rw [hcur]
  cases inv
  · show ((flatLetter B.wl (c, o) ++ [(M, true)]), _) = _
    simp [flatWord, flatLetter, hM, hb']
  · show (_, (flatLetter B.wl (c, o) ++ [(M, true)])) = _
    simp [flatWord, flatLetter, hM, hb']

theorem readoutKey_mem_kitExtra (s : Bool) {d : ℕ} (hd : d ∈ B.decs s) : readoutKey X B s d ∈ kitExtra X B V := by
  unfold kitExtra
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, ?_, List.mem_map.mpr ⟨d, hd, rfl⟩⟩))
  cases s <;> simp

set_option maxHeartbeats 1600000 in
/-- **Every listed readout of a side is in the catalogue.** -/
theorem plusCatalogue_readout_isSome (s : Bool) {d : ℕ} (hd : d ∈ B.decs s) :
    ((plusCatalogue X B V).readout s d).isSome := by
  have hk := extra_mem_plusKeys (routeTable X (routeTyping X)) (κR) (kitExtra X B V) (readoutKey_mem_kitExtra X B V s hd)
  show (keyAt X (routeTyping X) (kitExtra X B V) (readoutKey X B s d)
    [kitColour X s] (flatLetter B.wl (B.block s d, false))).isSome
  refine keyAt_isSome X (routeTyping X) (kitExtra X B V) hk ?_
  simp only [readoutKey, plusWords, List.take_left', List.drop_left', flatLetter, Bool.false_eq_true, ↓reduceIte]

/-- **The letters of the wire types have the dimensions of the letters of the table.** -/
theorem plusKit_fits (c : ℕ) (a : Letter) (ha : a ∈ B.wl c) :
    (plusDataKit X B V).R.letterDim ((plusDataKit X B V).X.letterOf a) = (routeLetters X).dim a.1 := by
  have hold : a.1 ∈ (𝕋).oldLetters := B.old c a ha
  rw [show (plusDataKit X B V).R.letterDim ((plusDataKit X B V).X.letterOf a) = (𝕋).alphabet.dim a.1 from
    plus_letterDim_lo X (routeTyping X) (kitExtra X B V) (routeNames_old X (routeTyping X) _ hold)]
  rw [← routeName_dim_key X (routeTyping X) hold, (routeLetters X).index_keyOf hold]

/-- **A letter and its dual have the same dimension.** -/
theorem plusKit_flip (a : Letter) :
    (plusDataKit X B V).R.letterDim ((plusDataKit X B V).X.letterOf (a.1, !a.2)) =
      (plusDataKit X B V).R.letterDim ((plusDataKit X B V).X.letterOf a) :=
  plus_letterDim_flip X (routeTyping X) (kitExtra X B V) a

/-- **The colour letters have `q` coordinates.** -/
theorem plusKit_colour (s c : Bool) :
    (plusDataKit X B V).R.letterDim ((plusDataKit X B V).X.letterOf (colourAt X (routeTyping X) s c)) = (𝕋).q :=
  plus_letterDim_colour X (routeTyping X) (kitExtra X B V) s c

theorem plusCatalogue_fixed_eq (t : ℕ) (u v : Word) : (plusCatalogue X B V).fixed t u v =
    match gatherOf X t with
    | some key => keyAt X (routeTyping X) (kitExtra X B V) key (flatWord B.wl u) (flatWord B.wl v)
    | none => match entRecipe X t with
      | some e => keyAt X (routeTyping X) (kitExtra X B V) (entKey X e) (flatWord B.wl u) (flatWord B.wl v)
      | none => oldAt X (routeTyping X) (kitExtra X B V) (.occ t (flatWord B.wl u) (flatWord B.wl v))
          (flatWord B.wl u) (flatWord B.wl v) := rfl

theorem entKey_mem_kitExtra {e : Expr} (h : entKey X e ∈ entKeys X) : entKey X e ∈ kitExtra X B V :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem unitKey_mem_kitExtra : unitKey ∈ kitExtra X B V := by
  unfold kitExtra
  exact List.mem_append_right _ (List.mem_append_left _ (by simp))

theorem gatherKey_mem_kitExtra {key : PlusKey} (h : key ∈ gatherKeys X) : key ∈ kitExtra X B V :=
  List.mem_append_left _ (List.mem_append_right _ h)

theorem eqCap_mem_kitExtra (s : Bool) : PlusKey.eqCap (kitColour X s) ∈ kitExtra X B V := by
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  cases s
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ List.mem_cons_self

set_option maxHeartbeats 1600000 in
/-- **The equality tensor of the colour of a side with two legs is in the catalogue.** -/
theorem plusCatalogue_eqTwo_isSome (s : Bool) : ((plusCatalogue X B V).eqTwo s).isSome := by
  show (keyAt X (routeTyping X) (kitExtra X B V) (.eqCap (kitColour X s))
    [colourAt X (routeTyping X) s true, kitColour X s] []).isSome
  exact keyAt_isSome X (routeTyping X) (kitExtra X B V) (extra_mem_plusKeys _ _ _ (eqCap_mem_kitExtra X B V s)) rfl

theorem gatherOf_none_of_entRecipe {t : ℕ} {e : Expr} (he : entRecipe X t = some e) : gatherOf X t = none := by
  cases hg : gatherOf X t with
  | none => rfl
  | some key => rw [gatherOf_entRecipe X hg] at he; cases he

/-- **A gather map is in the catalogue at its own words.** -/
theorem plusCatalogue_fixed_gather_isSome (oR₁ oL₁ oR₂ oL₂ : Option ℕ) (h₁ : oR₁ ∈ gatherOptVacua X true)
    (h₂ : oL₁ ∈ gatherOptVacua X false) (h₃ : oR₂ ∈ gatherOptVacua X true) (h₄ : oL₂ ∈ gatherOptVacua X false) (u v : Word)
    (hw : ((gatherExpr X oR₁ oL₁ oR₂ oL₂).src (gatherWords X), (gatherExpr X oR₁ oL₁ oR₂ oL₂).tgt (gatherWords X)) =
      (flatWord B.wl u, flatWord B.wl v)) :
    ((plusCatalogue X B V).fixed (entGatherTag X oR₁ oL₁ oR₂ oL₂) u v).isSome := by
  rw [plusCatalogue_fixed_eq, gatherOf_tag]
  exact keyAt_isSome X (routeTyping X) (kitExtra X B V)
    (extra_mem_plusKeys _ _ _ (gatherKey_mem_kitExtra X B V (gatherKey_mem X h₁ h₂ h₃ h₄))) hw


/-- **A box of the entrance, or its completed map, is in the catalogue at its own words.** -/
theorem plusCatalogue_fixed_ent_isSome {t : ℕ} {e : Expr} (he : entRecipe X t = some e)
    (hmem : entKey X e ∈ entKeys X) (u v : Word)
    (hw : (e.src (routeEnt X).fixedWords, e.tgt (routeEnt X).fixedWords) = (flatWord B.wl u, flatWord B.wl v)) :
    ((plusCatalogue X B V).fixed t u v).isSome := by
  rw [plusCatalogue_fixed_eq, gatherOf_none_of_entRecipe X he]
  simp only [he]
  exact keyAt_isSome X (routeTyping X) (kitExtra X B V)
    (extra_mem_plusKeys _ _ _ (entKey_mem_kitExtra X B V hmem)) hw

theorem vbox_mem_entKeys (s : Bool) {n : ℕ} (hn : n < (routeEnt X).fieldCount s) :
    entKey X ((routeEnt X).vnode s n) ∈ entKeys X ∧ entKey X (entMap ((routeEnt X).vnode s n)) ∈ entKeys X := by
  unfold entKeys
  constructor <;>
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, by cases s <;> simp,
    List.mem_flatMap.mpr ⟨n, List.mem_range.mpr hn, by simp⟩⟩))

theorem split_mem_entKeys (s : Bool) {j : ℕ} (hj : j ≤ (routeEnt X).N) :
    entKey X ((routeEnt X).jn s j) ∈ entKeys X ∧ entKey X (entMap ((routeEnt X).jn s j)) ∈ entKeys X := by
  unfold entKeys
  constructor <;>
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, by cases s <;> simp,
    List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), by simp⟩⟩))

theorem edge_mem_entKeys :
    entKey X (routeEnt X).edge ∈ entKeys X ∧ entKey X (entMap (routeEnt X).edge) ∈ entKeys X := by
  unfold entKeys
  exact ⟨List.mem_append_right _ (by simp), List.mem_append_right _ (by simp)⟩

end Kit

end SymPlGH.Paper.Section14Record
