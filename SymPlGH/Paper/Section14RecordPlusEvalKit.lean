module

public import SymPlGH.Paper.Section14RecordPlusDatumCatalogue
public import SymPlGH.Paper.Section14RecordDetachedSpec
public import SymPlGH.Paper.Section14RecordPlusEval
public import SymPlGH.Paper.Section14RecordPlusEvalTable
public import SymPlGH.Paper.Section14RecordPlusWords
public import SymPlGH.Even.Direct.LetterFitRoute
public import SymPlGH.Even.Direct.Route.RouteMoveTable
public import SymPlGH.Paper.Section14RecordPlusEvalTreeProgram

@[expose] public section

attribute [local simp] Function.swap

/-!
# The island table and the data of the evaluation of `D⁺` at the kit (Section 14.10)

At the kit the island cores of the evaluation of `D⁺` are read by the island table (`kitIslandTable`):

* the closure of the chart of the vacuum of a bank wire `b` of a side, at its label (`kitCloseLabel`), from the string
  of the bank wire to the two legs `[Aᵛ, A]` of the colour wire, is the closure coupon of the kit (`kitCloseTable`), the
  coupon of the inclusion of the bank wire;
* the unit and the split of the enlarged COPY, the enlarged strips and the enlarged leaves are the entries of the table
  of the route at their labels (`kitCoreTable`), as expressions of `D⁺` (`plusIslandOf`).

The data of the evaluation (`kitEvalData`) read a detached tree with its strings by reference (`detachedP`), a letter
at its leaf, the bank wire at the leaf of its letter, the labels of the island core coupons of the route, a listed
readout by the decoder coupon of the route at its label (`kitDec`), and the label and the string of a listed readout
by its number. The evaluation expansion at the kit is `kitEvalX`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- **The coupon expression of a coupon at two words**: the coupon read between the words, when they are its words. -/
def plusCouponAt (k : Option (Fin (plusRD X R ex).signature.coupons)) (u v : Word) :
    Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))) :=
  k.bind fun k =>
    if h : (plusRD X R ex).signature.input k = u.map (plusLo X R ex) ∧
        (plusRD X R ex).signature.output k = v.map (plusLo X R ex) then
      some (castTarget h.2 (castSource h.1 (SymPlGH.Evaluation.Odd.Record.Expr.coupon k)))
    else none

theorem plusCouponAt_keyAt {key : PlusKey} {u v : Word} {k : Fin (plusRD X R ex).signature.coupons}
    (h : keyAt X R ex key u v = some k) :
    plusCouponAt X R ex (keyAt X R ex key u v) u v =
      some (castTarget (keyAt_words X R ex h).2 (castSource (keyAt_words X R ex h).1
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) := by
  rw [h]
  simp only [plusCouponAt, Option.bind_some, dif_pos (keyAt_words X R ex h)]

theorem plusCouponAt_eq_some {k : Option (Fin (plusRD X R ex).signature.coupons)} {u v : Word}
    {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : plusCouponAt X R ex k u v = some e) :
    ∃ (k' : Fin (plusRD X R ex).signature.coupons) (h : (plusRD X R ex).signature.input k' = u.map (plusLo X R ex) ∧
        (plusRD X R ex).signature.output k' = v.map (plusLo X R ex)),
      k = some k' ∧ e = castTarget h.2 (castSource h.1 (SymPlGH.Evaluation.Odd.Record.Expr.coupon k')) := by
  cases k with
  | none => simp [plusCouponAt] at he
  | some k' =>
      simp only [plusCouponAt, Option.bind_some] at he
      split_ifs at he with h
      exact ⟨k', h, rfl, (Option.some.inj he).symm⟩

end Route

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

local notation "𝕋" => routeTable X (routeTyping X)
local notation "κR" => routeKeyData X (routeTyping X)
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-! ## The closures of the charts of the banks -/

/-- **The label of the closure of the chart of the vacuum of a bank wire** of a side: the island label of the closure
of the chart of the island completion of the side at the vacuum of the wire. -/
def kitCloseLabel (s : Bool) (b : ℕ) : ℕ :=
  (𝕋).islandLabel (.cl ((𝕋).L.strand s) 0 ((routeIslands X s).chart (V.vacOf b)))

theorem closureKey_eq (s : Bool) (b : ℕ) (adj : Bool) :
    closureKey X B V s b adj = .tab (kitCloseLabel X B V s b) (B.wl b)
      [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] adj := rfl

theorem closureKeyU_eq (s : Bool) (b : ℕ) (adj : Bool) :
    closureKeyU X B V s b adj = .retype (kitCloseLabel X B V s b) (B.wl b)
      [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] (WordNode.dualWord (B.wl b))
      [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] adj := rfl

/-- The closure keys of the banks of both sides at their labels, the closure and the closure at the undualled string. -/
def kitCloseKeys : List (ℕ × PlusKey) :=
  [false, true].flatMap fun s => (V.banks s).flatMap fun b =>
    [(kitCloseLabel X B V s b, closureKey X B V s b false), (kitCloseLabel X B V s b, closureKeyU X B V s b false)]

/-- **The closure entries of the island table**: at the label of the closure of a bank wire, the first closure key of
the label with the two words, as its coupon. -/
def kitCloseTable (l : ℕ) (u v : Word) :
    Option (OExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature
      (u.map (plusLo X (routeTyping X) (kitExtra X B V))) (v.map (plusLo X (routeTyping X) (kitExtra X B V)))) :=
  (kitCloseKeys X B V).findSome? fun p =>
    if p.1 = l then plusCouponAt X (routeTyping X) (kitExtra X B V) (keyAt X (routeTyping X) (kitExtra X B V) p.2 u v) u v
    else none

/-! ## The core coupons of the route -/

/-- **The core entries of the island table, in the route**: at the label of a unit, a split, a strip or a leaf of the
island cores, the entry of the table of the route; nothing at a closure label and at any other label. -/
def kitCoreTable (l : ℕ) (u v : Word) :
    Option (OExpr ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signature (u.map (routeDatumAt X (routeTyping X)).lo)
      (v.map (routeDatumAt X (routeTyping X)).lo)) :=
  match routeCoreOf (𝕋) (𝕋).islandLabel l with
  | some (.cl _ _) => none
  | some _ => (routeTableSide X).table l u v
  | none => none

/-- **The island table at the kit**: the closure entries of the banks, then the core entries of the route as
expressions of `D⁺`. -/
def kitIslandTable (l : ℕ) (u v : Word) :
    Option (OExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature
      (u.map (plusLo X (routeTyping X) (kitExtra X B V))) (v.map (plusLo X (routeTyping X) (kitExtra X B V)))) :=
  (kitCloseTable X B V l u v).orElse fun _ => plusIslandOf X (routeTyping X) (kitExtra X B V) (kitCoreTable X) l u v

/-- **The evaluation expansion of `D⁺` at the kit**: the letters, cups and caps of the expansion of `D⁺`, the table of
`D⁺` at the transport label and the island table elsewhere. -/
abbrev kitEvalX : CompressedExpansion (plusRD X (routeTyping X) (kitExtra X B V)).signature :=
  plusEvalX X (routeTyping X) (kitExtra X B V) (kitIslandTable X B V)

/-! ## The decoders of the listed readouts -/

/-- The key of the route of a decoder label: the first occurrence of the label from the empty word. -/
def kitDecKey (l : ℕ) : Option CouponKey :=
  ((κR).keys (T := 𝕋)).find? fun k => match k with
    | .occ l' u _ => decide (l' = l ∧ u = [])
    | _ => false

/-- **The decoder coupon of a label**: the coupon of `D⁺` of the key of the route of the label, at its words. -/
def kitDec (l : ℕ) : Option (Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons) :=
  (kitDecKey X l).bind fun k => oldAt X (routeTyping X) (kitExtra X B V) k ((κR).words (T := 𝕋) k).1
    ((κR).words (T := 𝕋) k).2

/-! ## The data of the evaluation -/

/-- **The data of the evaluation of `D⁺` at the kit**: a detached tree with its strings by reference, a letter at its
leaf, the bank wire at the leaf of the letter of its string, the labels of the closures of the charts of the banks and
of the unit, the split, the strips and the leaves of the island cores of the route, the decoder coupon of the route of
a listed readout, and the label and the string of the block of a listed readout. -/
def kitEvalData : EvalData (P := plusDataKit X B V) where
  gt _ t ws := (plusCatalogue X B V).detachedP ws t
  leafP ws a := ((plusCatalogue X B V).leafAddr ws a, false)
  bankP ws b := ((plusCatalogue X B V).leafAddr ws ((B.wl b).headD (0, false)), false)
  labCl s b := kitCloseLabel X B V s b
  labCu s := coreLabel (𝕋) (𝕋).islandLabel (.cu s)
  labDp s := coreLabel (𝕋) (𝕋).islandLabel (.dp s)
  labSl s := coreLabel (𝕋) (𝕋).islandLabel (.sl s)
  labDl s := coreLabel (𝕋) (𝕋).islandLabel (.dl s)
  decs _ l := kitDec X B V l
  decL s k := B.label s k
  decZ s k := B.wl (B.block s k)

/-! ## Facts of the data -/

/-- **The bank port reads the string of the bank wire** (a bank wire has one letter): its word in the program of the
expansion is `Cat.wl (b, false)`. -/
theorem kitEvalData_bankP_word (ws : WordProgram) {s : Bool} {b : ℕ} (hb : b ∈ V.banks s) :
    portWordAt ((plusCatalogue X B V).plusProgram ws) ((kitEvalData X B V).bankP ws b) =
      (plusCatalogue X B V).wl (b, false) := by
  have hw := V.bankWord s b hb
  have hmem : ((routeExtraction X).vacLetter (V.vacOf b), true) ∈ (plusCatalogue X B V).letters :=
    (plusCatalogue X B V).wl_listed (b, false) _ (by simp [plusCatalogue, flatLetter, hw])
  show portWordAt _ (((plusCatalogue X B V).leafAddr ws ((B.wl b).headD (0, false))), false) = flatLetter B.wl (b, false)
  simp only [portWordAt, flatLetter, hw, List.headD_cons, (plusCatalogue X B V).word_leafAddr ws _ hmem]

/-- **The leaf port of a letter reads the letter.** -/
theorem kitEvalData_leafP_word (ws : WordProgram) {a : Letter} (ha : a ∈ (plusCatalogue X B V).letters) :
    portWordAt ((plusCatalogue X B V).plusProgram ws) ((kitEvalData X B V).leafP ws a) = [a] := by
  show portWordAt _ ((plusCatalogue X B V).leafAddr ws a, false) = [a]
  simp [portWordAt, (plusCatalogue X B V).word_leafAddr ws a ha]

/-- **The closure entry of a bank wire is the coupon of its closure key**, at the label of the closure and the words
of the key. -/
theorem kitIslandTable_closure {l : ℕ} {u v : Word}
    {e : OExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature
      (u.map (plusLo X (routeTyping X) (kitExtra X B V))) (v.map (plusLo X (routeTyping X) (kitExtra X B V)))}
    (he : kitCloseTable X B V l u v = some e) :
    kitIslandTable X B V l u v = some e ∧
      ∃ p ∈ kitCloseKeys X B V, p.1 = l ∧
        plusCouponAt X (routeTyping X) (kitExtra X B V) (keyAt X (routeTyping X) (kitExtra X B V) p.2 u v) u v =
          some e := by
  refine ⟨by simp [kitIslandTable, he], ?_⟩
  obtain ⟨p, hp, hpe⟩ := List.exists_of_findSome?_eq_some he
  refine ⟨p, hp, ?_⟩
  split_ifs at hpe with h
  exact ⟨h, hpe⟩

/-- **Off the closure entries the island table is the core table of the route.** -/
theorem kitIslandTable_core {l : ℕ} {u v : Word} (he : kitCloseTable X B V l u v = none) :
    kitIslandTable X B V l u v = plusIslandOf X (routeTyping X) (kitExtra X B V) (kitCoreTable X) l u v := by
  simp [kitIslandTable, he]

/-- **The core table at a label of a unit, a split, a strip or a leaf is the table of the route.** -/
theorem kitCoreTable_of_core {l : ℕ} {k : CoreKind} (hk : routeCoreOf (𝕋) (𝕋).islandLabel l = some k)
    (hcl : ∀ s ch, k ≠ .cl s ch) (u v : Word) :
    kitCoreTable X l u v = (routeTableSide X).table l u v := by
  unfold kitCoreTable
  rw [hk]
  cases k with
  | cl s ch => exact absurd rfl (hcl s ch)
  | _ => rfl

/-- **The core table vanishes off the labels of the units, the splits, the strips and the leaves.** -/
theorem kitCoreTable_eq_none {l : ℕ} (hk : ∀ k, routeCoreOf (𝕋) (𝕋).islandLabel l = some k → ∃ s ch, k = .cl s ch)
    (u v : Word) : kitCoreTable X l u v = none := by
  unfold kitCoreTable
  cases h : routeCoreOf (𝕋) (𝕋).islandLabel l with
  | none => rfl
  | some k =>
      obtain ⟨s, ch, rfl⟩ := hk k h
      rfl

/-- **The decoder coupon of a label is the coupon of a key of the route at its words.** -/
theorem kitDec_eq_some {l : ℕ} {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : kitDec X B V l = some k) :
    ∃ v, CouponKey.occ l [] v ∈ (κR).keys (T := 𝕋) ∧
      oldAt X (routeTyping X) (kitExtra X B V) (.occ l [] v) ((κR).words (T := 𝕋) (.occ l [] v)).1
        ((κR).words (T := 𝕋) (.occ l [] v)).2 = some k := by
  unfold kitDec at h
  obtain ⟨key, hkey, hk⟩ := Option.bind_eq_some_iff.mp h
  unfold kitDecKey at hkey
  have hmem := List.mem_of_find?_eq_some hkey
  have hp := List.find?_some hkey
  cases key with
  | occ l' u v =>
      simp only [decide_eq_true_eq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact ⟨v, hmem, hk⟩
  | _ => simp at hp

end Kit

end SymPlGH.Paper.Section14Record
