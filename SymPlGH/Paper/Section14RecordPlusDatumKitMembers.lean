module

public import SymPlGH.Paper.Section14RecordPlusDatumStateMembers
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsCloseMem
public import SymPlGH.Even.Direct.Seed.SeedShapeWords
public import SymPlGH.Paper.Section14RecordKitClosedRail

/-!
# The added coupons of the kit are zero or bank members

The further keys of the expansion at the kit (Section 14.10, 'The expansion of the closed diagram') read zero or are
bank members at the placements of the codes and of the names of the route (`plusKit_mem`):

* the boxes of the entrance and their completed maps, owner recipes over the word program of the fixed recipes whose
  coupons are old coupons (Lemma 14.21), and the gather maps of four optional vacua (Lemma 14.23): realisable recipes
  (`plusRecipe_mem`);
* the number `1` on the empty string, the identity of the empty word;
* the equality tensors of the colours with two legs, the genuine caps (`plusEqCap_mem`);
* the listed readouts, the decoders of the table on the string of the wire type and the colour wire of the side, the
  colour leg bent to the input (`plusFlip_mem`);
* the closures of the orthonormal charts of the vacua of the bank wires and their adjoints (`plusClosure_mem`);
* the reserved positions of the transports past the dual currents and of the closures at the undualled currents,
  whose tables are zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Decision.Even.Exist (SeedCat)
open scoped BigOperators Matrix

/-! ## Recipes -/

/-- The completed map of a box of the entrance keeps the bound of its addresses and its labels. -/
theorem entMap_within_labels {n : ℕ} {P : ℕ → Prop} (e : Expr) (hW : e.Within n) (hL : ∀ l ∈ e.labels, P l) :
    (entMap e).Within n ∧ ∀ l ∈ (entMap e).labels, P l := by
  cases e with
  | comp a m => exact ⟨hW.2, fun l hl => hL l (List.mem_append_right _ hl)⟩
  | _ => exact ⟨hW, hL⟩

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)
/-- The key data of the route at its typing. -/
local notation "κR" => routeKeyData X (routeTyping X)
/-- The placements of the names of the route at its typing. -/
local notation "𝐏𝐋" => routeNamePl₀ X (routeTyping X) (routeLetters X).ι (routeLetters X).ι_emb

/-- The coupons of a recipe with old labels are realisable at the words they read (Lemma 14.21). -/
theorem Expr.couponsAll_of_labels (ws : WordProgram) :
    ∀ e : Expr, (∀ l ∈ e.labels, l ∈ (𝕋).oldLabels) →
      e.CouponsAll ws (fun l U V => IsRealisableMap X U V ((𝕋).alphabet.coupon l U V))
  | .coupon l _ _, h => isRealisableMap_oldLabel (h l (by simp [Expr.labels])) _ _
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .comp f g, h => ⟨Expr.couponsAll_of_labels ws f fun l hl => h l (List.mem_append_left _ hl),
      Expr.couponsAll_of_labels ws g fun l hl => h l (List.mem_append_right _ hl)⟩
  | .tensor f g, h => ⟨Expr.couponsAll_of_labels ws f fun l hl => h l (List.mem_append_left _ hl),
      Expr.couponsAll_of_labels ws g fun l hl => h l (List.mem_append_right _ hl)⟩

/-- **A realisable recipe of the expansion is zero or a bank member** (Lemma 14.13, Step 7). -/
theorem plusRecipe_mem (e : Expr) (ws : WordProgram) (hl : e.OnRangeLetters ws (railLetters X))
    (hM : IsRealisableMap X (e.src ws) (e.tgt ws) (e.eval (𝕋).alphabet ws))
    (k : Fin (plusCore X (routeTyping X) ex).coupons)
    (hw : (plusCore X (routeTyping X) ex).couponWords k = plusWords (𝕋) (κR) (.recipe e ws))
    (ht : (plusCore X (routeTyping X) ex).couponTable k = plusTable (𝕋) (κR) (.recipe e ws)) :
    ((plusCore X (routeTyping X) ex).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
      (plusCore X (routeTyping X) ex).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
        (routeFamilyPl X (routeTyping X)) (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k :=
  plusMem_of_realisable X ex k hw hl.ends.1 hl.ends.2 hM fun o i _ _ => by rw [ht]; rfl

/-- **A recipe over the word program of the fixed recipes of the entrance with old labels is realisable**, on words
of old letters. -/
theorem entRecipe_realisable (e : Expr) (hW : e.Within (routeEnt X).fixedWords.length)
    (hL : ∀ l ∈ e.labels, l ∈ (𝕋).oldLabels) :
    e.OnRangeLetters (routeEnt X).fixedWords (railLetters X) ∧
      IsRealisableMap X (e.src (routeEnt X).fixedWords) (e.tgt (routeEnt X).fixedWords)
        (e.eval (𝕋).alphabet (routeEnt X).fixedWords) := by
  have hl : e.OnRangeLetters (routeEnt X).fixedWords (railLetters X) :=
    Expr.onRangeLetters_of_addresses e fun w hw a ha =>
      List.mem_append_left _ ((routeEnt X).fixedOld w (Expr.addresses_lt e hW w hw) a ha)
  exact ⟨hl, Expr.isRealisableMap _ e hl (Expr.couponsAll_of_labels X _ e hL)⟩

/-- **The keys of the boxes of the entrance** are recipes over the word program of the fixed recipes, within it and
with old labels. -/
theorem mem_entKeys {key : PlusKey} (h : key ∈ entKeys X) :
    ∃ e : Expr, key = entKey X e ∧ e.Within (routeEnt X).fixedWords.length ∧ ∀ l ∈ e.labels, l ∈ (𝕋).oldLabels := by
  unfold entKeys at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨s, -, h⟩ := List.mem_flatMap.mp h
      obtain ⟨n, -, h⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨_, rfl, (routeEnt X).vnodeWithin s n, (routeEnt X).vnodeLabels s n⟩
      · obtain ⟨a, b⟩ := entMap_within_labels _ ((routeEnt X).vnodeWithin s n) ((routeEnt X).vnodeLabels s n)
        exact ⟨_, rfl, a, b⟩
    · obtain ⟨s, -, h⟩ := List.mem_flatMap.mp h
      obtain ⟨j, -, h⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨_, rfl, (routeEnt X).jnWithin s j, (routeEnt X).jnLabels s j⟩
      · obtain ⟨a, b⟩ := entMap_within_labels _ ((routeEnt X).jnWithin s j) ((routeEnt X).jnLabels s j)
        exact ⟨_, rfl, a, b⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨_, rfl, (routeEnt X).edgeWithin, (routeEnt X).edgeLabels⟩
    · obtain ⟨a, b⟩ := entMap_within_labels _ (routeEnt X).edgeWithin (routeEnt X).edgeLabels
      exact ⟨_, rfl, a, b⟩

theorem mem_gatherOptVacua {s : Bool} {o : Option ℕ} (h : o ∈ gatherOptVacua X s) : ∀ ω ∈ o, ω ∈ (𝕋).vacua s := by
  intro ω hω
  rw [Option.mem_def] at hω
  subst hω
  unfold gatherOptVacua at h
  simp only [List.mem_cons, reduceCtorEq, List.mem_map, Option.some.injEq, exists_eq_right, false_or] at h
  exact h

/-- **The keys of the gather maps** are the gather maps of four optional vacua of the right, left, right and left
sides. -/
theorem mem_gatherKeys {key : PlusKey} (h : key ∈ gatherKeys X) :
    ∃ oR₁ oL₁ oR₂ oL₂, key = gatherKey X oR₁ oL₁ oR₂ oL₂ ∧ (∀ ω ∈ oR₁, ω ∈ (𝕋).vacua true) ∧
      (∀ ω ∈ oL₁, ω ∈ (𝕋).vacua false) ∧ (∀ ω ∈ oR₂, ω ∈ (𝕋).vacua true) ∧ (∀ ω ∈ oL₂, ω ∈ (𝕋).vacua false) := by
  unfold gatherKeys at h
  obtain ⟨oR₁, h₁, h⟩ := List.mem_flatMap.mp h
  obtain ⟨oL₁, h₂, h⟩ := List.mem_flatMap.mp h
  obtain ⟨oR₂, h₃, h⟩ := List.mem_flatMap.mp h
  obtain ⟨oL₂, h₄, rfl⟩ := List.mem_map.mp h
  exact ⟨oR₁, oL₁, oR₂, oL₂, rfl, mem_gatherOptVacua X h₁, mem_gatherOptVacua X h₂, mem_gatherOptVacua X h₃,
    mem_gatherOptVacua X h₄⟩

variable (B : KitBlocks X) (V : KitBanks B)

set_option maxHeartbeats 800000 in
/-- **A listed readout is zero or a bank member** (Lemma 14.13): the decoder of the table on the string of the wire
type followed by the colour wire of the side, its colour leg bent to the input. -/
theorem plusFlip_mem (s : Bool) (d : ℕ) (hd : d ∈ B.decs s) (k : Fin (plusCore X (routeTyping X) ex).coupons)
    (hw : (plusCore X (routeTyping X) ex).couponWords k = plusWords (𝕋) (κR) (readoutKey X B s d))
    (ht : (plusCore X (routeTyping X) ex).couponTable k = plusTable (𝕋) (κR) (readoutKey X B s d)) :
    ((plusCore X (routeTyping X) ex).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
      (plusCore X (routeTyping X) ex).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
        (routeFamilyPl X (routeTyping X)) (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k := by
  set Z := B.wl (B.block s d) with hZdef
  have hZ : ∀ a ∈ Z, a.1 ∈ (𝕋).oldLetters := fun a ha => B.old _ a ha
  have hZr : ∀ a ∈ Z, a.1 ∈ railLetters X := fun a ha => List.mem_append_left _ (hZ a ha)
  have hA : ∀ a ∈ [((𝕋).L.strand s, true)], a.1 ∈ railLetters X := fun a ha => by
    rw [List.mem_singleton.mp ha]; exact (routeRailCoords X).strand s
  have hA' : ∀ a ∈ [((𝕋).L.strand s, false)], a.1 ∈ railLetters X := fun a ha => by
    rw [List.mem_singleton.mp ha]; exact (routeRailCoords X).strand s
  have hl := B.labelMem s d hd
  have hr := real_flipLast s false (real_dec s hl Z hZ)
  have hb := isRealisableMap_bendRight hZr hA hr
  have hdw : WordNode.dualWord [((𝕋).L.strand s, true)] = [((𝕋).L.strand s, false)] := by
    simp [WordNode.dualWord]
  rw [hdw] at hb
  refine plusMem_of_realisable X ex k (U := [((𝕋).L.strand s, false)]) (V := Z) ?_ hA' hZr hb fun o i _ vi => ?_
  · rw [hw]
    simp [readoutKey, plusWords, colourAt, colourLetter, Z]
  · obtain ⟨i₀, rfl⟩ : ∃ i₀, i = [i₀] := by
      have hl := vi.length_eq
      rcases i with _ | ⟨i₀, _ | ⟨i₁, i⟩⟩
      · simp at hl
      · exact ⟨i₀, rfl⟩
      · simp at hl
    rw [ht]
    show (𝕋).alphabet.coupon (B.label s d) [] (Z ++ [colourAt X (routeTyping X) s false]) (o ++ [i₀]) [] =
      (𝕋).old.coupon (B.label s d) [] (Z ++ [((𝕋).L.strand s, false)]) (o ++ [i₀].reverse) []
    rw [(𝕋).alphabet_coupon_decoder hl]
    rfl

set_option maxHeartbeats 1600000 in
/-- **The closure of the orthonormal chart of the vacuum of a bank wire, and its adjoint, are bank members** (Section
14.10): the closure of the chart of the bank current of the vacuum, from the dual current to the two legs of the colour
wire. -/
theorem plusClosure_mem (s : Bool) (b : ℕ) (hb : b ∈ V.banks s) (adj : Bool)
    (k : Fin (plusCore X (routeTyping X) (kitExtra X B V)).coupons)
    (hw : (plusCore X (routeTyping X) (kitExtra X B V)).couponWords k = plusWords (𝕋) (κR) (closureKey X B V s b adj))
    (ht : (plusCore X (routeTyping X) (kitExtra X B V)).couponTable k = plusTable (𝕋) (κR) (closureKey X B V s b adj)) :
    ((plusCore X (routeTyping X) (kitExtra X B V)).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
      (plusCore X (routeTyping X) (kitExtra X B V)).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
        (routeFamilyPl X (routeTyping X)) (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k := by
  obtain ⟨M, hM⟩ := EvenTableInputs.mem_vacua ((routeTableInputs X).replayTable_fit (route_fd X) (routeTyping X)) s
    (V.vacOf b) (V.bankVac s b hb)
  have hch : (routeIslands X s).chart (V.vacOf b) = EvenTableInputs.labelNumber
      (.chart s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)) := by
    rw [hM]
    exact EvenTableInputs.atVacuum_number (St := NormalState D period) (Cat := SeedCat D period) s
      (fun M => EvenTableInputs.labelNumber (.chart s M : TableLabel (TableBank DL DR) (NormalState D period)
        (SeedCat D period))) 0 M
  have hwb : B.wl b = [((routeLetters X).bankN s M, true)] := by
    rw [V.bankWord s b hb, hM, routeExtraction_vacLetter X s M]
  have base : ∀ k : Fin (plusCore X (routeTyping X) (kitExtra X B V)).coupons,
      (plusCore X (routeTyping X) (kitExtra X B V)).couponWords k = plusWords (𝕋) (κR) (closureKey X B V s b false) →
      (plusCore X (routeTyping X) (kitExtra X B V)).couponTable k = plusTable (𝕋) (κR) (closureKey X B V s b false) →
      (plusCore X (routeTyping X) (kitExtra X B V)).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
        (routeFamilyPl X (routeTyping X)) (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k := by
    intro k hw ht
    refine plusCloseChart_mem X (routeTyping X) (kitExtra X B V) (routeNamePl₀_placedAs X (routeTyping X)) s M k ?_ ?_
    · rw [hw]
      show (B.wl b, [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false]) = _
      rw [hwb]
      rfl
    · rw [ht]
      show (𝕋).alphabet.coupon ((𝕋).islandLabel (.cl ((𝕋).L.strand s) 0 ((routeIslands X s).chart (V.vacOf b))))
        (B.wl b) [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] = _
      rw [hch, hwb]
      rfl
  cases adj
  · exact Or.inr (base k hw ht)
  · have hk₀ := extra_mem_plusKeys (𝕋) (κR) (kitExtra X B V) (closureKey_mem_kitExtra X B V s hb false)
    refine plusAdjoint_mem X (routeTyping X) (kitExtra X B V) (plusKeyIdx X (routeTyping X) (kitExtra X B V) _ hk₀) k
      ?_ (fun o i => ?_) (Or.inr (base _ (plusKeyIdx_words X (routeTyping X) (kitExtra X B V) _ hk₀)
        (plusKeyIdx_table X (routeTyping X) (kitExtra X B V) _ hk₀)))
    · rw [hw, plusKeyIdx_words]
      rfl
    · rw [ht, plusKeyIdx_table]
      rfl

set_option maxHeartbeats 1600000 in
/-- **Every further key of the kit gives a coupon that reads zero or is a bank member** (Section 14.10, 'The
expansion of the closed diagram'): the reserved positions read zero, the closures, the boxes of the entrance and their
completed maps, the gather maps, the equality tensors of the colours with two legs, the number `1` and the listed
readouts are bank members. -/
theorem plusKit_mem {key : PlusKey} (hkey : key ∈ kitExtra X B V)
    (k : Fin (plusCore X (routeTyping X) (kitExtra X B V)).coupons)
    (hw : (plusCore X (routeTyping X) (kitExtra X B V)).couponWords k = plusWords (𝕋) (κR) key)
    (ht : (plusCore X (routeTyping X) (kitExtra X B V)).couponTable k = plusTable (𝕋) (κR) key) :
    ((plusCore X (routeTyping X) (kitExtra X B V)).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
      (plusCore X (routeTyping X) (kitExtra X B V)).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
        (routeFamilyPl X (routeTyping X)) (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k := by
  have zero : (∀ o i, (plusCore X (routeTyping X) (kitExtra X B V)).couponTable k o i = 0) →
      ((plusCore X (routeTyping X) (kitExtra X B V)).datum 𝐟 𝐜).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
        (plusCore X (routeTyping X) (kitExtra X B V)).CouponMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
          (routeFamilyPl X (routeTyping X)) (namePl D.residuePalette (routeLetters X).ι period 𝐏𝐋) k :=
    fun h => Or.inl (plusRead_zero X (routeTyping X) (kitExtra X B V) k h)
  unfold kitExtra at hkey
  rcases List.mem_append.mp hkey with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · -- the reserved positions of the transports past the dual currents
          obtain ⟨c, -, h⟩ := List.mem_flatMap.mp h
          obtain ⟨o, -, h⟩ := List.mem_flatMap.mp h
          obtain ⟨w, -, h⟩ := List.mem_flatMap.mp h
          obtain ⟨inv, -, rfl⟩ := List.mem_map.mp h
          exact zero fun o i => (congrFun (congrFun ht o) i).trans rfl
        · -- the closures and the reserved positions at the undualled currents
          obtain ⟨s, -, h⟩ := List.mem_flatMap.mp h
          obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
          obtain ⟨adj, -, h⟩ := List.mem_flatMap.mp h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact plusClosure_mem X B V s b hb adj k hw ht
          · exact zero fun o i => (congrFun (congrFun ht o) i).trans rfl
      · obtain ⟨e, rfl, hW, hL⟩ := mem_entKeys X h
        obtain ⟨hl, hM⟩ := entRecipe_realisable X e hW hL
        exact plusRecipe_mem X (kitExtra X B V) e _ hl hM k hw ht
    · obtain ⟨oR₁, oL₁, oR₂, oL₂, rfl, h₁, h₂, h₃, h₄⟩ := mem_gatherKeys X h
      exact plusRecipe_mem X (kitExtra X B V) _ _ (gatherExpr_onRailLetters X oR₁ oL₁ oR₂ oL₂ h₁ h₂ h₃ h₄)
        (isRealisableMap_gatherExpr X oR₁ oL₁ oR₂ oL₂ h₁ h₂ h₃ h₄) k hw ht
  · rcases List.mem_append.mp h with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact plusEqCap_mem X (kitExtra X B V) false k hw ht
      · exact plusEqCap_mem X (kitExtra X B V) true k hw ht
      · -- the number `1` on the empty string
        have hl : (Expr.identity 0).OnRangeLetters [] (railLetters X) := fun a ha => by
          simp [WordProgram.word, WordProgram.reads, WordProgram.readsFrom] at ha
        exact plusRecipe_mem X (kitExtra X B V) _ _ hl
          (Expr.isRealisableMap _ _ hl trivial) k hw ht
    · obtain ⟨s, -, h⟩ := List.mem_flatMap.mp h
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      exact plusFlip_mem X (kitExtra X B V) B s d hd k hw ht

end Route

end SymPlGH.Paper.Section14Record
