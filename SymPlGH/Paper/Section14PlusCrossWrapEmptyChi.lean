module

public import SymPlGH.Paper.Section14PlusCrossWrapEmptyGate
public import SymPlGH.Paper.Section14PlusCrossDualWordTyped
public import SymPlGH.Paper.Section14PlusCrossDualWordId
public import SymPlGH.Paper.Section14PlusCrossDualDrop
public import SymPlGH.Paper.Section14PlusCrossWrapChiDrop

/-!
# The crossings of the colour wires with the empty string have a right inverse, at `D⁺` (Lemma 14.51)

At a wrap by the port of the empty string the dual colour passing the empty string is the colour snake: the genuine cup
of the colour, the crossing of the colour with the empty string (an identity once its colour reader is replaced) and
the genuine cap. With every colour reader replaced, its typed image has a right inverse at every consistent label
(`rightInvProp_crossDualXW`), the value being the snake of the genuine cup and cap.

* `bentLawW_nil_of_heq_one`: the identity crossing of a colour with the empty word satisfies the bent law;
* `cup_apply_of_heq`, `cap_apply_of_heq`: the entries of a genuine cup and cap read along equal letters;
* `plusXD0_rightInv`: **the typed dual colour passing the empty string, its readers replaced, has a right inverse**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

section Nil

variable {n : ℕ} (dim : Fin n → ℕ) {K : Type} [Field K] (conj : K →+* K)

/-- **The identity crossing of a colour with the empty word satisfies the bent law.** -/
theorem bentLawW_nil_of_heq_one {c c₁ : Fin n} {Y : List (Fin n)} (hY : Y = []) (hc : c = c₁)
    (M : Matrix (WordIdx dim ([c] ++ Y)) (WordIdx dim ([] ++ (Y ++ [c₁]))) K)
    (h : HEq M (1 : Matrix (WordIdx dim ([] ++ (Y ++ [c₁]))) (WordIdx dim ([] ++ (Y ++ [c₁]))) K)) :
    BentLawW dim conj M := by
  subst hY hc
  obtain rfl := eq_of_heq h
  intro o o₂ a' a₂
  rcases a' with ⟨⟩
  rcases a₂ with ⟨⟩
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [Finset.sum_eq_single o]
  · by_cases ho : o = o₂
    · subst ho
      simp [Matrix.one_apply, appendEquiv]
    · simp [Matrix.one_apply, appendEquiv, ho]
  · intro b _ hb
    simp [Matrix.one_apply, appendEquiv, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

end Nil

section Genuine

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The entries of a matrix equal, up to its letters, to the genuine cup of a letter. -/
theorem cup_apply_of_heq (hG : CupsGenuine R) {b b₁ b₂ : Fin R.letters} (hb₁ : b₁ = b) (hb₂ : b₂ = R.dual b)
    (M : Matrix (WordIdx R.letterDim [b₁, b₂]) (WordIdx R.letterDim []) L.K) (h : HEq M (letterCupMat R b)) :
    ∀ y o, M (y, (o, ())) () = if y.val = o.val then 1 else 0 := by
  subst hb₁ hb₂
  obtain rfl := eq_of_heq h
  intro y o
  exact hG _ y o

/-- The entries of a matrix equal, up to its letters, to the genuine cap of a letter. -/
theorem cap_apply_of_heq (hG : CapsGenuine R) {b b₁ b₂ : Fin R.letters} (hb₁ : b₁ = R.dual b) (hb₂ : b₂ = b)
    (M : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim [b₁, b₂]) L.K) (h : HEq M (letterCapMat R b)) :
    ∀ i x, M () (i, (x, ())) = if i.val = x.val then 1 else 0 := by
  subst hb₁ hb₂
  obtain rfl := eq_of_heq h
  intro i x
  exact hG _ i x

end Genuine

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs

section EmptyChi

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
local notation "𝐓𝐃" => plusTDatum X R ex
local notation "𝐥𝐰" => plusTD_laws X R ex
local notation "𝐥𝐨" => plusLo X R ex
local notation "𝐭𝐋" => routeTypedLetter (routeKeyData X R).names (routePerm X)
local notation "𝐀" s:max => colourAt X R s false
local notation "𝐀'" s:max => colourAt X R s true
local notation "𝐓" => fun _ : ℕ => true

set_option maxHeartbeats 8000000 in
/-- **The typed dual colour passing the empty string, its readers replaced, has a right inverse** (Lemma 14.51, the
colour snake): for the dual colour of the side `s` passing the empty string, the crossing `Lx` of the colour with the
empty string being an expression of identities once its readers are replaced, at every right lift its typed image with
every reader replaced has a right inverse at every consistent label. -/
theorem plusXD0_rightInv (s : Bool)
    (Lx : OExpr (plusRD X R ex).signature ([] ++ ([] ++ [𝐥𝐨 (𝐀 s)])) ([𝐥𝐨 (𝐀 s)] ++ []))
    (hL : Expr.IdOnly (dropReads 𝐓 Lx)) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads 𝐓 (crossDualXW (Y := []) (c := 𝐥𝐨 (𝐀 s)) (c₁ := 𝐥𝐨 (𝐀 s))
      (c'₀ := 𝐥𝐨 (𝐀' s)) (c'₁ := 𝐥𝐨 (𝐀' s)) (plusRC X R ex (𝐀 s)) Lx (plusRK X R ex (𝐀 s))))) :
    RightInvProp (𝐓𝐃) (𝐥𝐰) _ _ (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) := by
  have hσA : (𝐓𝐋𝐔).σ (𝐥𝐨 (𝐀 s)) = 1 := plusX_σ_strand X R ex s _ rfl
  have hσA' : (𝐓𝐋𝐔).σ (𝐥𝐨 (𝐀' s)) = 1 := plusX_σ_strand X R ex s _ rfl
  obtain ⟨cAS, LS, kAS, h1, h2, h3, h4⟩ := exists_sigma_typedImage_crossDualXW (plusTypedImage X R ex)
    (dropReads 𝐓 (plusRC X R ex (𝐀 s))) (dropReads 𝐓 Lx) (dropReads 𝐓 (plusRK X R ex (𝐀 s))) κ hσA hσA hσA' hσA'
    h.1.2.2 h.2.1.2.1 h.2.2.1
  refine transfer_sigma (fun u v E => RightInvProp (𝐓𝐃) (𝐥𝐰) u v E) h4.symm ?_
  have hcupV := plusTypedWordCup_plainValue X R ex (𝐀 s) κ _
    (dropReads_eq_self_of_nil 𝐓 _ (readSlots_wordCup_of (readSlots_letterCupOf _ _) _)) _
    (idOnly_dropReads_true _ (couponFree_readsOn _)) h.1.2.2
  have hcA := transfer_sigma (fun _ _ E => Expr.PlainPass (𝐓𝐃) E ∧
      HEq (Expr.value (𝐓𝐃).letterDim (𝐓𝐃).signatureMat E) (letterCupMat (𝐓𝐃) ((plusTD X R ex).lo (𝐭𝐋 (𝐀 s) κ))))
    h1.symm hcupV
  have hcapV := plusTypedWordCap_plainValue X R ex (𝐀 s) (leftLift (𝐓𝐋𝐔).σ [] κ) _
    (dropReads_eq_self_of_nil 𝐓 _ (readSlots_wordCap_of (readSlots_letterCapOf _ _) _)) _
    (idOnly_dropReads_true _ (couponFree_readsOn _)) h.2.2.1
  have hkA := transfer_sigma (fun _ _ E => Expr.PlainPass (𝐓𝐃) E ∧
      HEq (Expr.value (𝐓𝐃).letterDim (𝐓𝐃).signatureMat E) (letterCapMat (𝐓𝐃) ((plusTD X R ex).lo
        (𝐭𝐋 (𝐀 s) (leftLift (𝐓𝐋𝐔).σ ([𝐀 s].map 𝐥𝐨) (leftLift (𝐓𝐋𝐔).σ [] κ))))))
    h3.symm hcapV
  have hLS : Expr.IdOnly LS := transfer_sigma (fun _ _ E => Expr.IdOnly E) h2.symm
    (typedImage_idOnly (plusTypedImage X R ex) κ _ h.2.1.2.1 hL)
  have hll : leftLift (𝐓𝐋𝐔).σ ([𝐀 s].map 𝐥𝐨) (leftLift (𝐓𝐋𝐔).σ [] κ) = leftLift (𝐓𝐋𝐔).σ [] κ := by
    simp [leftLift, wordPerm_cons, wordPerm_nil, hσA]
  have hd1 := plusX_lo_dual_lift X R ex (𝐀 s) κ
  rw [hσA, one_mul] at hd1
  have hd0 := plusX_lo_dual_lift X R ex (𝐀 s) (leftLift (𝐓𝐋𝐔).σ [] κ)
  rw [hσA, one_mul] at hd0
  have hcl : (𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [] κ) (𝐥𝐨 (𝐀 s)) = (𝐓𝐋𝐔).lo κ (𝐥𝐨 (𝐀 s)) := by
    simp [leftLift, wordPerm_nil]
  exact rightInvProp_crossDualXW (𝐥𝐰) (starRingEnd (routeLetters X).K.K) cAS LS kAS hcA.1
    (plainPass_of_idOnly LS hLS) hkA.1
    (cup_apply_of_heq ((plusTD X R ex).cupsGenuine (plusTD_rangeSection X R ex)) (plusX_lo_typed X R ex _ _) hd1 _
      hcA.2)
    (cap_apply_of_heq ((plusTD X R ex).capsGenuine (plusTD_rangeSection X R ex)) (by rw [hll]; exact hd0)
      (by rw [plusX_lo_typed, hll]) _ hkA.2)
    ((plus_letterDim_colour_lift X R ex s true _).trans (plus_letterDim_colour_lift X R ex s false _).symm)
    ((plus_letterDim_colour_lift X R ex s true _).trans (plus_letterDim_colour_lift X R ex s false _).symm)
    (bentLawW_nil_of_heq_one _ _ rfl hcl _ (value_idOnly LS hLS))

/-- Heterogeneously equal expressions between equal words are both expressions of identities or neither. -/
theorem idOnly_of_heq {n : ℕ} {S : CouponSignature n} {u v u' v' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'}
    (hu : u = u') (hv : v = v') (h : HEq e e') (he' : Expr.IdOnly e') : Expr.IdOnly e := by
  subst hu hv; cases h; exact he'

/-- Readers replaced by kind in heterogeneously equal expressions. -/
theorem readDropK_heq {n : ℕ} {S : CouponSignature n} (P : Fin n → Bool) {u v u' v' : List (Fin n)} {e : Expr S u v}
    {e' : Expr S u' v'} (hu : u = u') (hv : v = v') (h : HEq e e') : HEq (readDropK P e) (readDropK P e') := by
  subst hu hv; cases h; rfl

/-- A cast of the source keeps an expression of identities. -/
theorem idOnly_castSource' {n : ℕ} {S : CouponSignature n} {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (he : Expr.IdOnly e) : Expr.IdOnly (castSource h e) := by
  subst h; exact he

/-- **The typed image of a tensor product has a right inverse** when the typed images of its factors have. -/
theorem plus_rightInv_typed_tensor (κ : Equiv.Perm (ClassVariant D DL DR C)) {u v u' v' : List (Fin (plusRD X R ex).letters)}
    (f : OExpr (plusRD X R ex).signature u v) (g : OExpr (plusRD X R ex).signature u' v')
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (Expr.tensor f g))
    (hf : RightInvProp (𝐓𝐃) (𝐥𝐰) _ _ (LiftedLetters.typedImage (plusTypedImage X R ex) (leftLift (𝐓𝐋𝐔).σ v' κ) f h.1))
    (hg : RightInvProp (𝐓𝐃) (𝐥𝐰) _ _ (LiftedLetters.typedImage (plusTypedImage X R ex) κ g h.2)) :
    RightInvProp (𝐓𝐃) (𝐥𝐰) _ _ (LiftedLetters.typedImage (plusTypedImage X R ex) κ (Expr.tensor f g) h) :=
  transfer_sigma (fun u v e => RightInvProp (𝐓𝐃) (𝐥𝐰) u v e)
    (sigma_typedImage_tensor (plusTypedImage X R ex) κ f g h).symm (rightInvProp_tensor_of hf hg)

/-- **The typed image of a cast of the source has a right inverse** when that of the expression has. -/
theorem plus_rightInv_typed_castSource (κ : Equiv.Perm (ClassVariant D DL DR C)) {u u' v : List (Fin (plusRD X R ex).letters)}
    (hu : u = u') (e : OExpr (plusRD X R ex).signature u v) (h : Expr.Untwisted (𝐓𝐋𝐔).σ (castSource hu e))
    (he : RightInvProp (𝐓𝐃) (𝐥𝐰) _ _ (LiftedLetters.typedImage (plusTypedImage X R ex) κ e
      ((untwisted_castSource hu e).mp h))) :
    RightInvProp (𝐓𝐃) (𝐥𝐰) _ _ (LiftedLetters.typedImage (plusTypedImage X R ex) κ (castSource hu e) h) :=
  transfer_sigma (fun u v e => RightInvProp (𝐓𝐃) (𝐥𝐰) u v e)
    (sigma_typedImage_castSrc (plusTypedImage X R ex) κ hu e h).symm he

/-- **The typed image of an expression of identities has a right inverse.** -/
theorem plus_rightInv_typed_idOnly (κ : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)}
    (e : OExpr (plusRD X R ex).signature u v) (h : Expr.Untwisted (𝐓𝐋𝐔).σ e) (he : Expr.IdOnly e) :
    RightInvProp (𝐓𝐃) (𝐥𝐰) _ _ (LiftedLetters.typedImage (plusTypedImage X R ex) κ e h) :=
  rightInvProp_of_idOnly _ (typedImage_idOnly (plusTypedImage X R ex) κ e h he)

/-- The read cup of the empty word is an expression of identities. -/
theorem idOnly_readCup_nil (lo : Letter → Fin (plusRD X R ex).letters)
    (cup : ∀ a : Letter, OExpr (plusRD X R ex).signature [] [lo a, lo (dualLetter a)]) :
    Expr.IdOnly (readCup lo cup []) := ⟨trivial, trivial⟩

/-- The read cap of the empty word is an expression of identities. -/
theorem idOnly_readCap_nil (lo : Letter → Fin (plusRD X R ex).letters)
    (cap : ∀ a : Letter, OExpr (plusRD X R ex).signature [lo (dualLetter a), lo a] []) :
    Expr.IdOnly (readCap lo cap []) := ⟨trivial, trivial⟩

/-- **The crossing of a colour with the empty word, its colour reader replaced, is an expression of identities**: an
entry of the table at `[A] → [A]` is the read crossing of the colour with the empty word. -/
theorem idOnly_readDropK_table_nil (s : Bool) (l : ℕ)
    {E : OExpr (plusRD X R ex).signature ([𝐀 s].map 𝐥𝐨) ([𝐀 s].map 𝐥𝐨)}
    (hE : (plusX X R ex).table l [𝐀 s] [𝐀 s] = some E) (P : Fin (plusRD X R ex).letters → Bool)
    (hPA : P (𝐥𝐨 (𝐀 s)) = true) : Expr.IdOnly (readDropK P E) := by
  have hT : plusTableT X R ex l [𝐀 s] [𝐀 s] = some E := hE
  have hsome : ∀ s₀ : Bool, (crossTableS X R ex s₀ [colourAt X R s₀ false] [colourAt X R s₀ false]).isSome := by
    intro s₀
    unfold crossTableS
    rw [dite_eq_left_of_eq_true (eq_true ⟨⟨rfl, rfl⟩, by simp⟩), Option.isSome_map]
    exact crossReadR_isSome X R ex s₀ [] (by simp)
  rcases (plusTableT_cases X R ex hT).2 with hct | ⟨hnone, -⟩
  · obtain ⟨s', Y, hu, -, -, e', he', hEq⟩ := crossTable_shape X R ex hct
    have hY : Y = [] ∧ colourAt X R s false = colourAt X R s' false := by
      rcases Y with _ | ⟨y, Y⟩
      · simp only [List.nil_append, List.cons.injEq, and_true] at hu
        exact ⟨rfl, hu⟩
      · simp at hu
    obtain ⟨rfl, hc⟩ := hY
    unfold crossReadR at he'
    obtain ⟨ew, hew, rfl⟩ := Option.map_eq_some_iff.mp he'
    simp only [crossWordR, Option.some.injEq] at hew
    subst hew
    refine idOnly_of_heq (by rw [hc]; rfl) (by rw [hc]) (readDropK_heq P (by rw [hc]; rfl) (by rw [hc]) hEq) ?_
    change Expr.IdOnly (Expr.comp (readDropK P (castSource _ (Expr.id [𝐥𝐨 (colourAt X R s' false)])))
      (Expr.tensor (Expr.comp (Expr.id [𝐥𝐨 (colourAt X R s' false)])
        (readOrId (P (𝐥𝐨 (colourAt X R s' false))) (𝐥𝐨 (colourAt X R s' false)))) (Expr.id [])))
    have hPA' : P (𝐥𝐨 (colourAt X R s' false)) = true := hc ▸ hPA
    rw [readDropK_castSource, hPA']
    exact ⟨idOnly_castSource' _ _ trivial, ⟨trivial, trivial⟩, trivial⟩
  · exfalso
    unfold crossTable at hnone
    cases h0 : crossTableS X R ex false [𝐀 s] [𝐀 s] with
    | some e0 =>
      rw [h0] at hnone
      cases hnone
    | none =>
      rw [h0] at hnone
      change crossTableS X R ex true [𝐀 s] [𝐀 s] = none at hnone
      cases s with
      | false =>
        have h2 := hsome false
        rw [h0] at h2
        exact Bool.false_ne_true h2
      | true =>
        have h2 := hsome true
        rw [hnone] at h2
        exact Bool.false_ne_true h2

/-- **Crossings assembled from identities and colour snakes** (the crossings of the colour wires with the empty string,
their colour readers replaced): expressions of identities, dual colours passing the empty string with every reader
replaced, and their composites, tensor products and casts. -/
inductive PlusSnakeShape : ∀ {u v : List (Fin (plusRD X R ex).letters)}, OExpr (plusRD X R ex).signature u v → Prop
  | idOnly {u v : List (Fin (plusRD X R ex).letters)} (e : OExpr (plusRD X R ex).signature u v) :
      Expr.IdOnly e → PlusSnakeShape e
  | snake (s : Bool) (Lx : OExpr (plusRD X R ex).signature ([] ++ ([] ++ [𝐥𝐨 (𝐀 s)])) ([𝐥𝐨 (𝐀 s)] ++ [])) :
      Expr.IdOnly (dropReads 𝐓 Lx) →
      PlusSnakeShape (dropReads 𝐓 (crossDualXW (Y := []) (c := 𝐥𝐨 (𝐀 s)) (c₁ := 𝐥𝐨 (𝐀 s))
        (c'₀ := 𝐥𝐨 (𝐀' s)) (c'₁ := 𝐥𝐨 (𝐀' s)) (plusRC X R ex (𝐀 s)) Lx (plusRK X R ex (𝐀 s))))
  | comp {u v w : List (Fin (plusRD X R ex).letters)} (f : OExpr (plusRD X R ex).signature u v)
      (g : OExpr (plusRD X R ex).signature v w) : PlusSnakeShape f → PlusSnakeShape g →
      PlusSnakeShape (Expr.comp f g)
  | tensor {u v u' v' : List (Fin (plusRD X R ex).letters)} (f : OExpr (plusRD X R ex).signature u v)
      (g : OExpr (plusRD X R ex).signature u' v') : PlusSnakeShape f → PlusSnakeShape g →
      PlusSnakeShape (Expr.tensor f g)
  | castSource {u u' v : List (Fin (plusRD X R ex).letters)} (h : u = u') (e : OExpr (plusRD X R ex).signature u v) :
      PlusSnakeShape e → PlusSnakeShape (castSource h e)

set_option maxHeartbeats 4000000 in
/-- **Crossings assembled from identities and colour snakes have typed right inverses** (Lemma 14.51, the crossings of
a wrap by the empty string): at every right lift the typed image has a right inverse at every consistent label (the
premise `hχR` of `plus_wrapYGateRange0`). -/
theorem plusSnakeShape_rightInv {u v : List (Fin (plusRD X R ex).letters)} {e : OExpr (plusRD X R ex).signature u v}
    (he : PlusSnakeShape X R ex e) :
    ∀ (κ : Equiv.Perm (ClassVariant D DL DR C)) (h : Expr.Untwisted (𝐓𝐋𝐔).σ e),
      RightInvProp (𝐓𝐃) (𝐥𝐰) _ _ (LiftedLetters.typedImage (plusTypedImage X R ex) κ e h) := by
  induction he with
  | idOnly e hid => exact fun κ h => plus_rightInv_typed_idOnly X R ex κ e h hid
  | snake s Lx hL => exact fun κ h => plusXD0_rightInv X R ex s Lx hL κ h
  | comp f g _ _ ihf ihg => exact fun κ h => rightInvProp_comp_of (ihf κ h.1) (ihg κ h.2)
  | tensor f g _ _ ihf ihg =>
      exact fun κ h => plus_rightInv_typed_tensor X R ex κ f g h (ihf _ h.1) (ihg κ h.2)
  | castSource hu e _ ih =>
      exact fun κ h => plus_rightInv_typed_castSource X R ex κ hu e h (ih κ _)

end EmptyChi

end SymPlGH.Paper.Section14Record
