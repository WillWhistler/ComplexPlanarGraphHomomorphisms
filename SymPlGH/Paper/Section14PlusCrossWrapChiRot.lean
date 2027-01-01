module

public import SymPlGH.Paper.Section14WrapCrossMirrorDrop
public import SymPlGH.Paper.Section14WrapCrossChiReads
public import SymPlGH.Paper.Section14WrapCrossChiTyped
public import SymPlGH.Paper.Section14WrapCrossChiWordExpand
public import SymPlGH.Paper.Section14PlusCrossWrapChiKey

/-!
# The typed crossings of a wrap of a rotation by a whole string carry its numbers and factor (Lemma 14.51)

A wrap of a rotation by a port `q` whose string is `Z` has the crossings `rotChi oR oL q`: the colour wires of the left
side pass `Z` beside the identities of the colour wires of the right side, then those of the right side pass it beside
the identities of the colour wires of the left side. A side that is a map `β` passes `Z` by `sideChiGXW`: its colour
passes `Z` from its left, then its dual colour; an identity side is the identity of `Z`. At `D⁺`, with the readers
replaced at coordinates agreeing with the kinds (`KindDrops`), at every right lift and at labels whose readers read the
numbers `ns` of the positions of `Z` (`crossReadsPat`), when the colour and the dual colour of each side that is a map
carry the readers of `Z` at `ns` and factor (`PlusSideLawW`), the typed crossings of the wrap carry the readers of `Z`
at `ns` from their input (after the colour wires) to their output (before them) and these readers factor through them
(`plusRotChiW_crossXFac_of`).

* `readSlots_of_idOnly`, `sigma_typedImage_sideChiGXW`: an expression of identities reads nothing; the typed
  crossings of the colour wires of a side are those of the typed pieces;
* `crossXFac_of_unit_one`, `plusRotW_crossXFac`: the typed crossings of a wrap from those of its two sides;
* `plusSideW_crossXFac`, `plusIdPortsW_rotSideColours`: the two sides and the identities of the colour wires;
* `plusRotChiW_crossXFac_of`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- **An expression of identities has no reader slot.** -/
theorem readSlots_of_idOnly : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.IdOnly e → readSlots e = []
  | _, _, .coupon _, h => h.elim
  | _, _, .id _, _ => rfl
  | _, _, .read _, h => h.elim
  | _, _, .comp a b, h => by
      show (readSlots a).map (· + 1) ++ (readSlots b).map (· + (1 + Expr.arity a)) = []
      rw [readSlots_of_idOnly a h.1, readSlots_of_idOnly b h.2]
      rfl
  | _, _, .tensor a b, h => by
      show (readSlots a).map (· + 1) ++ (readSlots b).map (· + (1 + Expr.arity a)) = []
      rw [readSlots_of_idOnly a h.1, readSlots_of_idOnly b h.2]
      rfl

/-- The readers of the crossings of the colour wires of a side: those of the colour, then those of the dual colour. -/
theorem readSlots_sideChiGXW_length {Y : List (Fin n)} {c₀ c₁ c'₀ c'₁ : Fin n}
    (XR : OExpr S (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁])) (XD : OExpr S ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁])))
    (h : ([c'₀] ++ (Y ++ [])) ++ [c₁] = [c'₀] ++ (Y ++ [c₁])) :
    (readSlots (sideChiGXW XR XD h)).length = (readSlots XR).length + (readSlots XD).length := by
  simp [sideChiGXW, readSlots, readSlots_castSource]

end Generic

section TypedSide

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)

/-- The crossings of the colour wires of a side with a whole string are untwisted when the colour and the dual colour
passing it are. -/
theorem untwisted_sideChiGXW {Y : List (Fin n)} {c₀ c₁ c'₀ c'₁ : Fin n}
    {XR : OExpr S (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁])} {XD : OExpr S ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁]))}
    {h : ([c'₀] ++ (Y ++ [])) ++ [c₁] = [c'₀] ++ (Y ++ [c₁])}
    (hR : Expr.Untwisted T.σ XR) (hD : Expr.Untwisted T.σ XD) : Expr.Untwisted T.σ (sideChiGXW XR XD h) :=
  ⟨⟨trivial, hR⟩, (untwisted_castSource _ _).mpr ⟨hD, trivial⟩⟩

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- **The typed crossings of the colour wires of a side with a whole string** (Lemma 14.51): at the right lift `κ`, the
colour letters having the trivial permutation, the typed image of `sideChiGXW XR XD` is `sideChiGXW` of the typed
colour and dual colour passing the string, both at `κ`. -/
theorem sigma_typedImage_sideChiGXW {Y : List (Fin n)} {c₀ c₁ c'₀ c'₁ : Fin n}
    (XR : OExpr S (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁])) (XD : OExpr S ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁])))
    (h : ([c'₀] ++ (Y ++ [])) ++ [c₁] = [c'₀] ++ (Y ++ [c₁])) (κ : H)
    (hc₀ : T.σ c₀ = 1) (hc₁ : T.σ c₁ = 1) (hc'₀ : T.σ c'₀ = 1) (hc'₁ : T.σ c'₁ = 1)
    (hR : Expr.Untwisted T.σ XR) (hD : Expr.Untwisted T.σ XD) :
    ∃ (XRS : OExpr R.signature (([] ++ ([T.lo (leftLift T.σ Y κ) c₀] ++ T.word Y (leftLift T.σ Y κ))) ++ [])
        (T.word Y (leftLift T.σ Y κ) ++ [T.lo κ c₁]))
      (XDS : OExpr R.signature ([T.lo (leftLift T.σ Y κ) c'₀] ++ (T.word Y (leftLift T.σ Y κ) ++ []))
        ([] ++ (T.word Y (leftLift T.σ Y κ) ++ [T.lo κ c'₁])))
      (h' : ([T.lo (leftLift T.σ Y κ) c'₀] ++ (T.word Y (leftLift T.σ Y κ) ++ [])) ++ [T.lo κ c₁] =
        [T.lo (leftLift T.σ Y κ) c'₀] ++ (T.word Y (leftLift T.σ Y κ) ++ [T.lo κ c₁])),
      (⟨_, _, XRS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ XR hR⟩ ∧
        (⟨_, _, XDS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ XD hD⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I κ (sideChiGXW XR XD h) (untwisted_sideChiGXW hR hD)⟩ :
          Σ u v, OExpr R.signature u v) = ⟨_, _, sideChiGXW XRS XDS h'⟩ := by
  have l1 : ∀ (b : Fin n), T.σ b = 1 → ∀ ρ : H, leftLift T.σ [b] ρ = ρ := fun b hb ρ => by simp [leftLift, hb]
  have wRi : T.word (([] ++ ([c₀] ++ Y)) ++ []) (leftLift T.σ (([] ++ ([c₀] ++ Y)) ++ []) κ) =
      ([] ++ ([T.lo (leftLift T.σ Y κ) c₀] ++ T.word Y (leftLift T.σ Y κ))) ++ [] := by
    rw [List.append_nil, List.append_nil, List.nil_append, List.nil_append, leftLift_append, T.word_append]
    simp [LiftedLetters.word, leftLift, hc₀]
  have wRo : T.word (Y ++ [c₁]) (leftLift T.σ (Y ++ [c₁]) κ) = T.word Y (leftLift T.σ Y κ) ++ [T.lo κ c₁] := by
    rw [leftLift_append, l1 c₁ hc₁, T.word_append, wordPerm_mul_leftLift]
    simp [LiftedLetters.word]
  have wDi : T.word ([c'₀] ++ (Y ++ [])) (leftLift T.σ ([c'₀] ++ (Y ++ [])) κ) =
      [T.lo (leftLift T.σ Y κ) c'₀] ++ (T.word Y (leftLift T.σ Y κ) ++ []) := by
    rw [List.append_nil, List.append_nil, leftLift_append, T.word_append]
    simp [LiftedLetters.word, leftLift, hc'₀]
  have wDo : T.word ([] ++ (Y ++ [c'₁])) (leftLift T.σ ([] ++ (Y ++ [c'₁])) κ) =
      [] ++ (T.word Y (leftLift T.σ Y κ) ++ [T.lo κ c'₁]) := by
    rw [List.nil_append, List.nil_append, leftLift_append, l1 c'₁ hc'₁, T.word_append, wordPerm_mul_leftLift]
    simp [LiftedLetters.word]
  refine ⟨castSource wRi (castTarget wRo (LiftedLetters.typedImage I κ XR hR)),
    castSource wDi (castTarget wDo (LiftedLetters.typedImage I κ XD hD)), by simp,
    (Record.Direct.sigma_castSource _ _).trans (Record.Direct.sigma_castTarget _ _),
    (Record.Direct.sigma_castSource _ _).trans (Record.Direct.sigma_castTarget _ _), ?_⟩
  unfold sideChiGXW
  refine sigma_comp ((sigma_typedImage_tensor I κ (Expr.id [c'₀]) XR ⟨trivial, hR⟩).trans
    (sigma_tensor (sigma_id ?_)
      ((Record.Direct.sigma_castSource wRi _).trans (Record.Direct.sigma_castTarget wRo _)).symm)) ?_
  · simp only [leftLift_append, l1 c₀ hc₀, l1 c₁ hc₁, l1 c'₀ hc'₀, l1 c'₁ hc'₁]
    simp [LiftedLetters.word, leftLift, hc₀, hc₁, hc'₀, hc'₁]
  refine (sigma_typedImage_castSource' I κ _ _ _ (by exact ⟨hD, trivial⟩)).trans ?_
  refine Eq.trans ?_ (Record.Direct.sigma_castSource _ _).symm
  refine (sigma_typedImage_tensor I κ XD (Expr.id [c₁]) ⟨hD, trivial⟩).trans
    (sigma_tensor ((sigma_typedImage_lift_congr I (by simp [leftLift, hc₁]) XD hD).trans
      ((Record.Direct.sigma_castSource wDi _).trans (Record.Direct.sigma_castTarget wDo _)).symm) (sigma_id ?_))
  · simp only [leftLift_append, l1 c₀ hc₀, l1 c₁ hc₁, l1 c'₀ hc'₀, l1 c'₁ hc'₁]
    simp [LiftedLetters.word, leftLift, hc₀, hc₁, hc'₀, hc'₁]

end TypedSide

section Unit

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A map of value `1`** carries the readers at `p` to those at `q` and they factor, when `p` and `q` agree on its
word. -/
theorem crossXFac_of_unit_one {w : List (Fin R.letters)} {p q : ℕ → Option ℕ} {e : OExpr R.signature w w}
    {ℓ : Expr.Labels R.Perms R.readerCount e} (h1 : R.unitOf laws e ℓ = 1) (hpq : ∀ k < w.length, p k = q k) :
    CrossXFac laws p q e ℓ := by
  refine crossXFac_of_square ?_ ⟨1, by rw [h1, Matrix.mul_one]⟩
  rw [h1, Matrix.one_mul, Matrix.mul_one]
  exact R.selAtO_congr laws w p q hpq

end Unit

section Plus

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
local notation "𝐈" => plusTypedImage X R ex

/-- Expressions equal with their words have their readers replaced alike. -/
theorem sigma_readDropK_rot {n : ℕ} {S : CouponSignature n} (P : Fin n → Bool) {u v u' v' : List (Fin n)}
    {e : Expr S u v} {e' : Expr S u' v'} (h : (⟨u, v, e⟩ : Σ u v, OExpr S u v) = ⟨u', v', e'⟩) :
    (⟨u, v, readDropK P e⟩ : Σ u v, OExpr S u v) = ⟨u', v', readDropK P e'⟩ := by
  cases h
  rfl

set_option maxHeartbeats 8000000 in
/-- **The typed crossings of a wrap of a rotation by a whole string carry its numbers and factor** (Lemma 14.51, the
shape of `rotChi`): the crossings `eL` of the left side beside the identities `eIR` of the colour wires of the right
side, then the crossings `eR` of the right side beside the identities `eIL` of the colour wires of the left side. When
the typed `eL` carries the readers of the string at `p` after its `kL` colour wires to its first `m` places, and the
typed `eR` those after the colour wires of the right side to its first `m` places, at labels whose readers read `F`
place by place (for `eR` after the readers of `eL`), so do the typed crossings of the wrap. -/
theorem plusRotW_crossXFac {wR wL uL vL uR vR : List (Fin (plusRD X R ex).letters)}
    (eIR : OExpr (plusRD X R ex).signature wR wR) (eL : OExpr (plusRD X R ex).signature uL vL)
    (eR : OExpr (plusRD X R ex).signature uR vR) (eIL : OExpr (plusRD X R ex).signature wL wL)
    (h : uR ++ wL = wR ++ vL) (hIR : Expr.IdOnly eIR) (hIL : Expr.IdOnly eIL) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (hU : Expr.Untwisted (𝐓𝐋𝐔).σ (Expr.comp (Expr.tensor eIR eL) (castSource h (Expr.tensor eR eIL))))
    (F : ℕ → ℕ) (p : ℕ → Option ℕ) (m kL : ℕ) (huR : uR.length = wR.length + m) (hvR : m ≤ vR.length)
    (hL : ∀ hL' : Expr.Untwisted (𝐓𝐋𝐔).σ eL, ∀ ℓ,
      (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage 𝐈 κ eL hL') ℓ →
      LayerReads F (LiftedLetters.typedImage 𝐈 κ eL hL') ℓ →
      CrossXFac (𝐥𝐰) (colPos kL p) (strPos m p) (LiftedLetters.typedImage 𝐈 κ eL hL') ℓ)
    (hR : ∀ hR' : Expr.Untwisted (𝐓𝐋𝐔).σ eR, ∀ ℓ,
      (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage 𝐈 (leftLift (𝐓𝐋𝐔).σ wL κ) eR hR') ℓ →
      LayerReads (fun j => F (j + (readSlots eL).length))
        (LiftedLetters.typedImage 𝐈 (leftLift (𝐓𝐋𝐔).σ wL κ) eR hR') ℓ →
      CrossXFac (𝐥𝐰) (colPos wR.length p) (strPos m p)
        (LiftedLetters.typedImage 𝐈 (leftLift (𝐓𝐋𝐔).σ wL κ) eR hR') ℓ) :
    ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage 𝐈 κ _ hU) ℓ →
      LayerReads F (LiftedLetters.typedImage 𝐈 κ _ hU) ℓ →
      CrossXFac (𝐥𝐰) (colPos (wR.length + kL) p) (strPos m p) (LiftedLetters.typedImage 𝐈 κ _ hU) ℓ := by
  -- the first row: the left side beside the identities of the colour wires of the right side
  have hF : ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage 𝐈 κ _ hU.1) ℓ →
      LayerReads F (LiftedLetters.typedImage 𝐈 κ _ hU.1) ℓ →
      CrossXFac (𝐥𝐰) (colPos (wR.length + kL) p) (colPos wR.length (strPos m p))
        (LiftedLetters.typedImage 𝐈 κ _ hU.1) ℓ := by
    refine transfer_sigma (fun _ _ e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → LayerReads F e ℓ →
      CrossXFac (𝐥𝐰) (colPos (wR.length + kL) p) (colPos wR.length (strPos m p)) e ℓ)
      (sigma_typedImage_tensor 𝐈 κ eIR eL hU.1).symm ?_
    intro ℓ hc hr
    have h1 := plus_unitOf_typed_idOnly X R ex eIR hIR (leftLift (𝐓𝐋𝐔).σ vL κ) hU.1.1 ℓ.2.1 hc.1
    have hr2 := ((layerReads_tensor _ _ ℓ).mp hr).2
    rw [show readSlots (LiftedLetters.typedImage 𝐈 (leftLift (𝐓𝐋𝐔).σ vL κ) eIR hU.1.1) = readSlots eIR from
      readSlots_typedImage 𝐈 _ _ _, readSlots_of_idOnly eIR hIR] at hr2
    have hT := crossXFac_tensor_one_left hc h1
      (hL hU.1.2 ℓ.2.2 hc.2.1 (layerReads_congr (fun k _ => by simp) hr2))
    refine crossXFac_congr (fun k _ => ?_) (fun k _ => ?_) hT
    · simp only [RecordDatum.appendPosO, colPos, LiftedLetters.length_word]
      split_ifs <;> first | rfl | (congr 1; omega)
    · simp only [RecordDatum.appendPosO, colPos, strPos, LiftedLetters.length_word]
  -- the second row: the right side beside the identities of the colour wires of the left side
  have hU2 : Expr.Untwisted (𝐓𝐋𝐔).σ (Expr.tensor eR eIL) := (untwisted_castSource h _).mp hU.2
  have hG : ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage 𝐈 κ _ hU.2) ℓ →
      LayerReads (fun j => F (j + (readSlots eL).length)) (LiftedLetters.typedImage 𝐈 κ _ hU.2) ℓ →
      CrossXFac (𝐥𝐰) (colPos wR.length (strPos m p)) (strPos m p) (LiftedLetters.typedImage 𝐈 κ _ hU.2) ℓ := by
    refine transfer_sigma (fun _ _ e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ →
      LayerReads (fun j => F (j + (readSlots eL).length)) e ℓ →
      CrossXFac (𝐥𝐰) (colPos wR.length (strPos m p)) (strPos m p) e ℓ)
      ((sigma_typedImage_castSrc 𝐈 κ h _ hU.2).trans (sigma_typedImage_tensor 𝐈 κ eR eIL hU2)).symm ?_
    intro ℓ hc hr
    have h1 := plus_unitOf_typed_idOnly X R ex eIL hIL κ hU2.2 ℓ.2.2 hc.2.1
    have hr1 := ((layerReads_tensor _ _ ℓ).mp hr).1
    have hT := crossXFac_tensor_one_right hc h1 (hR hU2.1 ℓ.2.1 hc.1 hr1)
    refine crossXFac_congr (fun k _ => ?_) (fun k _ => ?_) hT
    · simp only [RecordDatum.appendPosO, colPos, strPos, LiftedLetters.length_word]
      split_ifs <;> first | rfl | omega
    · simp only [RecordDatum.appendPosO, strPos, LiftedLetters.length_word]
      split_ifs <;> first | rfl | omega
  intro ℓ hc hr
  obtain ⟨hr1, hr2⟩ := (layerReads_comp _ _ ℓ).mp hr
  have hlen : (readSlots (LiftedLetters.typedImage 𝐈 κ _ hU.1)).length = (readSlots eL).length := by
    rw [show readSlots (LiftedLetters.typedImage 𝐈 κ _ hU.1) = readSlots (Expr.tensor eIR eL) from
      readSlots_typedImage 𝐈 _ _ _]
    simp [readSlots, readSlots_of_idOnly eIR hIR]
  rw [hlen] at hr2
  exact crossXFac_comp hc (hF _ hc.1 hr1) (hG _ hc.2.1 hr2)

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram)

set_option maxHeartbeats 4000000 in
/-- **The law of the colour wires of a side passing a string** (Lemma 14.51): the colour `A` of the side `s` passing the
string `Z` of the port `qp` from its left expands to `XR` and its dual colour passing `Z` to `XD`; the colour letters
have the trivial permutation; with the readers replaced by `P`, `XR` has the readers of one read cup and one read cap
of `Z` and `XD` none; and at every right lift the typed `XR` carries the readers of `Z` at the numbers `ns` and factors
at labels reading them (`crossReadsPat`), the typed `XD` at every consistent label. -/
def PlusSideLawW (qp : ℕ × Bool) (Z : Word) (P : Fin (plusRD X R ex).letters → Bool) (ns : ℕ → ℕ) (s : Bool) : Prop :=
  ∃ (XR : OExpr (plusRD X R ex).signature
      (([] ++ ([plusLo X R ex (Cat.colourLetter s false)] ++ Z.map (plusLo X R ex))) ++ [])
      (Z.map (plusLo X R ex) ++ [plusLo X R ex (Cat.colourLetter s false)]))
    (XD : OExpr (plusRD X R ex).signature ([plusLo X R ex (Cat.colourLetter s true)] ++ (Z.map (plusLo X R ex) ++ []))
      ([] ++ (Z.map (plusLo X R ex) ++ [plusLo X R ex (Cat.colourLetter s true)]))),
    CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (Cat.crossRight ws s false [qp]) =
      some ((⟨_, _, XR⟩ : Σ u v, OExpr (plusRD X R ex).signature u v), []) ∧
    CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (crossDualExpr Cat ws s [qp]) =
      some ((⟨_, _, XD⟩ : Σ u v, OExpr (plusRD X R ex).signature u v), []) ∧
    (𝐓𝐋𝐔).σ (plusLo X R ex (Cat.colourLetter s false)) = 1 ∧ (𝐓𝐋𝐔).σ (plusLo X R ex (Cat.colourLetter s true)) = 1 ∧
    (readSlots (readDropK P XR)).length = 4 * Z.length ∧ readSlots (readDropK P XD) = [] ∧
    (∀ (κ : Equiv.Perm (ClassVariant D DL DR C)) (h : Expr.Untwisted (𝐓𝐋𝐔).σ (readDropK P XR)) ℓ,
      (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ →
      LayerReads (crossReadsPat Z.length ns) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ →
      CrossXFac (𝐥𝐰) (colPos 1 (fun k => some (ns k))) (strPos Z.length (fun k => some (ns k)))
        (LiftedLetters.typedImage 𝐈 κ _ h) ℓ) ∧
    (∀ (κ : Equiv.Perm (ClassVariant D DL DR C)) (h : Expr.Untwisted (𝐓𝐋𝐔).σ (readDropK P XD)) ℓ,
      (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ →
      CrossXFac (𝐥𝐰) (colPos 1 (fun k => some (ns k))) (strPos Z.length (fun k => some (ns k)))
        (LiftedLetters.typedImage 𝐈 κ _ h) ℓ)

/-- **The identities of the colour wires of a side** expand to an expression of identities on as many letters as the
side has colour wires. -/
theorem plusIdPortsW_rotSideColours (o : Option (RotSide (plusDataAt X R ex))) {a b : List (Fin (plusRD X R ex).letters)}
    {e : OExpr (plusRD X R ex).signature a b} {pf : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (rotSideColours Cat o))) = some (⟨a, b, e⟩, pf)) :
    Expr.IdOnly e ∧ a.length = (rotSideColours Cat o).length := by
  refine ⟨idOnly_of_expandVars_idPorts Cat ws (plusX X R ex) _ he, ?_⟩
  cases o with
  | none =>
      have hs := he.symm.trans (expandVars_idPorts_rotSideColours_none Cat ws (plusX X R ex))
      have := congrArg (fun E : Σ u v, OExpr (plusRD X R ex).signature u v => E.1.length)
        (Prod.mk.inj (Option.some.inj hs)).1
      exact this.trans rfl
  | some sp =>
      have hs := he.symm.trans (expandVars_idPorts_rotSideColours_some Cat ws (plusX X R ex) sp)
      have := congrArg (fun E : Σ u v, OExpr (plusRD X R ex).signature u v => E.1.length)
        (Prod.mk.inj (Option.some.inj hs)).1
      exact this.trans rfl

set_option maxHeartbeats 16000000 in
/-- **The typed crossings of the colour wires of a side with a whole string carry its numbers and factor** (Lemma
14.51, `sideChi`): for the expansion `e` of the crossings of a side with the port `qp` of the string `Z`, its readers
replaced by `P`, the readers of `e` are those of one read cup and one read cap of `Z` or none; and when the source of
`e` has the colour wires of the side before `Z`, its target has them after `Z`, and at every right lift and at labels
reading the numbers `ns` of the positions of `Z` the typed `e` carries the readers of `Z` at `ns` after the colour
wires to its first places and factors: by the law of the side for a map `β`, as an identity for an identity side. -/
theorem plusSideW_crossXFac (qp : ℕ × Bool) (Z : Word) (P : Fin (plusRD X R ex).letters → Bool) (ns : ℕ → ℕ)
    (o : Option (RotSide (plusDataAt X R ex))) (hS : ∀ sp, o = some sp → PlusSideLawW X R ex Cat ws qp Z P ns sp.side)
    {x y : List (Fin (plusRD X R ex).letters)} {e : OExpr (plusRD X R ex).signature x y} {pf : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws (sideChi Cat ws qp o)) =
      some (⟨x, y, e⟩, pf)) :
    ((readSlots (readDropK P e)).length = 4 * Z.length ∨ (readSlots (readDropK P e)).length = 0) ∧
    (x.length = (rotSideColours Cat o).length + Z.length → y.length = Z.length + (rotSideColours Cat o).length ∧
      ∀ (κ : Equiv.Perm (ClassVariant D DL DR C)) (h : Expr.Untwisted (𝐓𝐋𝐔).σ (readDropK P e)) ℓ,
        (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ →
        LayerReads (crossReadsPat Z.length ns) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ →
        CrossXFac (𝐥𝐰) (colPos (rotSideColours Cat o).length (fun k => some (ns k)))
          (strPos Z.length (fun k => some (ns k))) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ) := by
  cases o with
  | none =>
      have hI : Expr.IdOnly e := idOnly_of_expandVars_idPorts Cat ws (plusX X R ex)
        (Section14Composite.leafPorts Cat ws (Cat.pws ws [qp])) he
      have hxy := Expr.IdOnly.eq e hI
      subst y
      have hI' := idOnly_readDropK P e hI
      refine ⟨Or.inr (by rw [readSlots_of_idOnly _ hI']; rfl), fun hx => ⟨by simpa [rotSideColours] using hx, ?_⟩⟩
      intro κ h ℓ hc _
      refine crossXFac_of_unit_one (plus_unitOf_typed_idOnly X R ex _ hI' κ h ℓ hc) (fun k hk => ?_)
      rw [LiftedLetters.length_word] at hk
      simp only [rotSideColours, List.length_nil, Nat.zero_add] at hx
      have hkZ : k < Z.length := by omega
      simp [colPos, strPos, rotSideColours, hkZ]
  | some sp =>
      obtain ⟨XR, XD, hXR, hXD, hσ, hσ', hRs, hDs, lawR, lawD⟩ := hS sp rfl
      have hexp := expandVars_sideChi_some_word Cat ws (plusX X R ex) qp sp hXR hXD
      have hs := Prod.mk.inj (Option.some.inj (he.symm.trans hexp))
      have hs1 : (⟨x, y, e⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) =
          ⟨_, _, sideChiGXW XR XD (by simp)⟩ := hs.1
      have h2 : (rotSideColours Cat (some sp)).length = 2 := by simp [rotSideColours, colourPair]
      rw [h2]
      refine transfer_sigma (fun u v e =>
        ((readSlots (readDropK P e)).length = 4 * Z.length ∨ (readSlots (readDropK P e)).length = 0) ∧
        (u.length = 2 + Z.length → v.length = Z.length + 2 ∧
          ∀ (κ : Equiv.Perm (ClassVariant D DL DR C)) (h : Expr.Untwisted (𝐓𝐋𝐔).σ (readDropK P e)) ℓ,
            (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ →
            LayerReads (crossReadsPat Z.length ns) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ →
            CrossXFac (𝐥𝐰) (colPos 2 (fun k => some (ns k)))
              (strPos Z.length (fun k => some (ns k))) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ)) hs1.symm ?_
      refine ⟨Or.inl ?_, fun _ => ⟨?_, ?_⟩⟩
      · have hl := readSlots_sideChiGXW_length (readDropK P XR) (readDropK P XD) (by simp)
        rw [hRs, hDs, List.length_nil, Nat.add_zero] at hl
        erw [readDropK_sideChiGXW]
        exact hl
      · simp only [List.length_append, List.length_nil, List.length_map, List.length_singleton]
        omega
      intro κ
      erw [readDropK_sideChiGXW]
      intro h ℓ hc hr
      have hR : Expr.Untwisted (𝐓𝐋𝐔).σ (readDropK P XR) := h.1.2
      have hD : Expr.Untwisted (𝐓𝐋𝐔).σ (readDropK P XD) := ((untwisted_castSource _ _).mp h.2).1
      obtain ⟨XRS, XDS, h', hRS, hDS, hchi⟩ := sigma_typedImage_sideChiGXW 𝐈 _ _ _ κ hσ hσ hσ' hσ' hR hD
      have hlY : ((𝐓𝐋𝐔).word (Z.map (plusLo X R ex)) (leftLift (𝐓𝐋𝐔).σ (Z.map (plusLo X R ex)) κ)).length =
          Z.length := by rw [LiftedLetters.length_word, List.length_map]
      have hRlaw := transfer_sigma (fun u v e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ →
          LayerReads (crossReadsPat Z.length ns) e ℓ →
          CrossXFac (𝐥𝐰) (colPos 1 (fun k => some (ns k))) (strPos Z.length (fun k => some (ns k))) e ℓ) hRS.symm
        (lawR κ hR)
      have hDlaw := transfer_sigma (fun u v e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ →
          CrossXFac (𝐥𝐰) (colPos 1 (fun k => some (ns k))) (strPos Z.length (fun k => some (ns k))) e ℓ) hDS.symm
        (lawD κ hD)
      have H : ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (sideChiGXW XRS XDS h') ℓ →
          LayerReads (crossReadsPat Z.length ns) (sideChiGXW XRS XDS h') ℓ →
          CrossXFac (𝐥𝐰) (colPos 2 (fun k => some (ns k))) (strPos Z.length (fun k => some (ns k)))
            (sideChiGXW XRS XDS h') ℓ := by
        intro ℓ hc hr
        have := crossXFac_sideChiGXW_reads (laws := 𝐥𝐰) (h := h') (m := Z.length) (ns := ns)
          (hR := fun ℓR hcR hrR => by rw [hlY]; exact hRlaw ℓR hcR hrR)
          (hD := fun ℓD hcD => by rw [hlY]; exact hDlaw ℓD hcD) ℓ hc hr
        rw [hlY] at this
        exact this
      exact transfer_sigma (fun u v e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ →
          LayerReads (crossReadsPat Z.length ns) e ℓ →
          CrossXFac (𝐥𝐰) (colPos 2 (fun k => some (ns k))) (strPos Z.length (fun k => some (ns k))) e ℓ)
        hchi.symm H ℓ hc hr

set_option maxHeartbeats 32000000 in
/-- **The typed crossings of a wrap of a rotation by a whole string, their colour readers replaced, carry the numbers
of the string and factor** (Lemma 14.51, `rotChi` of a port `qp` of a string `Z`): for the expansion `chiE₀` of the
crossings, the port `wP` of the wrap having the colour wires of the two sides, its readers replaced at coordinates `Q`
agreeing with the kinds by those of the letters of `P`, when each side that is a map `β` has the law of its colour
wires (`PlusSideLawW`), at every right lift and at labels whose readers read the numbers `ns` of the positions of `Z`
(`crossReadsPat`), the readers of `Z` at `ns` after the port pass to the readers of `Z` at `ns` before the rest and
factor through the typed crossings. -/
theorem plusRotChiW_crossXFac_of (oR oL : Option (RotSide (plusDataAt X R ex))) (qp : ℕ × Bool) (Z : Word)
    (P : Fin (plusRD X R ex).letters → Bool) (ns : ℕ → ℕ)
    (hS : ∀ sp, (oR = some sp ∨ oL = some sp) → PlusSideLawW X R ex Cat ws qp Z P ns sp.side)
    {wP u : List (Fin (plusRD X R ex).letters)}
    (hwP : wP.length = (rotSideColours Cat oR).length + (rotSideColours Cat oL).length)
    (chiE₀ : OExpr (plusRD X R ex).signature (wP ++ Z.map (plusLo X R ex)) (Z.map (plusLo X R ex) ++ u))
    (hχ : ∃ pχ, CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws (rotChi Cat ws oR oL qp)) =
      some (⟨_, _, chiE₀⟩, pχ))
    (Q : ℕ → Bool) (hK : KindDrops Q P chiE₀) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads Q chiE₀)) :
    ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ →
      LayerReads (crossReadsPat Z.length ns) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ →
      CrossXFac (𝐥𝐰) (colPos wP.length (fun k => some (ns k))) (strPos Z.length (fun k => some (ns k)))
        (LiftedLetters.typedImage 𝐈 κ _ h) ℓ := by
  -- the expansion: the two rows of the crossings
  obtain ⟨pχ, hχ'⟩ := hχ
  obtain ⟨u1, v1, w1, e1, e2, pf, pg, hf, hg, hE, -⟩ := expandVars_comp_inv hχ'
  obtain ⟨a, b, a', b', eIR, eL, pf1, pf2, hIR, hL, hE1, -⟩ := expandVars_tensor_inv hf
  obtain ⟨c, d, c', d', eR, eIL, pg1, pg2, hR, hIL, hE2, -⟩ := expandVars_tensor_inv hg
  cases hE1
  obtain ⟨hIRo, haR⟩ := plusIdPortsW_rotSideColours X R ex Cat ws oR hIR
  obtain ⟨hILo, hcL⟩ := plusIdPortsW_rotSideColours X R ex Cat ws oL hIL
  have hab := Expr.IdOnly.eq eIR hIRo
  subst b
  have hcd := Expr.IdOnly.eq eIL hILo
  subst d'
  obtain ⟨hLs, hLg⟩ := plusSideW_crossXFac X R ex Cat ws qp Z P ns oL (fun sp hsp => hS sp (Or.inr hsp)) hL
  obtain ⟨-, hRg⟩ := plusSideW_crossXFac X R ex Cat ws qp Z P ns oR (fun sp hsp => hS sp (Or.inl hsp)) hR
  have hmid : c ++ c' = a ++ b' :=
    (congrArg (fun E : Σ u v, OExpr (plusRD X R ex).signature u v => E.1) hE2).symm
  have hsrc : wP.length + Z.length = a.length + a'.length := by
    have := congrArg (fun E : Σ u v, OExpr (plusRD X R ex).signature u v => E.1.length) hE
    simpa using this
  obtain ⟨hb', lawL⟩ := hLg (by omega)
  have hc : c.length = (rotSideColours Cat oR).length + Z.length := by
    have := congrArg List.length hmid
    simp only [List.length_append] at this
    omega
  obtain ⟨hd, lawR⟩ := hRg hc
  have he0 : (⟨_, _, chiE₀⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) =
      ⟨_, _, Expr.comp (Expr.tensor eIR eL) (castSource hmid (Expr.tensor eR eIL))⟩ :=
    hE.trans (sigma_comp rfl (hE2.trans (Record.Direct.sigma_castSource hmid _).symm))
  have hs1 := sigma_readDropK_rot P he0
  rw [readDropK_rotShape] at hs1
  -- the readers replaced by kind
  have hdr : dropReads Q chiE₀ = readDropK P chiE₀ := dropReads_eq_readDropK Q P chiE₀ hK
  revert h
  rw [hdr]
  intro h
  refine transfer_sigma (fun u v e => ∀ (h : Expr.Untwisted (𝐓𝐋𝐔).σ e) ℓ,
      (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage 𝐈 κ e h) ℓ →
      LayerReads (crossReadsPat Z.length ns) (LiftedLetters.typedImage 𝐈 κ e h) ℓ →
      CrossXFac (𝐥𝐰) (colPos (u.length - Z.length) (fun k => some (ns k))) (strPos Z.length (fun k => some (ns k)))
        (LiftedLetters.typedImage 𝐈 κ e h) ℓ) hs1.symm ?_ h |> fun H ℓ hc hr => by
    have := H ℓ hc hr
    simp only [List.length_append, List.length_map, Nat.add_sub_cancel] at this
    exact this
  intro h' ℓ hc' hr
  have hk : (a ++ a').length - Z.length = a.length + (rotSideColours Cat oL).length := by
    simp only [List.length_append]
    omega
  rw [hk]
  refine plusRotW_crossXFac X R ex _ _ _ _ hmid (idOnly_readDropK P eIR hIRo) (idOnly_readDropK P eIL hILo) κ h'
    (crossReadsPat Z.length ns) _ Z.length _ (by omega) (by omega) (fun hL' => lawL κ hL')
    (fun hR' ℓ' hcR hrR => ?_) ℓ hc' hr
  rw [haR]
  refine lawR _ hR' ℓ' hcR (layerReads_congr (fun j _ => ?_) hrR)
  show crossReadsPat Z.length ns (j + _) = _
  rcases hLs with e | e <;> rw [e]
  · exact crossReadsPat_add_period _ _ _
  · rfl

end Plus

end SymPlGH.Paper.Section14Record
