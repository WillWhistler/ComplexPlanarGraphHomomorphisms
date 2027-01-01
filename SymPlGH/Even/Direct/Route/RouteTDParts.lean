module

public import SymPlGH.Even.Direct.Route.RouteFrameParts
public import SymPlGH.Even.Direct.Route.RoutePasses
public import SymPlGH.Even.Direct.Even.EvenRouteCoactionBank
public import SymPlGH.Even.Direct.Even.EvenLocalPalette
public import SymPlGH.Even.Direct.Even.EvenCouponWords
public import SymPlGH.Even.Direct.TransportDual
public import SymPlGH.Evaluation.Odd.Typed.CoefficientExtendFinite
public import SymPlGH.Problem.Native.NativeOriginalBankRoots

/-!
# The frame parts at the route

Lemmas 13.19, 13.27, 13.28, 14.24, 14.35 and 14.32 and Theorem 12.10, read in the labelled frame of Lemma 14.24.

The letters of the datum of the typed names of the route are placed through the placements of their names
(`routeNamePl`): an old letter at the placement of the name of its key, the strand `A_R` at the rail pin of the shore
`R`, the strand `A_L` and the host at the rail pin of the shore `L`, each moved to the coordinates of its letter. The
passages of the codes through these names are members (`routeName_passMem`), and so are those through the typed
names (`routeTD_name_passMem`), since the typed carrier passes a copy of the class code by the passage of its relabelled
copy, and the copies of the class code are one physical code at the placements of the codes.

The coactions of the typed names are members (`routeTD_name_coactionMem`): the carrier `W` of a tag is read by the
class readers at every copy of the class code (`localCarrierName_coactionMem`), a current, a pad or a field current by
the atoms of the pointed code of its bank (`bankName_coactionMem`), and a rail by the pointed code of its shore at its
root (`railName_coactionMem`), at the root states of the two pointed codes (`rootPoint_mem`). The roots of the copy
scale of the fine width and of the atom lengths of the two roots lie in the field of the datum.

A member up to a nonzero factor of a palette with extended coefficients is a member up to a nonzero factor of the
palette (`scaledMem_coefficientExtend_iff`): every marked operator of the extended palette extends one of the palette.
The palettes with coefficients extended along two maps have the same letters, and their words of ports, numbers of
letters, flat sequences and frame cables agree up to the identification of positions (`paletteWord_coefficientExtend`,
`len_coefficientExtend`, `flat_coefficientExtend`, `frameCable_coefficientExtend`), so the actual elements at a frame
chart are the same for both (`frameStateActOf_coefficientExtend`). So the actual elements of the route frame, read on
the local palette with the coefficients of the datum, are those of the code placements with the coefficients of the
letters (`routeTD_actuals`).

The frame parts of the route (`routeTD_parts`) hold when the coupons of the datum of the typed names are zero or bank
members at the placements of the codes and of the names (`RouteTDCouponsMem`, an instance of
`EvenDatumCore.CouponsZeroOrMem`), with the coefficients of the letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open Matrix SymPlGH SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Even.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open PhysicalFrame

/-! ### Members up to a factor with extended coefficients -/

section Extend

variable {l r : ℕ} {P : Presentation l r} (R' : ResiduePalette P) {E : ExactFieldPresentation}
  (lift : P.field.K →+* E.K) (keep : ∀ z, E.complexEmbedding (lift z) = P.field.complexEmbedding z)

include keep in
/-- **The members up to a factor do not depend on the coefficients** (Theorem 12.10: the record is read in a field
containing the field of the datum): every marked operator of the palette with extended coefficients is the extension
of a marked operator of the palette, whose table is read through the extension, so the scale of a member of the
extended palette moves into the factor; every member of the palette is a member of the extended palette. -/
theorem scaledMem_coefficientExtend_iff {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] (u : Fin a → Bool)
    (v : Fin b → Bool) (p : Fin a → R'.PortCurrent) (q : Fin b → R'.PortCurrent)
    (A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ) (B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ) (M : Matrix J I ℂ) :
    M ∈ (R'.coefficientExtend lift).ScaledMem u v p q A B ↔ M ∈ R'.ScaledMem u v p q A B := by
  constructor
  · rintro ⟨c, hc, ⟨gadget, entry, exit⟩, s, hs, hread⟩
    obtain ⟨g, rfl⟩ := ResidueBoundaryGadget.coefficientExtend_surjective lift gadget
    let G : MarkedRectangularOperator R' u v p q :=
      { gadget := g
        entry := fun i => by
          have h := entry i
          rw [ResidueBoundaryGadget.portCurrent_coefficientExtend] at h
          exact h
        exit := fun i => by
          have h := exit i
          rw [ResidueBoundaryGadget.portCurrent_coefficientExtend] at h
          exact h }
    change (G.coefficientExtend lift).table.map E.complexEmbedding =
      E.complexEmbedding s • (B * (c • M) * Aᴴ) at hread
    have ht : (G.coefficientExtend lift).table.map E.complexEmbedding = G.table.map P.field.complexEmbedding := by
      rw [MarkedRectangularOperator.table_coefficientExtend]
      ext y x
      exact keep (G.table y x)
    have hs' : E.complexEmbedding s ≠ 0 := fun h => hs ((map_eq_zero_iff _ E.complexEmbedding.injective).mp h)
    refine ⟨E.complexEmbedding s * c, mul_ne_zero hs' hc, G, 1, one_ne_zero, ?_⟩
    rw [map_one, one_smul, ← ht, hread]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, ResiduePalette.currentCodeMapBank_coefficientExtend lift keep h⟩

end Extend

section Words

variable {q' : ℕ} {P' : Presentation q' q'} (R' : ResiduePalette P') {E₁ E₂ : ExactFieldPresentation}
  (lift₁ : P'.field.K →+* E₁.K) (lift₂ : P'.field.K →+* E₂.K)

local notation "TWord" => SymPlGH.Decision.Spaces.Word
local notation "TLetter" => SymPlGH.Evaluation.Odd.Typed.Letter

/-- **The typed word of ports does not depend on the coefficients**: the palettes with coefficients extended along two
maps have the same letters, and the same ports give the same word. -/
theorem paletteWord_coefficientExtend : ∀ {n : ℕ} (v : Fin n → TLetter (R'.coefficientExtend lift₁)),
    paletteWord (R := R'.coefficientExtend lift₂) v = paletteWord (R := R'.coefficientExtend lift₁) v
  | 0, _ => rfl
  | _ + 1, v =>
    congrArg (SymPlGH.Decision.Spaces.Word.tensor (.letter (v 0))) (paletteWord_coefficientExtend fun i => v i.succ)

/-- **The number of letters of a word does not depend on the coefficients.** -/
theorem len_coefficientExtend : ∀ W : TWord (TLetter (R'.coefficientExtend lift₁)),
    len (R := R'.coefficientExtend lift₂) W = len (R := R'.coefficientExtend lift₁) W
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => congrArg₂ (· + ·) (len_coefficientExtend X) (len_coefficientExtend Y)

/-- Two concatenations of sequences moved along equalities of lengths. -/
theorem finAppend_heq_of_lengths {α : Type} {m₂ m₁ n₂ n₁ : ℕ} (hm : m₂ = m₁) (hn : n₂ = n₁) {f₂ : Fin m₂ → α}
    {f₁ : Fin m₁ → α} (hf : HEq f₂ f₁) {g₂ : Fin n₂ → α} {g₁ : Fin n₁ → α} (hg : HEq g₂ g₁) :
    HEq (Fin.append f₂ g₂) (Fin.append f₁ g₁) := by
  subst hm hn
  cases hf
  cases hg
  rfl

/-- **The flat sequence of letters of a word does not depend on the coefficients**, up to the identification of the
positions. -/
theorem flat_coefficientExtend : ∀ W : TWord (TLetter (R'.coefficientExtend lift₁)),
    HEq (flat (R := R'.coefficientExtend lift₂) W) (flat (R := R'.coefficientExtend lift₁) W)
  | .empty => HEq.rfl
  | .letter _ => HEq.rfl
  | .tensor X Y => finAppend_heq_of_lengths (len_coefficientExtend R' lift₁ lift₂ X)
      (len_coefficientExtend R' lift₁ lift₂ Y) (flat_coefficientExtend X) (flat_coefficientExtend Y)

/-- A sequence read through a map, moved along an equality of lengths. -/
theorem finComp_heq_of_lengths {α β : Type} {m₂ m₁ : ℕ} (hm : m₂ = m₁) {f₂ : Fin m₂ → α} {f₁ : Fin m₁ → α}
    (hf : HEq f₂ f₁) (g : α → β) : HEq (fun j => g (f₂ j)) (fun j => g (f₁ j)) := by
  subst hm
  cases hf
  rfl

/-- A chart with its coordinates relabelled, moved along an equality of lengths. -/
theorem chart_submatrix_heq {m₂ m₁ : ℕ} {I K : Type} (hm : m₂ = m₁) {A₂ : Matrix (Fin m₂ → Fin q' ⊕ Fin q') I ℂ}
    {A₁ : Matrix (Fin m₁ → Fin q' ⊕ Fin q') I ℂ} (hA : HEq A₂ A₁) (e : K → I) :
    HEq (A₂.submatrix id e) (A₁.submatrix id e) := by
  subst hm
  cases hA
  rfl

/-- The relabelled ordered product of two charts moved along equalities of lengths. -/
theorem orderedProductChart_submatrix_heq {a₂ a₁ b₂ b₁ : ℕ} {I J K : Type} (ha : a₂ = a₁)
    {A₂ : Matrix (Fin a₂ → Fin q' ⊕ Fin q') I ℂ} {A₁ : Matrix (Fin a₁ → Fin q' ⊕ Fin q') I ℂ} (hA : HEq A₂ A₁)
    (hb : b₂ = b₁) {B₂ : Matrix (Fin b₂ → Fin q' ⊕ Fin q') J ℂ} {B₁ : Matrix (Fin b₁ → Fin q' ⊕ Fin q') J ℂ}
    (hB : HEq B₂ B₁) (e : K → I × J) :
    HEq ((orderedProductChart A₂ B₂).submatrix id e) ((orderedProductChart A₁ B₁).submatrix id e) := by
  subst ha hb
  cases hA
  cases hB
  rfl

/-- A chart read on positions moved along two equalities of lengths. -/
theorem chart_cast_heq {n m m' : ℕ} {I : Type} (A : Matrix (Fin n → Fin q' ⊕ Fin q') I ℂ) (h : m = n)
    (h' : m' = n) :
    HEq (A.submatrix (fun z : Fin m → Fin q' ⊕ Fin q' => z ∘ Fin.cast h.symm) id)
      (A.submatrix (fun z : Fin m' → Fin q' ⊕ Fin q' => z ∘ Fin.cast h'.symm) id) := by
  subst h
  subst h'
  rfl

/-- **The frame cable does not depend on the coefficients**: the same slot words give the same frame word, and slot
charts identified up to the positions give frame charts identified up to the positions. -/
theorem frameCable_coefficientExtend : ∀ {N : ℕ} {C : Fin (N + 1) → Type}
    (W : Fin (N + 1) → TWord (TLetter (R'.coefficientExtend lift₁)))
    (χ₂ : ∀ i, Matrix (Fin (len (R := R'.coefficientExtend lift₂) (W i)) → Fin q' ⊕ Fin q') (C i) ℂ)
    (χ₁ : ∀ i, Matrix (Fin (len (R := R'.coefficientExtend lift₁) (W i)) → Fin q' ⊕ Fin q') (C i) ℂ),
    (∀ i, HEq (χ₂ i) (χ₁ i)) →
    frameCableWord (R := R'.coefficientExtend lift₂) W = frameCableWord (R := R'.coefficientExtend lift₁) W ∧
      HEq (frameCableChart (R := R'.coefficientExtend lift₂) W χ₂)
        (frameCableChart (R := R'.coefficientExtend lift₁) W χ₁)
  | 0, _, W, _, _, hχ => ⟨rfl, chart_submatrix_heq (len_coefficientExtend R' lift₁ lift₂ (W 0)) (hχ 0) _⟩
  | _ + 1, _, W, χ₂, χ₁, hχ => by
    obtain ⟨hw, hc⟩ := frameCable_coefficientExtend (fun i => W i.succ) (fun i => χ₂ i.succ) (fun i => χ₁ i.succ)
      (fun i => hχ i.succ)
    exact ⟨congrArg (SymPlGH.Decision.Spaces.Word.tensor (W 0)) hw,
      orderedProductChart_submatrix_heq (len_coefficientExtend R' lift₁ lift₂ (W 0)) (hχ 0)
        ((congrArg (len (R := R'.coefficientExtend lift₂)) hw).trans (len_coefficientExtend R' lift₁ lift₂ _)) hc _⟩

/-- **The frame cable of equal slot words with two coefficient extensions** is one frame word, with frame charts
identified up to the positions. -/
theorem frameCable_coefficientExtend_congr {N : ℕ} {C : Fin (N + 1) → Type}
    {W₂ : Fin (N + 1) → TWord (TLetter (R'.coefficientExtend lift₂))}
    {W₁ : Fin (N + 1) → TWord (TLetter (R'.coefficientExtend lift₁))} (hW : W₂ = W₁)
    {χ₂ : ∀ i, Matrix (Fin (len (W₂ i)) → Fin q' ⊕ Fin q') (C i) ℂ}
    {χ₁ : ∀ i, Matrix (Fin (len (W₁ i)) → Fin q' ⊕ Fin q') (C i) ℂ} (hχ : ∀ i, HEq (χ₂ i) (χ₁ i)) :
    frameCableWord W₂ = frameCableWord W₁ ∧ HEq (frameCableChart W₂ χ₂) (frameCableChart W₁ χ₁) := by
  subst W₁
  exact frameCable_coefficientExtend R' lift₁ lift₂ W₂ χ₂ χ₁ hχ

/-- Members up to a factor at shores, currents and charts moved along equalities of lengths. -/
theorem scaledMem_heq_of_lengths {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) {a₂ a₁ b₂ b₁ : ℕ} {I J : Type}
    [Fintype I] [Fintype J] (ha : a₂ = a₁) (hb : b₂ = b₁) {u₂ : Fin a₂ → Bool} {u₁ : Fin a₁ → Bool} (hu : HEq u₂ u₁)
    {v₂ : Fin b₂ → Bool} {v₁ : Fin b₁ → Bool} (hv : HEq v₂ v₁) {p₂ : Fin a₂ → R.PortCurrent}
    {p₁ : Fin a₁ → R.PortCurrent} (hp : HEq p₂ p₁) {s₂ : Fin b₂ → R.PortCurrent} {s₁ : Fin b₁ → R.PortCurrent}
    (hs : HEq s₂ s₁) {A₂ : Matrix (Fin a₂ → Fin l ⊕ Fin r) I ℂ} {A₁ : Matrix (Fin a₁ → Fin l ⊕ Fin r) I ℂ}
    (hA : HEq A₂ A₁) {B₂ : Matrix (Fin b₂ → Fin l ⊕ Fin r) J ℂ} {B₁ : Matrix (Fin b₁ → Fin l ⊕ Fin r) J ℂ}
    (hB : HEq B₂ B₁) (M : Matrix J I ℂ) :
    M ∈ R.ScaledMem u₂ v₂ p₂ s₂ A₂ B₂ ↔ M ∈ R.ScaledMem u₁ v₁ p₁ s₁ A₁ B₁ := by
  subst ha hb
  cases hu
  cases hv
  cases hp
  cases hs
  cases hA
  cases hB
  rfl

/-- **The actual elements at a frame chart do not depend on the coefficients** (Section 15): at one frame word, with the
frame charts identified up to the positions, the members up to a factor of the palettes with extended coefficients
are those of the palette. -/
theorem frameStateActOf_coefficientExtend
    (keep₁ : ∀ z, E₁.complexEmbedding (lift₁ z) = P'.field.complexEmbedding z)
    (keep₂ : ∀ z, E₂.complexEmbedding (lift₂ z) = P'.field.complexEmbedding z) {T : Type} [Fintype T]
    [DecidableEq T] {k : ℕ} {w₂ : TWord (TLetter (R'.coefficientExtend lift₂))}
    {w₁ : TWord (TLetter (R'.coefficientExtend lift₁))} (hw : w₂ = w₁)
    {χ₂ : Matrix (Fin (len w₂) → Fin q' ⊕ Fin q') T ℂ} {χ₁ : Matrix (Fin (len w₁) → Fin q' ⊕ Fin q') T ℂ}
    (hχ : HEq χ₂ χ₁) (ι : Matrix T (Fin k) ℂ) (z : Fin k → ℂ) :
    frameStateActOf w₂ χ₂ ι z ↔ frameStateActOf w₁ χ₁ ι z := by
  subst w₁
  unfold frameStateActOf
  refine exists_congr fun v => and_congr_left fun _ => ?_
  have hl := len_coefficientExtend R' lift₁ lift₂ w₂
  have hf := flat_coefficientExtend R' lift₁ lift₂ w₂
  exact (scaledMem_coefficientExtend_iff R' lift₂ keep₂ _ _ _ _ _ _ _).trans
    ((scaledMem_heq_of_lengths R' rfl hl HEq.rfl (finComp_heq_of_lengths hl hf Prod.fst) HEq.rfl
      (finComp_heq_of_lengths hl hf Prod.snd) HEq.rfl hχ _).trans
        (scaledMem_coefficientExtend_iff R' lift₁ keep₁ _ _ _ _ _ _ _).symm)

end Words

namespace EvenDatumCore

variable {q' : ℕ} {P' : Presentation q' q'} (R₀' : ResiduePalette P') {L' : ExactFieldPresentation}
  (ι : P'.field.K →+* L'.K) (per : ℕ) {names : List ℕ} {dimOf : ℕ → ℕ}
  (C' : EvenDatumCore L'.K L'.complexEmbedding names dimOf) (f : ℂ → L'.K) (conj : L'.K →+* L'.K)

/-- **The coupons of the datum are zero or bank members** at the placements of the codes and of the names (Lemma 14.35):
the hypothesis of `EvenDatumCore.couponsZeroMem`. -/
def CouponsZeroOrMem (codePl : ∀ s, PortPlacement (localExt R₀' per ι) (C'.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀' per ι) (Fin (dimOf names[i]))) : Prop :=
  ∀ k : Fin C'.coupons, (C'.datum f conj).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
    C'.CouponMem R₀' ι per f conj codePl pl k

end EvenDatumCore

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) {E : ExactFieldPresentation} (lift : D.presentation.field.K →+* E.K)
  (keep : ∀ z, E.complexEmbedding (lift z) = D.presentation.field.complexEmbedding z)

set_option quotPrecheck false in
local notation "RTD" => routeTD X R
set_option quotPrecheck false in
local notation "RDat" => (routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
set_option quotPrecheck false in
local notation "RPal" => localExt D.residuePalette period lift
set_option quotPrecheck false in
local notation "RWord" => SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter RPal)
set_option quotPrecheck false in
local notation "RNames" => typedNames (ClassVariant D DL DR C) (routeKeyData X R).names
set_option quotPrecheck false in
local notation "VFam" => variantFamily D DL DR C X.ex X.opposite X.fixes X.probes (V := ClassVariant D DL DR C)

/-! ### The placements of the names -/

/-- **The placement of the letter of a name of the route** (Lemmas 14.24 and 14.32): an old letter at
the placement of the name of its key; the strand `A_R` at the rail pin of the shore `R`, and `A_L` and the host at the
rail pin of the shore `L`, moved to the coordinates of the letter. -/
def routeNamePl₀ (n : ℕ) (hn : n ∈ (routeKeyData X R).names) :
    PortPlacement (localExt D.residuePalette period lift) (Fin ((routeTable X R).alphabet.dim n)) :=
  if h : n ∈ (routeTable X R).oldLetters then
    routeName_dim_key X R h ▸ keyPlacement D DL DR C period lift keep (routeLetters X) ((routeLetters X).keyOf n)
  else if n = (routeTable X R).L.strandR then
    (railPinLocalPlacement D DR.control period lift keep).conj (physicalChange (routeName_dim_of_not_old X R hn h))
      (physicalChange_iso _) (physicalChange_coiso _)
  else
    (railPinLocalPlacement D DL.control period lift keep).conj (physicalChange (routeName_dim_of_not_old X R hn h))
      (physicalChange_iso _) (physicalChange_coiso _)

/-- **The placements of the typed names of the route**: a typed name at the placement of its name. -/
def routeNamePl (i : Fin (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length) :
    PortPlacement (localExt D.residuePalette period lift)
      (Fin (typedDimOf (routeTable X R).alphabet.dim
        (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[i])) :=
  routeNamePl₀ X R lift keep _ (name_mem_of_mem_typedNames _ (List.getElem_mem _))

/-! ### The passages through the names -/

/-- **The passages of the codes through the labelled name of a key are members** (Section 14 and Lemma 14.24), in both
orientations, at the placement of the name of the key and at its genuine mate: the passages of the labelled name are
those of the name of the key. -/
theorem routeKeyName_passMem (k : EntranceTableKey D period phasePeriod DL DR) (o : Bool) (t : (routeTD X R).sorts) :
    PassMem (routeCodePl X R lift keep t)
      (cond o (keyPlacement D DL DR C period lift keep (routeLetters X) k).mate
        (keyPlacement D DL DR C period lift keep (routeLetters X) k))
      (((routeKeyLabelledName X k).carrier o).pass t) := by
  have h := keyName_passMem D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep
    X.finite X.fixed period lift keep (routeLetters X) X.colR X.colL k o t
  rcases k with ((tag | x | y) | ⟨_ | _, a, c⟩ | (⟨x, u⟩ | ⟨y, u⟩)) <;> cases o <;> exact h

/-- The passages through a labelled name moved along equalities, at the moved placement. -/
theorem passMem_cast_name {m m' : ℕ} (hm : m = m') {σ σ' : Equiv.Perm (ClassVariant D DL DR C)}
    {s₀ s₀' : LocalCode (ClassVariant D DL DR C)} (hσ : σ = σ') (hs : s₀ = s₀')
    (N : LabelledName (routeCodes X) m σ s₀) (P : PortPlacement (localExt D.residuePalette period lift) (Fin m))
    (h : ∀ o (t : (routeTD X R).sorts), PassMem (routeCodePl X R lift keep t) (cond o P.mate P) ((N.carrier o).pass t))
    (o : Bool) (t : (routeTD X R).sorts) :
    PassMem (routeCodePl X R lift keep t) (cond o (hm ▸ P).mate (hm ▸ P)) (((N.cast hm hσ hs).carrier o).pass t) := by
  subst hm hσ hs
  exact h o t

/-- **The passages of the codes through the names of the route are members** (Section 14 and Lemmas 14.24 and 14.37), in
both orientations, at the placement of the name and at its genuine mate. -/
theorem routeName_passMem (n : ℕ) (hn : n ∈ (routeKeyData X R).names) (o : Bool) (t : (routeTD X R).sorts) :
    PassMem (routeCodePl X R lift keep t)
      (cond o (routeNamePl₀ X R lift keep n hn).mate (routeNamePl₀ X R lift keep n hn))
      (((routeLabelledName X R n hn).carrier o).pass t) := by
  unfold routeNamePl₀ routeLabelledName
  split_ifs with h hR
  · exact passMem_cast_name X R lift keep _ _ _ _ _ (routeKeyName_passMem X R lift keep _) o t
  · refine passMem_cast_name X R lift keep rfl _ _ _ _ (fun o t => ?_) o t
    have h' := railRName_passMem D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep
      X.finite X.fixed period lift keep X.colR (routeName_dim_of_not_old X R hn h) o t
    cases o <;> exact h'
  · refine passMem_cast_name X R lift keep rfl _ _ _ _ (fun o t => ?_) o t
    have h' := railLName_passMem D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep
      X.finite X.fixed period lift keep X.colL (routeName_dim_of_not_old X R hn h) o t
    cases o <;> exact h'

/-- **The passages of the codes through the typed names of the route are members** (Lemma 14.24):
the typed name at the lift `l` passes a copy of the class code by the passage of its relabelled copy, and the copies
of the class code are one physical code at the placements of the codes. -/
theorem routeTD_name_passMem (i : Fin (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length)
    (o : Bool) (s : (routeTD X R).sorts) :
    PassMem (routeCodePl X R lift keep s) (cond o (routeNamePl X R lift keep i).mate (routeNamePl X R lift keep i))
      (((routeTD X R).carrier i o).pass s) := by
  have hn : (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[i]).1 ∈
      (routeKeyData X R).names := name_mem_of_mem_typedNames (ClassVariant D DL DR C) (List.getElem_mem i.isLt)
  obtain ⟨μ, hcar⟩ : ∃ μ : Equiv.Perm (ClassVariant D DL DR C),
      (routeTD X R).carrier i o = globalCarrier ((routeLabelledName X R _ hn).carrier o) μ :=
    ⟨_, LabelledName.typed_carrier _ _ o⟩
  have key := routeName_passMem X R lift keep _ hn o
  rw [hcar]
  rcases s with v | b
  · rw [globalCarrier_pass_inl]
    exact key (.inl (μ v))
  · rw [globalCarrier_pass_inr]
    exact key (.inr b)

/-- **The passages of the codes through the letters of the datum of the typed names are members** at the placements
of the codes and of the letters (the input `hP` of the frame parts). -/
theorem routeTD_letterPass_mem (a : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length))
    (s : (routeTD X R).sorts) :
    ((routeTD X R).letterCarrier a).pass s ∈ (localExt D.residuePalette period lift).currentCodeMapBank
      (Fin.append (shores (routeCodePl X R lift keep s).word)
        (shores ((routeTD X R).letterPlacement (routeNamePl X R lift keep) a).word))
      (Fin.append (shores ((routeTD X R).letterPlacement (routeNamePl X R lift keep) a).word)
        (shores (routeCodePl X R lift keep s).word))
      (Fin.append (currents (routeCodePl X R lift keep s).word)
        (currents ((routeTD X R).letterPlacement (routeNamePl X R lift keep) a).word))
      (Fin.append (currents ((routeTD X R).letterPlacement (routeNamePl X R lift keep) a).word)
        (currents (routeCodePl X R lift keep s).word))
      (orderedProductChart (routeCodePl X R lift keep s).wordChart
        ((routeTD X R).letterPlacement (routeNamePl X R lift keep) a).wordChart)
      (orderedProductChart ((routeTD X R).letterPlacement (routeNamePl X R lift keep) a).wordChart
        (routeCodePl X R lift keep s).wordChart) :=
  (routeTD X R).codePass_word_of_names (routeCodePl X R lift keep) (routeNamePl X R lift keep)
    (fun i o s => routeTD_name_passMem X R lift keep i o s) a s

/-! ### The coactions of the names -/

variable (rootW : D.presentation.field.K)
  (readW : D.presentation.field.complexEmbedding rootW = balancedCopyScale C.fine.width)
  (rootL : D.presentation.field.K) (readL : D.presentation.field.complexEmbedding rootL = L.codeAtomLength DL.root)
  (rootR : D.presentation.field.K) (readR : D.presentation.field.complexEmbedding rootR = T.codeAtomLength DR.root)

include readW readL readR in
/-- **The coactions of the two orientations of the typed name of a key are members**
(Lemmas 14.24 and 14.32): at the copy
of its reading code at every lift, at the placement of the name of the key and at its genuine mate.
The carrier `W` of a tag is read by the class readers at every copy of the class code; a current, a pad or a field
current by the atoms of the pointed code of its bank at the root state of that code. -/
theorem routeKeyName_coactionMem (k : EntranceTableKey D period phasePeriod DL DR)
    (l : Equiv.Perm (ClassVariant D DL DR C)) (o : Bool) :
    CoactionMem (ExchangeFamily.localPlacement VFam period lift keep (((routeKeyLabelledName X k).typed l).sort o))
      (cond o (keyPlacement D DL DR C period lift keep (routeLetters X) k).mate
        (keyPlacement D DL DR C period lift keep (routeLetters X) k))
      (((routeKeyLabelledName X k).typed l).reader o).proj := by
  have tagW := fun tag => localCarrierName_coactionMem D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left
    X.right X.conjK X.keep X.finite tag (anchor_of_column (opposite := X.opposite) X.colR)
    (anchor_of_column (opposite := X.opposite) X.colL) (tableProbeR D DL DR C X.fixed (nativeSourceOne C.large)) X.colR
    X.colL lift keep rootW readW
  have bankL := fun x {n : ℕ} => bankName_coactionMem D VFam X.M X.edge X.left X.right X.conjK X.keep X.finite DL
    (localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed) period lift keep x (.inr false) (Equiv.refl _)
    DL.root (localProbeL_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
    (localFlipsL D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite X.colL)
    (rootPoint_mem DL rootL readL) (n := n)
  have bankR := fun y {n : ℕ} => bankName_coactionMem D VFam X.M X.edge X.left X.right X.conjK X.keep X.finite DR
    (localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed) period lift keep y (.inr true) (Equiv.refl _)
    DR.root (localProbeR_vacuum D DL DR C X.ex X.opposite X.fixes X.probes X.fixed)
    (localFlipsR D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite X.colR)
    (rootPoint_mem DR rootR readR) (n := n)
  rcases k with ((tag | x | y) | ⟨_ | _, a, c⟩ | (⟨x, u⟩ | ⟨y, u⟩))
  · cases o <;> exact tagW tag (l⁻¹ (sourceVariant D DL DR C tag.start))
      (letterChange (routeLetters X) (.inl (.inl tag))) (letterChange_iso (routeLetters X) _)
      (letterChange_coiso (routeLetters X) _) _
  · cases o <;> exact bankL x (letterChange (routeLetters X) (.inl (.inr (.inl x))))
      (letterChange_iso (routeLetters X) _) (letterChange_coiso (routeLetters X) _) _
  · cases o <;> exact bankR y (letterChange (routeLetters X) (.inl (.inr (.inr y))))
      (letterChange_iso (routeLetters X) _) (letterChange_coiso (routeLetters X) _) _
  · cases o <;> exact bankL DL.identityBankLabel (letterChange (routeLetters X) (.inr (.inl (false, a, c))))
      (letterChange_iso (routeLetters X) _) (letterChange_coiso (routeLetters X) _) _
  · cases o <;> exact bankR DR.identityBankLabel (letterChange (routeLetters X) (.inr (.inl (true, a, c))))
      (letterChange_iso (routeLetters X) _) (letterChange_coiso (routeLetters X) _) _
  · cases o <;> exact bankL x (letterChange (routeLetters X) (.inr (.inr (.inl (x, u)))))
      (letterChange_iso (routeLetters X) _) (letterChange_coiso (routeLetters X) _) _
  · cases o <;> exact bankR y (letterChange (routeLetters X) (.inr (.inr (.inr (y, u)))))
      (letterChange_iso (routeLetters X) _) (letterChange_coiso (routeLetters X) _) _

/-- The coactions of a typed labelled name moved along equalities, at the moved placement. -/
theorem coactionMem_cast_name {m m' : ℕ} (hm : m = m') {σ σ' : Equiv.Perm (ClassVariant D DL DR C)}
    {s₀ s₀' : LocalCode (ClassVariant D DL DR C)} (hσ : σ = σ') (hs : s₀ = s₀')
    (N : LabelledName (routeCodes X) m σ s₀) (P : PortPlacement (localExt D.residuePalette period lift) (Fin m))
    (h : ∀ (l : Equiv.Perm (ClassVariant D DL DR C)) (o : Bool),
      CoactionMem (ExchangeFamily.localPlacement VFam period lift keep ((N.typed l).sort o)) (cond o P.mate P)
        ((N.typed l).reader o).proj)
    (l : Equiv.Perm (ClassVariant D DL DR C)) (o : Bool) :
    CoactionMem (ExchangeFamily.localPlacement VFam period lift keep (((N.cast hm hσ hs).typed l).sort o))
      (cond o (hm ▸ P).mate (hm ▸ P)) (((N.cast hm hσ hs).typed l).reader o).proj := by
  subst hm hσ hs
  exact h l o

/-- An old letter is placed and labelled through its key. -/
theorem routeName_old {n : ℕ} (hn : n ∈ (routeKeyData X R).names) (h : n ∈ (routeTable X R).oldLetters) :
    routeNamePl₀ X R lift keep n hn =
        routeName_dim_key X R h ▸ keyPlacement D DL DR C period lift keep (routeLetters X) ((routeLetters X).keyOf n) ∧
      routeLabelledName X R n hn = (routeKeyLabelledName X ((routeLetters X).keyOf n)).cast (routeName_dim_key X R h)
        ((tablePerm_index_routeKey X _).symm.trans
          (congrArg (fun m => tablePerm D DL DR C X.fixed X.finite (m, false)) ((routeLetters X).index_keyOf h)))
        (routeNameSort_old X h).symm :=
  ⟨dite_eq_left h, dite_eq_left h⟩

/-- The strand `A_R` is placed at the rail pin of the shore `R` and labelled as the rail of that shore. -/
theorem routeName_strandR {n : ℕ} (hn : n ∈ (routeKeyData X R).names) (h : n ∉ (routeTable X R).oldLetters)
    (hR : n = (routeTable X R).L.strandR) :
    routeNamePl₀ X R lift keep n hn = (railPinLocalPlacement D DR.control period lift keep).conj
        (physicalChange (routeName_dim_of_not_old X R hn h)) (physicalChange_iso _) (physicalChange_coiso _) ∧
      routeLabelledName X R n hn = (rightRailLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M
        X.edge X.left X.right X.conjK X.keep X.finite (localFlipsR D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge
          X.left X.right X.conjK X.keep X.finite X.colR) (physicalChange (routeName_dim_of_not_old X R hn h))
        (physicalChange_iso _) (physicalChange_coiso _)).cast rfl (tablePerm_of_not_old X h false).symm
        (routeNameSort_strandR X h hR).symm :=
  ⟨(dite_eq_right h).trans (ite_eq_left hR), (dite_eq_right h).trans (dite_eq_left hR)⟩

/-- The strand `A_L` and the host are placed at the rail pin of the shore `L` and labelled as the rail of that
shore. -/
theorem routeName_strandL {n : ℕ} (hn : n ∈ (routeKeyData X R).names) (h : n ∉ (routeTable X R).oldLetters)
    (hR : n ≠ (routeTable X R).L.strandR) :
    routeNamePl₀ X R lift keep n hn = (railPinLocalPlacement D DL.control period lift keep).conj
        (physicalChange (routeName_dim_of_not_old X R hn h)) (physicalChange_iso _) (physicalChange_coiso _) ∧
      routeLabelledName X R n hn = (leftRailLabelledName D DL DR C X.ex X.opposite X.fixes X.probes X.fixed X.M
        X.edge X.left X.right X.conjK X.keep X.finite (localFlipsL D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge
          X.left X.right X.conjK X.keep X.finite X.colL) (physicalChange (routeName_dim_of_not_old X R hn h))
        (physicalChange_iso _) (physicalChange_coiso _)).cast rfl (tablePerm_of_not_old X h false).symm
        (routeNameSort_strandL X h hR).symm :=
  ⟨(dite_eq_right h).trans (ite_eq_right hR), (dite_eq_right h).trans (dite_eq_right hR)⟩

include readW readL readR in
/-- **The coactions of the two orientations of the typed names of the route are members**
(Lemmas 14.24, 14.32 and 14.37),
at the copy of the reading code at every lift, at the placement of the name and at its genuine
mate: an old letter is the name of its key, a rail is read by the pointed code of its shore at its root. -/
theorem routeName_coactionMem (n : ℕ) (hn : n ∈ (routeKeyData X R).names) (l : Equiv.Perm (ClassVariant D DL DR C))
    (o : Bool) :
    CoactionMem (ExchangeFamily.localPlacement VFam period lift keep (((routeLabelledName X R n hn).typed l).sort o))
      (cond o (routeNamePl₀ X R lift keep n hn).mate (routeNamePl₀ X R lift keep n hn))
      (((routeLabelledName X R n hn).typed l).reader o).proj := by
  by_cases h : n ∈ (routeTable X R).oldLetters
  · obtain ⟨e₁, e₂⟩ := routeName_old X R lift keep hn h
    rw [e₁, e₂]
    exact coactionMem_cast_name X lift keep (routeName_dim_key X R h) _ _ _ _
      (routeKeyName_coactionMem X lift keep rootW readW rootL readL rootR readR ((routeLetters X).keyOf n)) l o
  by_cases hR : n = (routeTable X R).L.strandR
  · obtain ⟨e₁, e₂⟩ := routeName_strandR X R lift keep hn h hR
    rw [e₁, e₂]
    refine coactionMem_cast_name X lift keep rfl _ _ _ _ (fun l o => ?_) l o
    cases o <;> exact railName_coactionMem D VFam X.M X.edge X.left X.right X.conjK X.keep X.finite DR.control
      (localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed) period lift keep (.inr true) DR.root
      (localFlipsR D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite X.colR)
      (rootPoint_mem DR rootR readR) (physicalChange (routeName_dim_of_not_old X R hn h)) (physicalChange_iso _)
      (physicalChange_coiso _) _
  · obtain ⟨e₁, e₂⟩ := routeName_strandL X R lift keep hn h hR
    rw [e₁, e₂]
    refine coactionMem_cast_name X lift keep rfl _ _ _ _ (fun l o => ?_) l o
    cases o <;> exact railName_coactionMem D VFam X.M X.edge X.left X.right X.conjK X.keep X.finite DL.control
      (localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed) period lift keep (.inr false) DL.root
      (localFlipsL D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite X.colL)
      (rootPoint_mem DL rootL readL) (physicalChange (routeName_dim_of_not_old X R hn h)) (physicalChange_iso _)
      (physicalChange_coiso _) _

include readW readL readR in
/-- **The coactions of the letters of the typed names are members** at the placements of the codes and of the names
(the input `name` of the frame parts): the typed name at a lift is read by the readers of its name at the copy of its
reading code at the lift. -/
theorem routeTD_name_coactionMem (i : Fin (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length)
    (o : Bool) :
    CoactionMem (routeCodePl X R lift keep ((routeTD X R).letterSort i o))
      (cond o (routeNamePl X R lift keep i).mate (routeNamePl X R lift keep i)) ((routeTD X R).reader i o).proj :=
  routeName_coactionMem X R lift keep rootW readW rootL readL rootR readR
    (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[i]).1
    (name_mem_of_mem_typedNames (ClassVariant D DL DR C) (List.getElem_mem i.isLt))
    (typedLift (ClassVariant D DL DR C)
      (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[i]).2)
    o

/-! ### The other inputs -/

include X keep in
/-- **The identity of the empty word is a member** of the local palette with extended coefficients (Lemma 14.24): the
counit of the pointed code `Q_L` after its unit. -/
theorem routeEmptyWire : (1 : Matrix Unit Unit ℂ) ∈ (localExt D.residuePalette period lift).currentCodeMapBank
    (shores (.empty : RWord)) (shores (.empty : RWord)) (currents (.empty : RWord)) (currents (.empty : RWord))
    (emptyChart q) (emptyChart q) :=
  ExchangeFamily.localExt_emptyWire (F := VFam) period lift keep X.M X.edge X.left X.right X.conjK X.keep (.inr false)
    (localCodeUnit_mem D DL DR C X.ex X.opposite X.fixes X.probes X.fixed (.inr false))

/-- **The actual elements of the route frame are those of the code placements** (Section 15): the member
frame states of the frame cable of the local codes up to nonzero factors are the same on the local palette with the
coefficients of the datum and with the coefficients extended along `lift`, since the codes have the same words and
charts on both. -/
theorem routeFrameStateAct_iff (z : Fin (routeRank X) → ℂ) :
    frameStateAct (routeSort X) (routeResolution X)
        (fun s => (ExchangeFamily.localPlacement VFam period (RingHom.id D.presentation.field.K) (fun _ => rfl)
          s).word)
        (fun s => (ExchangeFamily.localPlacement VFam period (RingHom.id D.presentation.field.K) (fun _ => rfl)
          s).wordChart) z ↔
      frameStateAct (routeSort X) (routeResolution X)
        (fun s => (ExchangeFamily.localPlacement VFam period lift keep s).word)
        (fun s => (ExchangeFamily.localPlacement VFam period lift keep s).wordChart) z := by
  have hW : (fun i => (ExchangeFamily.localPlacement VFam period lift keep (routeSort X i)).word) =
      fun i => (ExchangeFamily.localPlacement VFam period (RingHom.id D.presentation.field.K) (fun _ => rfl)
        (routeSort X i)).word :=
    funext fun i => paletteWord_coefficientExtend (D.residuePalette.phaseLoosened period)
      (RingHom.id D.presentation.field.K) lift _
  have hχ : ∀ i, HEq (ExchangeFamily.localPlacement VFam period lift keep (routeSort X i)).wordChart
      (ExchangeFamily.localPlacement VFam period (RingHom.id D.presentation.field.K) (fun _ => rfl)
        (routeSort X i)).wordChart :=
    fun i => chart_cast_heq (ExchangeFamily.localPlacement VFam period lift keep (routeSort X i)).chart
      (ExchangeFamily.localPlacement VFam period lift keep (routeSort X i)).len_word
      (ExchangeFamily.localPlacement VFam period (RingHom.id D.presentation.field.K) (fun _ => rfl)
        (routeSort X i)).len_word
  obtain ⟨hw, hc⟩ := frameCable_coefficientExtend_congr (D.residuePalette.phaseLoosened period)
    (RingHom.id D.presentation.field.K) lift hW hχ
  exact (frameStateActOf_coefficientExtend (D.residuePalette.phaseLoosened period) (RingHom.id D.presentation.field.K)
    lift (fun _ => rfl) keep hw hc _ z).symm

/-- **The actuals of the typed datum are those of the code placements** (the input `hact` of the frame parts): the
actual elements of the route frame, read with the coefficients of the datum, at the placements of the codes with the
coefficients extended along `lift`. -/
theorem routeTD_actuals
    (pl : ∀ i : Fin (RNames).length, PortPlacement RPal (Fin (typedDimOf (routeTable X R).alphabet.dim (RNames)[i])))
    (emptyWire : (1 : Matrix Unit Unit ℂ) ∈ (RPal).currentCodeMapBank (shores (.empty : RWord))
      (shores (.empty : RWord)) (currents (.empty : RWord)) (currents (.empty : RWord)) (emptyChart q)
      (emptyChart q)) :
    ActualsOfPlacement (RDat) (RTD).family (RTD).sort (RTD).resolution
      (placementOfPorts (RDat) (RTD).family (routeCodePl X R lift keep) ((RTD).letterPlacement pl) emptyWire)
      (RTD).actuals :=
  routeFrameStateAct_iff X lift keep

/-- **The typed names of the route have positive dimension**: an old letter has the dimension of the letter of its key,
which is positive, and a physical letter the dimension `q`. -/
theorem routeTD_dim_pos (i : Fin (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length) :
    0 < typedDimOf (routeTable X R).alphabet.dim (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[i] := by
  have hn : (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[i]).1 ∈
      (routeKeyData X R).names := name_mem_of_mem_typedNames (ClassVariant D DL DR C) (List.getElem_mem i.isLt)
  unfold typedDimOf
  by_cases h : (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[i]).1 ∈
      (routeTable X R).oldLetters
  · rw [← routeName_dim_key X R h]
    exact (routeLetters X).dim_pos _ (((routeLetters X).mem_oldLetters _).mpr ⟨_, rfl⟩)
  · rw [routeName_dim_of_not_old X R hn h]
    exact Fin.pos (Classical.arbitrary (Fin q))

/-! ### The frame parts -/

/-- **The coupons of the datum of the typed names of the route are zero or bank members** (Lemma 14.35) at the
placements of the codes and of the names, on the local palette with the coefficients of the letters. -/
def RouteTDCouponsMem : Prop :=
  (routeTD X R).CouponsZeroOrMem D.residuePalette (routeLetters X).ι period (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeCodePl X R (routeLetters X).ι (routeLetters X).ι_emb)
    (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb)

/-- **The frame parts of the route** (Lemmas 13.19, 14.24 and 14.35): when the coupons of the datum of
the typed names are zero or bank members, the code legs of the datum on its slots have a physical frame with its
closure, its top wiring, finitely many rays of diagrams at every boundary, and the realization of the labelled twisted
resolutions, at a finite raw type of the cyclic presentation; the codes and the names are placed on the local palette
with the coefficients of the letters. -/
theorem routeTD_parts (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : RouteTDCouponsMem X R) :
    0 < (RDat).slotWidth ∧ ∃ PF : PhysicalFrame (RDat) (RDat).slotWidth,
      PhysicalClosure PF (routeTD_laws X R) (RecordCodeLegs.ofSlots (RDat) (le_refl _) (routeTD_laws X R)) ∧
        TopWiring PF ∧
        (∀ (s t : SymPlGH.Evaluation.Odd.Record.Shape (RDat).letters) (a : PF.Attach s) (b : PF.Attach t),
          (projectiveRay ℂ '' Set.range
            (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite) ∧
        TwistClosure (RecordCodeLegs.ofSlots (RDat) (le_refl _) (routeTD_laws X R)) (routeTwist X R)
          (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
          PF := by
  obtain ⟨rootL, rootR, rootW, readL, readR, readW⟩ := D.exists_originalBankRootCoefficients DL DR C X.fixed
  exact routeTD_parts_of_names_twist_slots X R (routeLetters X).ι (routeLetters X).ι_emb
    (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb)
    (routeEmptyWire X (routeLetters X).ι (routeLetters X).ι_emb)
    (fun s => ExchangeFamily.localMul_mem VFam period (routeLetters X).ι (routeLetters X).ι_emb X.M X.edge X.left
      X.right X.conjK X.keep s)
    (fun s t => ExchangeFamily.localCross_mem VFam period (routeLetters X).ι (routeLetters X).ι_emb s t)
    (fun s => ExchangeFamily.localUnit_mem VFam period (routeLetters X).ι (routeLetters X).ι_emb s
      (localCodeUnit_mem D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s))
    (fun s => ExchangeFamily.localComul_mem VFam period (routeLetters X).ι (routeLetters X).ι_emb s)
    (fun s => ExchangeFamily.localCounit_mem VFam period (routeLetters X).ι (routeLetters X).ι_emb X.M X.edge X.left
      X.right X.conjK X.keep s (localCodeUnit_mem D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s))
    (localExt_adjointClosed period (routeLetters X).ι (routeLetters X).ι_emb X.M X.edge X.left X.right
      (starRingEnd (routeLetters X).K.K) (routeLetters X).star_emb)
    (routeTD_letterPass_mem X R (routeLetters X).ι (routeLetters X).ι_emb)
    (routeTD_name_coactionMem X R (routeLetters X).ι (routeLetters X).ι_emb rootW readW rootL readL rootR readR)
    (routeTDPoint X R)
    (EvenDatumCore.couponsZeroMem D.residuePalette (routeLetters X).ι period (routeTD X R)
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routeCodePl X R (routeLetters X).ι (routeLetters X).ι_emb)
      (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb)
      (routeEmptyWire X (routeLetters X).ι (routeLetters X).ι_emb) (routeTD_rangeSection X R) (routeTD_dim_pos X R)
      hcoupon)
    (routeTD_actuals X R (routeLetters X).ι (routeLetters X).ι_emb _ _)
    (fun X' Y' => typedPaletteFiniteType_coefficientExtend Cp finite (routeLetters X).ι (routeLetters X).ι_emb X' Y')

end Route

end SymPlGH.Record.Direct
