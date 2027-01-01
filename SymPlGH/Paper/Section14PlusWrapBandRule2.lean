module

public import SymPlGH.Paper.Section14PlusWrapGateInj
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Bands
public import SymPlGH.Paper.Section14PlusKeyDiscWrap

/-!
# (14.wrap) along a band: a whole string wrapping a disc (Lemma 14.51, proof of Lemma 14.36, Rule 2)

When a whole string `Xs = x₁ ⋯ x_k` wraps a disc `Y`, Rule 2 is applied once for each letter, from the outside in
(`bandX_stationRow_step`, `bandX_stationRow_one`): at each letter the value is `Ω` of the gate of the letter (the read
cup of the letter beside the empty identity, then the identities of the letter and its dual) at the value of the wrap by
the rest of the band. When at every letter the two reader numbers of the cup are the number of the right end and the
number of the left end moved back by the list of the disc inside is that number too (`PlusBandSlots`), each `Ω` is
injective on the space `𝓜` in which the value inside lies (`plusGate1_injOn`), and so by induction along the band
the value of the wrap does not vanish exactly when the value of `Y` at its lift past the right letters and the station
reached through their matchings does not (`plusBand_ne_zero_iff`; (14.wrap)).

* `plusBandRC`: the read cup of a letter in the signature with mirrors;
* `ne_zero_iff_of_injOn_mem`: an injective linear map on a subspace kills no nonzero vector of it;
* `PlusBandSlots`: the slots at the two ends of every letter of a band;
* `plusBand_one_ne_zero_iff`, `plusBand_step_ne_zero_iff`: (14.wrap) at one letter of a band;
* `plusBand_ne_zero_iff`: **(14.wrap) along a band**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

theorem SymPlGH.Paper.Section14Record.ne_zero_iff_of_injOn_mem {K V : Type} [Field K] [AddCommGroup V]
    [Module K V] (Ω : V →ₗ[K] V) (Sp : Submodule K V) {y : V} (hy : y ∈ Sp) (hinj : Set.InjOn Ω Sp) :
    Ω y ≠ 0 ↔ y ≠ 0 :=
  ⟨fun h h0 => h (by rw [h0, map_zero]), fun h h0 => h (hinj hy Sp.zero_mem (h0.trans (map_zero Ω).symm))⟩

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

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

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)



/-- The left letter of a band. -/
local notation "𝐟𝐚" => plusLo X R ex
/-- The right letter of a band. -/
local notation "𝐟𝐛" => fun x => plusLo X R ex (dualLetter x)
/-- The typed datum. -/
local notation "𝐓𝐃" => plusTDatum X R ex

/-- **The read cup of a letter in the signature with mirrors.** -/
abbrev plusBandRC (x : Letter) :
    Expr (plusRD X R ex).withMirrors.signature [] [plusLo X R ex x, plusLo X R ex (dualLetter x)] :=
  (plusRD X R ex).toMirrors (plusRC X R ex x)

/-- The wrap by a band in the signature with mirrors. -/
local notation "𝐁" => bandX (fa := plusLo X R ex) (fb := fun x => plusLo X R ex (dualLetter x)) (plusBandRC X R ex)

/-- **The slots at the two ends of every letter of a band** (Lemma 14.51, at each letter from the outside in): the
numbers of the left letters at `fL`, of the right letters at `fR` (from the outside in); at each letter the matching
of the dual letter at the number `j` of the right end is defined, the number of the left end moved back by the list
of the disc inside (the wrap by the rest of the band, or `Y` at the last letter) is `j`, and the two readers of the cup
of the gate read `j`. -/
def PlusBandSlots {w : List (Fin (plusRD X R ex).letters)} (Y : Expr (plusRD X R ex).withMirrors.signature [] w) :
    (Xs : List Letter) → Equiv.Perm (ClassVariant D DL DR C) → (fL fR : ℕ → ∀ a, Fin ((𝐫𝐝) a)) →
      Fin (plusML X R ex).blocks → Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) (𝐁 Xs Y) → Prop
  | [], _, _, _, _, _ => True
  | [x], ρ, fL, fR, c, μ =>
      ((plusML X R ex).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐟𝐛 x] ρ) (𝐟𝐛 x) (fR 0 (𝐟𝐛 x))] c).isSome ∧
      ((𝐓𝐃).readerAct (Expr.top Y (bandInner (plusBandRC X R ex) [x] Y μ))⁻¹
          ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [𝐟𝐚 x] (leftLift (𝐓𝐋𝐔).σ (w ++ [𝐟𝐛 x]) ρ)) (𝐟𝐚 x))
          (finCongr ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐟𝐚 x] (leftLift (𝐓𝐋𝐔).σ (w ++ [𝐟𝐛 x]) ρ)) (𝐟𝐚 x)).symm
            (fL 0 (𝐟𝐚 x)))).val = (fR 0 (𝐟𝐛 x)).val ∧
      valsAt (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x))
        (bandGate1 (𝐓𝐋𝐔) (plusAct X R ex)
          (plusBandRC X R ex) ρ x Y μ) 13 = (fR 0 (𝐟𝐛 x)).val ∧
      valsAt (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x))
        (bandGate1 (𝐓𝐋𝐔) (plusAct X R ex)
          (plusBandRC X R ex) ρ x Y μ) 16 = (fR 0 (𝐟𝐛 x)).val
  | x :: x' :: Xs, ρ, fL, fR, c, μ =>
      ((plusML X R ex).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐟𝐛 x] ρ) (𝐟𝐛 x) (fR 0 (𝐟𝐛 x))] c).isSome ∧
      ((𝐓𝐃).readerAct (Expr.top (𝐁 (x' :: Xs) Y)
            (bandNext (laws := plusTD_laws X R ex) (mat := 𝐦) (A := plusTwist X R ex) (𝐓𝐋𝐔) (plusAct X R ex)
              (plusBandRC X R ex) ρ x x' Xs Y μ))⁻¹
          ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [𝐟𝐚 x] (leftLift (𝐓𝐋𝐔).σ
            ((bandLeftW (𝐟𝐚) (x' :: Xs) ++ (w ++ bandRightW (𝐟𝐛) (x' :: Xs))) ++ [𝐟𝐛 x]) ρ)) (𝐟𝐚 x))
          (finCongr ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐟𝐚 x] (leftLift (𝐓𝐋𝐔).σ
            ((bandLeftW (𝐟𝐚) (x' :: Xs) ++ (w ++ bandRightW (𝐟𝐛) (x' :: Xs))) ++ [𝐟𝐛 x]) ρ)) (𝐟𝐚 x)).symm
            (fL 0 (𝐟𝐚 x)))).val = (fR 0 (𝐟𝐛 x)).val ∧
      valsAt (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x))
        (bandFull (laws := plusTD_laws X R ex) (mat := 𝐦) (A := plusTwist X R ex) (𝐓𝐋𝐔) (plusAct X R ex)
          (plusBandRC X R ex) ρ x x' Xs Y μ).2.1 13 = (fR 0 (𝐟𝐛 x)).val ∧
      valsAt (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x))
        (bandFull (laws := plusTD_laws X R ex) (mat := 𝐦) (A := plusTwist X R ex) (𝐓𝐋𝐔) (plusAct X R ex)
          (plusBandRC X R ex) ρ x x' Xs Y μ).2.1 16 = (fR 0 (𝐟𝐛 x)).val ∧
      PlusBandSlots Y (x' :: Xs) (leftLift (𝐓𝐋𝐔).σ [𝐟𝐛 x] ρ) (fun k => fL (k + 1)) (fun k => fR (k + 1))
        (bandNextStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := plusML X R ex) ρ ⟨𝐟𝐛 x, fR 0 (𝐟𝐛 x)⟩ c)
        (bandNext (laws := plusTD_laws X R ex) (mat := 𝐦) (A := plusTwist X R ex) (𝐓𝐋𝐔) (plusAct X R ex)
          (plusBandRC X R ex) ρ x x' Xs Y μ)

set_option maxHeartbeats 4000000 in
/-- **(14.wrap) at the last letter of a band** (Lemma 14.51): at consistent labels, the letters being lines, at
matching slots the value of the wrap by the letter does not vanish exactly when the value of `Y` at the image `c₂` of
the station under the matching of the dual letter does not. -/
theorem plusBand_one_ne_zero_iff (x : Letter) {w : List (Fin (plusRD X R ex).letters)}
    (Y : Expr (plusRD X R ex).withMirrors.signature [] w) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (μ : Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) (𝐁 [x] Y))
    (hc : (𝐓𝐃).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ (𝐁 [x] Y) μ)
    (i : Fin ((𝐫𝐝) (𝐟𝐚 x))) (j : Fin ((𝐫𝐝) (𝐟𝐛 x))) (tX : TSel (𝐫𝐝)) (htX : tX.letters = w)
    (hx : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐟𝐚 x)))
    (hx' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐟𝐛 x)))
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ([⟨𝐟𝐚 x, i⟩] ++ (tX ++ [⟨𝐟𝐛 x, j⟩]))
      (leftLift (𝐓𝐋𝐔).σ ([𝐟𝐚 x] ++ (w ++ [𝐟𝐛 x])) ρ), (plusML X R ex).isLine y.1)
    (c c₂ : Fin (plusML X R ex).blocks)
    (hc₂ : (plusML X R ex).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐟𝐛 x] ρ) (𝐟𝐛 x) j] c = some c₂)
    (hdiag : ((𝐓𝐃).readerAct (Expr.top Y (bandInner (plusBandRC X R ex) [x] Y μ))⁻¹
        ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [𝐟𝐚 x] (leftLift (𝐓𝐋𝐔).σ (w ++ [𝐟𝐛 x]) ρ)) (𝐟𝐚 x))
        (finCongr ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐟𝐚 x] (leftLift (𝐓𝐋𝐔).σ (w ++ [𝐟𝐛 x]) ρ)) (𝐟𝐚 x)).symm i)).val = j.val)
    (h13 : valsAt (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x))
      (bandGate1 (𝐓𝐋𝐔) (plusAct X R ex) (plusBandRC X R ex) ρ x Y μ) 13 = j.val)
    (h16 : valsAt (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x))
      (bandGate1 (𝐓𝐋𝐔) (plusAct X R ex) (plusBandRC X R ex) ρ x Y μ) 16 = j.val)
    (hw : TSel.letters ([⟨𝐟𝐚 x, i⟩] ++ (tX ++ [⟨𝐟𝐛 x, j⟩])) = bandLeftW (𝐟𝐚) [x] ++ (w ++ bandRightW (𝐟𝐛) [x])) :
    stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ (𝐁 [x] Y) μ
        ([⟨𝐟𝐚 x, i⟩] ++ (tX ++ [⟨𝐟𝐛 x, j⟩])) hw c ≠ 0 ↔
      stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐟𝐛 x] ρ) Y
        (bandInner (plusBandRC X R ex) [x] Y μ) tX htX c₂ ≠ 0 := by
  rw [bandX_stationRow_one (ML := plusMLs X R ex) (n := (plusRD X R ex).letters)
    (S := (plusRD X R ex).withMirrors.signature) (plusBandRC X R ex) (plusTwist_lawsAct X R ex)
    (plus_twistsLettersU X R ex) ρ x Y μ hc i j tX htX hl c c₂ hc₂ hw]
  have hR := castSourceLab_castSourceLabInv (bandW_eq (𝐟𝐚) (𝐟𝐛) [x]) _ μ.2.2
  have hcs := (castSourceLab_consistent_iff (laws := plusTD_laws X R ex) (T := 𝐓𝐋𝐔) (mat := 𝐦)
    (A := plusTwist X R ex) (act := plusAct X R ex) ρ (bandW_eq (𝐟𝐚) (𝐟𝐛) [x]) _
    (castSourceLabInv (bandW_eq (𝐟𝐚) (𝐟𝐛) [x]) _ μ.2.2)).mp (by rw [hR]; exact hc.2.1)
  have hgl := compLab_consistent ρ _ _ _ _ hc.1 hcs.1
  exact ne_zero_iff_of_injOn_mem _ _ (stationRow_mem_stationSpace (plusTwist_lawsAct X R ex) _ _ _ tX htX c₂)
    (plusGate1_injOn X R ex x ρ _ hgl i j tX htX _ hx hx' hl c c₂ hc₂ hdiag h13 h16)

set_option maxHeartbeats 4000000 in
/-- **(14.wrap) at the outer letter of a band of at least two letters** (Lemma 14.51): at consistent labels, the
letters being lines, at matching slots the value of the wrap by the band does not vanish exactly when the value of the
wrap by the rest of the band at the image `c₂` of the station under the matching of the dual letter does not. -/
theorem plusBand_step_ne_zero_iff (x x' : Letter) (Xs : List Letter) {w : List (Fin (plusRD X R ex).letters)}
    (Y : Expr (plusRD X R ex).withMirrors.signature [] w) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (μ : Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) (𝐁 (x :: x' :: Xs) Y))
    (hc : (𝐓𝐃).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ (𝐁 (x :: x' :: Xs) Y) μ)
    (i : Fin ((𝐫𝐝) (𝐟𝐚 x))) (j : Fin ((𝐫𝐝) (𝐟𝐛 x))) (tX : TSel (𝐫𝐝))
    (htX : tX.letters = bandLeftW (𝐟𝐚) (x' :: Xs) ++ (w ++ bandRightW (𝐟𝐛) (x' :: Xs)))
    (hx : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐟𝐚 x)))
    (hx' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐟𝐛 x)))
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ([⟨𝐟𝐚 x, i⟩] ++ (tX ++ [⟨𝐟𝐛 x, j⟩]))
      (leftLift (𝐓𝐋𝐔).σ ([𝐟𝐚 x] ++ ((bandLeftW (𝐟𝐚) (x' :: Xs) ++ (w ++ bandRightW (𝐟𝐛) (x' :: Xs))) ++ [𝐟𝐛 x]))
        ρ), (plusML X R ex).isLine y.1)
    (c c₂ : Fin (plusML X R ex).blocks)
    (hc₂ : (plusML X R ex).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐟𝐛 x] ρ) (𝐟𝐛 x) j] c = some c₂)
    (hdiag : ((𝐓𝐃).readerAct (Expr.top (𝐁 (x' :: Xs) Y)
          (bandNext (laws := plusTD_laws X R ex) (mat := 𝐦) (A := plusTwist X R ex) (𝐓𝐋𝐔) (plusAct X R ex)
            (plusBandRC X R ex) ρ x x' Xs Y μ))⁻¹
        ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [𝐟𝐚 x] (leftLift (𝐓𝐋𝐔).σ
          ((bandLeftW (𝐟𝐚) (x' :: Xs) ++ (w ++ bandRightW (𝐟𝐛) (x' :: Xs))) ++ [𝐟𝐛 x]) ρ)) (𝐟𝐚 x))
        (finCongr ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐟𝐚 x] (leftLift (𝐓𝐋𝐔).σ
          ((bandLeftW (𝐟𝐚) (x' :: Xs) ++ (w ++ bandRightW (𝐟𝐛) (x' :: Xs))) ++ [𝐟𝐛 x]) ρ)) (𝐟𝐚 x)).symm i)).val =
      j.val)
    (h13 : valsAt (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x))
      (bandFull (laws := plusTD_laws X R ex) (mat := 𝐦) (A := plusTwist X R ex) (𝐓𝐋𝐔) (plusAct X R ex)
        (plusBandRC X R ex) ρ x x' Xs Y μ).2.1 13 = j.val)
    (h16 : valsAt (Expr.comp (plusWrap1G₁ X R ex x) (plusWrap1G₂ X R ex x))
      (bandFull (laws := plusTD_laws X R ex) (mat := 𝐦) (A := plusTwist X R ex) (𝐓𝐋𝐔) (plusAct X R ex)
        (plusBandRC X R ex) ρ x x' Xs Y μ).2.1 16 = j.val)
    (hw : TSel.letters ([⟨𝐟𝐚 x, i⟩] ++ (tX ++ [⟨𝐟𝐛 x, j⟩])) =
      bandLeftW (𝐟𝐚) (x :: x' :: Xs) ++ (w ++ bandRightW (𝐟𝐛) (x :: x' :: Xs))) :
    stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ (𝐁 (x :: x' :: Xs) Y) μ
        ([⟨𝐟𝐚 x, i⟩] ++ (tX ++ [⟨𝐟𝐛 x, j⟩])) hw c ≠ 0 ↔
      stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐟𝐛 x] ρ)
        (𝐁 (x' :: Xs) Y)
        (bandNext (laws := plusTD_laws X R ex) (mat := 𝐦) (A := plusTwist X R ex) (𝐓𝐋𝐔) (plusAct X R ex)
          (plusBandRC X R ex) ρ x x' Xs Y μ) tX htX c₂ ≠ 0 := by
  rw [bandX_stationRow_step (ML := plusMLs X R ex) (n := (plusRD X R ex).letters)
    (S := (plusRD X R ex).withMirrors.signature) (plusBandRC X R ex) (plusTwist_lawsAct X R ex)
    (plus_twistsLettersU X R ex) ρ x x' Xs Y μ hc i j tX htX hl c c₂ hc₂ hw]
  have hgl := (bandFLab_consistent (plusTwist_lawsAct X R ex) ρ (plusBandRC X R ex x)
    (bandCupE (plusBandRC X R ex) (x' :: Xs))
    (Expr.tensor (idsE (bandLeftW (𝐟𝐚) (x :: x' :: Xs))) (idsE (bandRightW (𝐟𝐛) (x :: x' :: Xs))))
    (Expr.tensor (idsE (bandLeftW (𝐟𝐚) (x' :: Xs))) (idsE (bandRightW (𝐟𝐛) (x' :: Xs))))
    (idsE (bandLeftW (𝐟𝐚) (x' :: Xs))) (idsE (bandRightW (𝐟𝐛) (x' :: Xs))) (idsE (bandRightW (𝐟𝐛) (x :: x' :: Xs))) Y
    (bandW_eq (𝐟𝐚) (𝐟𝐛) (x :: x' :: Xs)) (bandW_eq (𝐟𝐚) (𝐟𝐛) (x' :: Xs))
    (natOne_tensor (natOne_idsE _) (natOne_idsE _)) (natOne_idsE _) (natOne_idsE _) μ hc _
    (castSourceLab_castSourceLabInv _ _ _)).1
  exact ne_zero_iff_of_injOn_mem _ _ (stationRow_mem_stationSpace (plusTwist_lawsAct X R ex) _ _ _ tX htX c₂)
    (plusGate1_injOn X R ex x ρ _ hgl i j tX htX _ hx hx' hl c c₂ hc₂ hdiag h13 h16)

set_option maxHeartbeats 8000000 in
/-- **(14.wrap) along a band** (Lemma 14.51 applied once for each letter from the outside in; the identity (14.wrap)
of the proof of Lemma 14.36): at consistent labels of the wrap by a band `Xs` round `Y`, the letters of the band and of
the front being lines, the numbers of the left letters at `fL` and of the right letters at `fR`, when the slots at the
two ends of every letter match (`PlusBandSlots`), the value of the wrap at the station `c` does not vanish exactly when
the value of `Y` at its right lift past the right letters and the station reached through their matchings does not. -/
theorem plusBand_ne_zero_iff {w : List (Fin (plusRD X R ex).letters)}
    (Y : Expr (plusRD X R ex).withMirrors.signature [] w) (tX : TSel (𝐫𝐝)) (htX : tX.letters = w) :
    ∀ (Xs : List Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (fL fR : ℕ → ∀ a, Fin ((𝐫𝐝) a))
      (c : Fin (plusML X R ex).blocks) (μ : Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) (𝐁 Xs Y)), Xs ≠ [] →
      (𝐓𝐃).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
        ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ (𝐁 Xs Y) μ →
      (∀ x ∈ Xs, (∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐟𝐚 x))) ∧
        ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐟𝐛 x))) →
      (∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
          (bandFront (frontOfNums (bandLeftW (𝐟𝐚) Xs) fL) tX (frontOfNums (Xs.map (𝐟𝐛)) fR))
          (leftLift (𝐓𝐋𝐔).σ (bandLeftW (𝐟𝐚) Xs ++ (w ++ bandRightW (𝐟𝐛) Xs)) ρ), (plusML X R ex).isLine y.1) →
      PlusBandSlots X R ex Y Xs ρ fL fR c μ →
      ∀ (hw : (bandFront (frontOfNums (bandLeftW (𝐟𝐚) Xs) fL) tX (frontOfNums (Xs.map (𝐟𝐛)) fR)).letters =
          bandLeftW (𝐟𝐚) Xs ++ (w ++ bandRightW (𝐟𝐛) Xs)),
      stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ (𝐁 Xs Y) μ
          (bandFront (frontOfNums (bandLeftW (𝐟𝐚) Xs) fL) tX (frontOfNums (Xs.map (𝐟𝐛)) fR)) hw c ≠ 0 ↔
        stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
          (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums (Xs.map (𝐟𝐛)) fR) ρ) Y (bandInner (plusBandRC X R ex) Xs Y μ) tX htX
          (bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := plusML X R ex) (frontOfNums (Xs.map (𝐟𝐛)) fR) ρ c) ≠ 0
  | [], _, _, _, _, _, hne, _, _, _, _, _ => absurd rfl hne
  | [x], ρ, fL, fR, c, μ, _, hc, hlin, hl, ⟨hsome, hdiag, h13, h16⟩, hw => by
      have hc₂ := leftOf_bandNextStation (T := 𝐓𝐋𝐔) (hreaders := 𝐡𝐫) (M := plusML X R ex) ρ
        ⟨𝐟𝐛 x, fR 0 (𝐟𝐛 x)⟩ c hsome
      have hf : bandFront (frontOfNums (bandLeftW (𝐟𝐚) [x]) fL) tX (frontOfNums ([x].map (𝐟𝐛)) fR) =
          [⟨𝐟𝐚 x, fL 0 (𝐟𝐚 x)⟩] ++ (tX ++ [⟨𝐟𝐛 x, fR 0 (𝐟𝐛 x)⟩]) := rfl
      rw [stationRow_tw_congr (ML := plusMLs X R ex) (n := (plusRD X R ex).letters)
        (S := (plusRD X R ex).withMirrors.signature) (T := 𝐓𝐋𝐔) (mat := 𝐦) (A := plusTwist X R ex) (hreaders := 𝐡𝐫) ρ _ μ hf hw (by rw [← hf]; exact hw)]
      exact plusBand_one_ne_zero_iff X R ex x Y ρ μ hc _ _ tX htX (hlin x (by simp)).1 (hlin x (by simp)).2 hl c _
        hc₂ hdiag h13 h16 _
  | x :: x' :: Xs, ρ, fL, fR, c, μ, _, hc, hlin, hl, ⟨hsome, hdiag, h13, h16, hrest⟩, hw => by
      have hc₂ := leftOf_bandNextStation (T := 𝐓𝐋𝐔) (hreaders := 𝐡𝐫) (M := plusML X R ex) ρ
        ⟨𝐟𝐛 x, fR 0 (𝐟𝐛 x)⟩ c hsome
      have hf : bandFront (frontOfNums (bandLeftW (𝐟𝐚) (x :: x' :: Xs)) fL) tX
          (frontOfNums ((x :: x' :: Xs).map (𝐟𝐛)) fR) =
          [⟨𝐟𝐚 x, fL 0 (𝐟𝐚 x)⟩] ++ (bandFront (frontOfNums (bandLeftW (𝐟𝐚) (x' :: Xs)) (fun k => fL (k + 1))) tX
            (frontOfNums ((x' :: Xs).map (𝐟𝐛)) (fun k => fR (k + 1))) ++ [⟨𝐟𝐛 x, fR 0 (𝐟𝐛 x)⟩]) := by
        show (⟨𝐟𝐚 x, fL 0 (𝐟𝐚 x)⟩ :: frontOfNums (bandLeftW (𝐟𝐚) (x' :: Xs)) (fun k => fL (k + 1))) ++
          (tX ++ (⟨𝐟𝐛 x, fR 0 (𝐟𝐛 x)⟩ :: frontOfNums ((x' :: Xs).map (𝐟𝐛)) (fun k => fR (k + 1))).reverse) = _
        simp [bandFront]
      have htX' : (bandFront (frontOfNums (bandLeftW (𝐟𝐚) (x' :: Xs)) (fun k => fL (k + 1))) tX
          (frontOfNums ((x' :: Xs).map (𝐟𝐛)) (fun k => fR (k + 1)))).letters =
          bandLeftW (𝐟𝐚) (x' :: Xs) ++ (w ++ bandRightW (𝐟𝐛) (x' :: Xs)) := by
        have hL := frontOfNums_letters (bandLeftW (𝐟𝐚) (x' :: Xs)) (fun k => fL (k + 1))
        have hR := frontOfNums_letters ((x' :: Xs).map (𝐟𝐛)) (fun k => fR (k + 1))
        rw [bandRightW_eq_reverse]
        simp only [bandFront, TSel.letters, List.map_append, List.map_reverse] at hL hR ⊢
        rw [hL, hR, show List.map Sigma.fst tX = w from htX]
      have hV : bandLeftW (𝐟𝐚) (x :: x' :: Xs) ++ (w ++ bandRightW (𝐟𝐛) (x :: x' :: Xs)) =
          [𝐟𝐚 x] ++ ((bandLeftW (𝐟𝐚) (x' :: Xs) ++ (w ++ bandRightW (𝐟𝐛) (x' :: Xs))) ++ [𝐟𝐛 x]) := by
        simp [bandLeftW, bandRightW, List.append_assoc]
      have hl' : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ([⟨𝐟𝐚 x, fL 0 (𝐟𝐚 x)⟩] ++
          (bandFront (frontOfNums (bandLeftW (𝐟𝐚) (x' :: Xs)) (fun k => fL (k + 1))) tX
            (frontOfNums ((x' :: Xs).map (𝐟𝐛)) (fun k => fR (k + 1))) ++ [⟨𝐟𝐛 x, fR 0 (𝐟𝐛 x)⟩]))
          (leftLift (𝐓𝐋𝐔).σ ([𝐟𝐚 x] ++ ((bandLeftW (𝐟𝐚) (x' :: Xs) ++ (w ++ bandRightW (𝐟𝐛) (x' :: Xs))) ++
            [𝐟𝐛 x])) ρ), (plusML X R ex).isLine y.1 := by
        rw [← hf, ← hV]
        exact hl
      rw [stationRow_tw_congr (ML := plusMLs X R ex) (n := (plusRD X R ex).letters)
        (S := (plusRD X R ex).withMirrors.signature) (T := 𝐓𝐋𝐔) (mat := 𝐦) (A := plusTwist X R ex) (hreaders := 𝐡𝐫) ρ _ μ hf hw (by rw [← hf]; exact hw),
        plusBand_step_ne_zero_iff X R ex x x' Xs Y ρ μ hc _ _ _ htX' (hlin x (by simp)).1 (hlin x (by simp)).2 hl' c _
          hc₂ hdiag h13 h16 _]
      have ih := plusBand_ne_zero_iff Y tX htX (x' :: Xs) (leftLift (𝐓𝐋𝐔).σ [𝐟𝐛 x] ρ) (fun k => fL (k + 1))
        (fun k => fR (k + 1)) _ _ (List.cons_ne_nil _ _)
        (bandNext_consistent (plusBandRC X R ex) (plusTwist_lawsAct X R ex) ρ x x' Xs Y μ hc)
        (fun y hy => hlin y (List.mem_cons_of_mem _ hy))
        (fun y hy => hl' y (selWord_inner_sub ρ _ _ _ _ _ htX' y hy)) hrest htX'
      have e := bandInner_bandNext (n := (plusRD X R ex).letters) (S := (plusRD X R ex).withMirrors.signature)
        (laws := plusTD_laws X R ex) (T := 𝐓𝐋𝐔) (mat := 𝐦) (A := plusTwist X R ex) (act := plusAct X R ex)
        (plusBandRC X R ex) ρ x x' Xs Y μ
      refine ih.trans ?_
      refine Iff.of_eq (congrArg (fun l => stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
        _ Y l tX htX _ ≠ 0) e)

end SymPlGH.Paper.Section14Record
