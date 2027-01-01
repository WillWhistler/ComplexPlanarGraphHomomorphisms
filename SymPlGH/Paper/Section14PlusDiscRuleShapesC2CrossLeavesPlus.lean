module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesGate
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesCoupon
public import SymPlGH.Paper.Section14RecordPlusEntryEvalLift
public import SymPlGH.Even.Direct.Route.RouteHLeaf

/-!
# The typed read cups and read caps and the typed crossings of a wrap at `D⁺` (Lemma 14.51)

At the expansion `D⁺` (the datum `plusRD`, the lifted letters `routeLiftedU` and the typed coupons `plusTypedImage`)
the colour letters have the trivial permutation (`plusX_σ_strand`) and the dual of a letter the inverse one
(`plusX_σ_dual'`); a typed letter is the letter of the typed datum at its lift (`plusX_lo_typed`). The read cup of a
letter (`plusRC`) and its read cap (`plusRK`, the cap of the expansion, `plusX_cap_eq`) are untwisted, and their typed
images are the read cup of the typed letter at the right lift and the read cap of the typed letter at the lift before
the letter (`sigma_typedImage_plusRC`, `sigma_typedImage_plusRK`). The typed-shape lemmas of the crossings and of the
gate hold at `D⁺` with these facts (`exists_sigma_typedImage_crossPinvX_plus` and the following).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs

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
/-- The typed letter of a letter at a lift. -/
local notation "𝐭𝐋" => routeTypedLetter (routeKeyData X R).names (routePerm X)

/-- **The colour letters of the expansion have the trivial permutation**: a letter of the name of the strand of a side
has permutation one. -/
theorem plusX_σ_strand (s : Bool) (A : Letter) (hA : A.1 = (routeTable X R).L.strand s) :
    (𝐓𝐋𝐔).σ (plusLo X R ex A) = 1 := by
  have hA' : A = colourAt X R s A.2 := Prod.ext hA rfl
  rw [routeLifted_σ_lo_canon (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (plusCore X R ex) A, canonLetter_of_mem X R (y := A) (hA ▸ (routeStrand_names X R s).1), hA']
  exact tablePerm_colourAt X R s A.2

/-- **The dual of a letter of the expansion has the inverse permutation.** -/
theorem plusX_σ_dual' (x : Letter) :
    (𝐓𝐋𝐔).σ (plusLo X R ex (dualLetter x)) = ((𝐓𝐋𝐔).σ (plusLo X R ex x))⁻¹ :=
  routeLifted_σ_lo_dual (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) x

/-- **A letter of the expansion at a lift is the letter of the typed datum of its typed letter.** -/
theorem plusX_lo_typed (y : Letter) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    (𝐓𝐋𝐔).lo l (plusLo X R ex y) = (plusTD X R ex).lo (𝐭𝐋 y l) :=
  (lo_routeTypedLetter (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (plusCore X R ex) y l).symm

/-- **The read cap of a letter** of the expansion: the readers of its two legs followed by its genuine cap. -/
abbrev plusRK (x : Letter) :
    OExpr (plusRD X R ex).signature ((WordNode.dualWord [x] ++ [x]).map (plusLo X R ex)) [] :=
  readCap (plusLo X R ex) (letterCapOf (plusLo X R ex) ((plusCore X R ex).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))) [x]

/-- The cup of a letter in the expansion is its read cup. -/
theorem plusX_cup_eq (x : Letter) : (plusX X R ex).cup [x] = some (plusRC X R ex x) := rfl

/-- **The cap of a letter in the expansion is its read cap** (no letter of the expansion is a rail). -/
theorem plusX_cap_eq (x : Letter) : (plusX X R ex).cap [x] = some (plusRK X R ex x) := by
  show some (wordCapAt _ _ (fun _ => false) [x]) = _
  rw [wordCapAt_noRail]

/-- The read cup of a letter is untwisted. -/
theorem untwisted_plusRC (x : Letter) : Expr.Untwisted (𝐓𝐋𝐔).σ (plusRC X R ex x) :=
  untwisted_readCup (𝐓𝐋𝐔).σ (plusLo X R ex) _ (fun a => plusX_σ_dual' X R ex a) [x]

/-- The read cap of a letter is untwisted. -/
theorem untwisted_plusRK (x : Letter) : Expr.Untwisted (𝐓𝐋𝐔).σ (plusRK X R ex x) :=
  untwisted_readCap (𝐓𝐋𝐔).σ (plusLo X R ex) _ (fun a => plusX_σ_dual' X R ex a) [x]

set_option maxHeartbeats 1000000 in
/-- The typed coupon of the cup of a letter at a right lift is the cup of its typed letter there. -/
theorem plusX_cup_coupon (ρ : Equiv.Perm (ClassVariant D DL DR C)) (a : Letter) :
    (plusTypedImage X R ex).coupon ρ (datumCup (plusRD X R ex) (plusLo X R ex a)) =
      datumCup (plusTDatum X R ex) ((plusTD X R ex).lo (routeTypedLetter (routeKeyData X R).names (routePerm X) a ρ)) :=
  routeTypedCoupon_cup_lo (plusTypedCouponsOf X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) ρ a

set_option maxHeartbeats 1000000 in
/-- The typed coupon of the cap of a letter at a right lift is the cap of its typed letter at the lift before it. -/
theorem plusX_cap_coupon (ρ : Equiv.Perm (ClassVariant D DL DR C)) (a : Letter) :
    (plusTypedImage X R ex).coupon ρ (datumCap (plusRD X R ex) (plusLo X R ex a)) =
      datumCap (plusTDatum X R ex) ((plusTD X R ex).lo (routeTypedLetter (routeKeyData X R).names (routePerm X) a
        (((𝐓𝐋𝐔).σ (plusLo X R ex a))⁻¹ * ρ))) :=
  routeTypedCoupon_cap_lo (plusTypedCouponsOf X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) ρ a

/-- **The typed read cup of a letter** (Lemma 14.51): at the right lift `ρ`, the read cup of the typed word `[x]` at `ρ`
(the typed letter of `x` at `ρ`) in the typed datum. -/
theorem sigma_typedImage_plusRC (x : Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) ρ (plusRC X R ex x) (untwisted_plusRC X R ex x)⟩ :
        Σ u v, OExpr (plusTDatum X R ex).signature u v) =
      ⟨_, _, readCup (plusTD X R ex).lo (letterCupOf (R := plusTDatum X R ex) (plusTD X R ex).lo
        ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
          (conj := starRingEnd (routeLetters X).K.K)))
        (typedWordAt (𝐓𝐋𝐔) (plusLo X R ex) (routeTypedLetter (routeKeyData X R).names (routePerm X)) [x] ρ)⟩ := by
  kernel_exact typedImage_readCup (fun y l => (plusX_lo_typed X R ex y l).symm) (fun a => plusX_σ_dual' X R ex a)
    (fun y l => routeTypedLetter_dual (plusTD X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) y l)
    (plusTypedImage X R ex)
    ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    (plusX_cup_coupon X R ex) [x] ρ (untwisted_plusRC X R ex x)

/-- **The typed read cap of a letter** (Lemma 14.51): at the right lift `ρ`, the read cap of the typed word `[x]` at the
lift `s⁻¹ ρ` before the letter in the typed datum. -/
theorem sigma_typedImage_plusRK (x : Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) ρ (plusRK X R ex x) (untwisted_plusRK X R ex x)⟩ :
        Σ u v, OExpr (plusTDatum X R ex).signature u v) =
      ⟨_, _, readCap (plusTD X R ex).lo (letterCapOf (R := plusTDatum X R ex) (plusTD X R ex).lo
        ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
          (conj := starRingEnd (routeLetters X).K.K)))
        (typedWordAt (𝐓𝐋𝐔) (plusLo X R ex) (routeTypedLetter (routeKeyData X R).names (routePerm X)) [x]
          (leftLift (𝐓𝐋𝐔).σ ([x].map (plusLo X R ex)) ρ))⟩ := by
  kernel_exact typedImage_readCap (fun y l => (plusX_lo_typed X R ex y l).symm) (fun a => plusX_σ_dual' X R ex a)
    (fun y l => routeTypedLetter_dual (plusTD X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) y l)
    (plusTypedImage X R ex)
    ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    (plusX_cap_coupon X R ex) [x] ρ (untwisted_plusRK X R ex x)

/-- The typed letter of a letter at a lift (the typed datum letter of its typed letter, `plusX_lo_typed`). -/
local notation "𝐭" y:max l:max => (𝐓𝐋𝐔).lo l (plusLo X R ex y)
/-- The signature of the untyped datum. -/
local notation "𝐒" => (plusRD X R ex).signature
/-- The signature of the typed datum. -/
local notation "𝐒𝐓" => (plusTDatum X R ex).signature
/-- The permutation of a letter. -/
local notation "𝛔" y:max => (𝐓𝐋𝐔).σ (plusLo X R ex y)

/-- **The typed bent crossing at `D⁺`** (`exists_sigma_typedImage_crossPinvX` with the permutations of the colours and
the dual letter of the expansion). -/
theorem exists_sigma_typedImage_crossPinvX_plus (x A A₁ : Letter) (s s₁ : Bool)
    (hA : A.1 = (routeTable X R).L.strand s) (hA₁ : A₁.1 = (routeTable X R).L.strand s₁)
    (rc : OExpr 𝐒 [] [plusLo X R ex x, plusLo X R ex (dualLetter x)])
    (E : OExpr 𝐒 [plusLo X R ex (dualLetter x), plusLo X R ex A] [plusLo X R ex A₁, plusLo X R ex (dualLetter x)])
    (rk : OExpr 𝐒 [plusLo X R ex (dualLetter x), plusLo X R ex x] []) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (hrc : Expr.Untwisted (𝐓𝐋𝐔).σ rc) (hE : Expr.Untwisted (𝐓𝐋𝐔).σ E) (hrk : Expr.Untwisted (𝐓𝐋𝐔).σ rk) :
    ∃ (rcS : OExpr 𝐒𝐓 [] [𝐭 x ((𝛔 x)⁻¹ * κ), 𝐭 (dualLetter x) κ])
      (ES : OExpr 𝐒𝐓 [𝐭 (dualLetter x) κ, 𝐭 A ((𝛔 x)⁻¹ * κ)] [𝐭 A₁ κ, 𝐭 (dualLetter x) κ])
      (rkS : OExpr 𝐒𝐓 [𝐭 (dualLetter x) κ, 𝐭 x ((𝛔 x)⁻¹ * κ)] []),
      (⟨_, _, rcS⟩ : Σ u v, OExpr 𝐒𝐓 u v) =
          ⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex)
            (leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex A] ++ [plusLo X R ex x]) κ) rc hrc⟩ ∧
        (⟨_, _, ES⟩ : Σ u v, OExpr 𝐒𝐓 u v) =
          ⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x] κ) E hE⟩ ∧
        (⟨_, _, rkS⟩ : Σ u v, OExpr 𝐒𝐓 u v) = ⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ rk hrk⟩ ∧
        (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ (crossPinvX rc E rk)
          (untwisted_crossPinvX hrc hE hrk)⟩ : Σ u v, OExpr 𝐒𝐓 u v) = ⟨_, _, crossPinvX rcS ES rkS⟩ :=
  exists_sigma_typedImage_crossPinvX (plusTypedImage X R ex) rc E rk κ (plusX_σ_strand X R ex s A hA)
    (plusX_σ_strand X R ex s₁ A₁ hA₁) (plusX_σ_dual' X R ex x) hrc hE hrk rfl
    rfl rfl rfl

/-- **The typed colour passing a letter from its left at `D⁺`** (`exists_sigma_typedImage_crossRightX`). -/
theorem exists_sigma_typedImage_crossRightX_plus (x A A₁ : Letter) (s s₁ : Bool)
    (hA : A.1 = (routeTable X R).L.strand s) (hA₁ : A₁.1 = (routeTable X R).L.strand s₁)
    (pinv : OExpr 𝐒 ([] ++ ([plusLo X R ex A] ++ [plusLo X R ex x])) ([plusLo X R ex x] ++ ([plusLo X R ex A₁] ++ [])))
    (κ : Equiv.Perm (ClassVariant D DL DR C)) (hp : Expr.Untwisted (𝐓𝐋𝐔).σ pinv) :
    ∃ pinvS : OExpr 𝐒𝐓 ([] ++ ([𝐭 A ((𝛔 x)⁻¹ * κ)] ++ [𝐭 x ((𝛔 x)⁻¹ * κ)]))
        ([𝐭 x ((𝛔 x)⁻¹ * κ)] ++ ([𝐭 A₁ κ] ++ [])),
      (⟨_, _, pinvS⟩ : Σ u v, OExpr 𝐒𝐓 u v) =
          ⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) (leftLift (𝐓𝐋𝐔).σ [] κ) pinv hp⟩ ∧
        (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ (crossRightX pinv) (untwisted_crossRightX hp)⟩ :
          Σ u v, OExpr 𝐒𝐓 u v) = ⟨_, _, crossRightX pinvS⟩ :=
  exists_sigma_typedImage_crossRightX (plusTypedImage X R ex) pinv κ (plusX_σ_strand X R ex s A hA)
    (plusX_σ_strand X R ex s₁ A₁ hA₁) hp rfl rfl
    rfl

/-- **The typed colour passing a letter from its right at `D⁺`** (`exists_sigma_typedImage_crossLeftX`). -/
theorem exists_sigma_typedImage_crossLeftX_plus (x A A₁ : Letter) (s s₁ : Bool)
    (hA : A.1 = (routeTable X R).L.strand s) (hA₁ : A₁.1 = (routeTable X R).L.strand s₁)
    (E : OExpr 𝐒 [plusLo X R ex x, plusLo X R ex A] [plusLo X R ex A₁, plusLo X R ex x])
    (κ : Equiv.Perm (ClassVariant D DL DR C)) (hE : Expr.Untwisted (𝐓𝐋𝐔).σ E) :
    ∃ ES : OExpr 𝐒𝐓 [𝐭 x ((𝛔 x)⁻¹ * κ), 𝐭 A κ] [𝐭 A₁ ((𝛔 x)⁻¹ * κ), 𝐭 x ((𝛔 x)⁻¹ * κ)],
      (⟨_, _, ES⟩ : Σ u v, OExpr 𝐒𝐓 u v) = ⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ E hE⟩ ∧
        (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ (crossLeftX E) (untwisted_crossLeftX hE)⟩ :
          Σ u v, OExpr 𝐒𝐓 u v) = ⟨_, _, crossLeftX ES⟩ :=
  exists_sigma_typedImage_crossLeftX (plusTypedImage X R ex) E κ (plusX_σ_strand X R ex s A hA)
    (plusX_σ_strand X R ex s₁ A₁ hA₁) hE rfl rfl
    rfl

/-- **The typed dual colour passing a letter at `D⁺`** (`exists_sigma_typedImage_crossDualX`). -/
theorem exists_sigma_typedImage_crossDualX_plus (x A A₁ A' : Letter) (s s₁ s' : Bool)
    (hA : A.1 = (routeTable X R).L.strand s) (hA₁ : A₁.1 = (routeTable X R).L.strand s₁)
    (hA' : A'.1 = (routeTable X R).L.strand s')
    (cA : OExpr 𝐒 [] [plusLo X R ex A₁, plusLo X R ex A'])
    (Lx : OExpr 𝐒 ([] ++ [plusLo X R ex x, plusLo X R ex A₁]) ([plusLo X R ex A] ++ [plusLo X R ex x]))
    (kA : OExpr 𝐒 [plusLo X R ex A', plusLo X R ex A] []) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (hcA : Expr.Untwisted (𝐓𝐋𝐔).σ cA) (hL : Expr.Untwisted (𝐓𝐋𝐔).σ Lx) (hkA : Expr.Untwisted (𝐓𝐋𝐔).σ kA) :
    ∃ (cAS : OExpr 𝐒𝐓 [] [𝐭 A₁ κ, 𝐭 A' κ])
      (LS : OExpr 𝐒𝐓 ([] ++ [𝐭 x ((𝛔 x)⁻¹ * κ), 𝐭 A₁ κ]) ([𝐭 A ((𝛔 x)⁻¹ * κ)] ++ [𝐭 x ((𝛔 x)⁻¹ * κ)]))
      (kAS : OExpr 𝐒𝐓 [𝐭 A' ((𝛔 x)⁻¹ * κ), 𝐭 A ((𝛔 x)⁻¹ * κ)] []),
      (⟨_, _, cAS⟩ : Σ u v, OExpr 𝐒𝐓 u v) = ⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ cA hcA⟩ ∧
        (⟨_, _, LS⟩ : Σ u v, OExpr 𝐒𝐓 u v) = ⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ Lx hL⟩ ∧
        (⟨_, _, kAS⟩ : Σ u v, OExpr 𝐒𝐓 u v) =
          ⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) ((𝛔 x)⁻¹ * κ) kA hkA⟩ ∧
        (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ (crossDualX cA Lx kA)
          (untwisted_crossDualGX hcA hL hkA)⟩ : Σ u v, OExpr 𝐒𝐓 u v) = ⟨_, _, crossDualGX cAS LS kAS⟩ :=
  exists_sigma_typedImage_crossDualX (plusTypedImage X R ex) cA Lx kA κ (plusX_σ_strand X R ex s A hA)
    (plusX_σ_strand X R ex s₁ A₁ hA₁) (plusX_σ_strand X R ex s' A' hA') hcA hL hkA rfl
    rfl rfl rfl rfl

/-- **The typed crossings of a string of one letter crossing the branch at `D⁺`** (`exists_sigma_typedImage_chiX`). -/
theorem exists_sigma_typedImage_chiX_plus (x A A' : Letter) (s s' : Bool)
    (hA : A.1 = (routeTable X R).L.strand s) (hA' : A'.1 = (routeTable X R).L.strand s')
    (XR : OExpr 𝐒 (([] ++ ([plusLo X R ex A] ++ [plusLo X R ex x])) ++ []) ([plusLo X R ex x] ++ [plusLo X R ex A]))
    (XD : OExpr 𝐒 ([plusLo X R ex A'] ++ ([plusLo X R ex x] ++ [])) ([] ++ ([plusLo X R ex x] ++ [plusLo X R ex A'])))
    (κ : Equiv.Perm (ClassVariant D DL DR C)) (hR : Expr.Untwisted (𝐓𝐋𝐔).σ XR) (hD : Expr.Untwisted (𝐓𝐋𝐔).σ XD) :
    ∃ (XRS : OExpr 𝐒𝐓 (([] ++ ([𝐭 A ((𝛔 x)⁻¹ * κ)] ++ [𝐭 x ((𝛔 x)⁻¹ * κ)])) ++ []) ([𝐭 x ((𝛔 x)⁻¹ * κ)] ++ [𝐭 A κ]))
      (XDS : OExpr 𝐒𝐓 ([𝐭 A' ((𝛔 x)⁻¹ * κ)] ++ ([𝐭 x ((𝛔 x)⁻¹ * κ)] ++ []))
        ([] ++ ([𝐭 x ((𝛔 x)⁻¹ * κ)] ++ [𝐭 A' κ]))),
      (⟨_, _, XRS⟩ : Σ u v, OExpr 𝐒𝐓 u v) = ⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ XR hR⟩ ∧
        (⟨_, _, XDS⟩ : Σ u v, OExpr 𝐒𝐓 u v) = ⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ XD hD⟩ ∧
        (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ (chiX XR XD) (untwisted_chiGX hR hD)⟩ :
          Σ u v, OExpr 𝐒𝐓 u v) = ⟨_, _, chiGX XRS XDS⟩ :=
  exists_sigma_typedImage_chiX (plusTypedImage X R ex) XR XD κ (plusX_σ_strand X R ex s A hA)
    (plusX_σ_strand X R ex s' A' hA') hR hD rfl rfl
    rfl rfl rfl

/-- **The typed crossings of the colour wires of a side at `D⁺`** (`exists_sigma_typedImage_sideChiX`). -/
theorem exists_sigma_typedImage_sideChiX_plus (x A A' : Letter) (s s' : Bool)
    (hA : A.1 = (routeTable X R).L.strand s) (hA' : A'.1 = (routeTable X R).L.strand s')
    (XR : OExpr 𝐒 (([] ++ ([plusLo X R ex A] ++ [plusLo X R ex x])) ++ []) ([plusLo X R ex x] ++ [plusLo X R ex A]))
    (XD : OExpr 𝐒 ([plusLo X R ex A'] ++ ([plusLo X R ex x] ++ [])) ([] ++ ([plusLo X R ex x] ++ [plusLo X R ex A'])))
    (κ : Equiv.Perm (ClassVariant D DL DR C)) (hR : Expr.Untwisted (𝐓𝐋𝐔).σ XR) (hD : Expr.Untwisted (𝐓𝐋𝐔).σ XD) :
    ∃ (XRS : OExpr 𝐒𝐓 (([] ++ ([𝐭 A ((𝛔 x)⁻¹ * κ)] ++ [𝐭 x ((𝛔 x)⁻¹ * κ)])) ++ []) ([𝐭 x ((𝛔 x)⁻¹ * κ)] ++ [𝐭 A κ]))
      (XDS : OExpr 𝐒𝐓 ([𝐭 A' ((𝛔 x)⁻¹ * κ)] ++ ([𝐭 x ((𝛔 x)⁻¹ * κ)] ++ []))
        ([] ++ ([𝐭 x ((𝛔 x)⁻¹ * κ)] ++ [𝐭 A' κ]))),
      (⟨_, _, XRS⟩ : Σ u v, OExpr 𝐒𝐓 u v) = ⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ XR hR⟩ ∧
        (⟨_, _, XDS⟩ : Σ u v, OExpr 𝐒𝐓 u v) = ⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ XD hD⟩ ∧
        (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ (sideChiX XR XD) (untwisted_sideChiGX hR hD)⟩ :
          Σ u v, OExpr 𝐒𝐓 u v) = ⟨_, _, sideChiGX XRS XDS⟩ :=
  exists_sigma_typedImage_sideChiX (plusTypedImage X R ex) XR XD κ (plusX_σ_strand X R ex s A hA)
    (plusX_σ_strand X R ex s' A' hA') hR hD rfl rfl
    rfl rfl rfl

/-- **The typed gate of a wrap by one letter at `D⁺`** (`exists_sigma_typedImage_gateXE`): the letter at `κ`, its dual
at `s κ`. -/
theorem exists_sigma_typedImage_gateXE_plus (x : Letter) {wP wP' up : List (Fin (plusRD X R ex).letters)}
    (eP : OExpr 𝐒 wP wP') (rc : OExpr 𝐒 [] [plusLo X R ex x, plusLo X R ex (dualLetter x)])
    (chiE : OExpr 𝐒 (wP' ++ [plusLo X R ex x]) ([plusLo X R ex x] ++ up)) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (hU : wordPerm (𝐓𝐋𝐔).σ up = 1) (heP : Expr.Untwisted (𝐓𝐋𝐔).σ eP) (hrc : Expr.Untwisted (𝐓𝐋𝐔).σ rc)
    (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE) :
    ∃ (ePS : OExpr 𝐒𝐓 ((𝐓𝐋𝐔).word wP (leftLift (𝐓𝐋𝐔).σ wP
          (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x, plusLo X R ex (dualLetter x)] κ)))
        ((𝐓𝐋𝐔).word wP' (leftLift (𝐓𝐋𝐔).σ wP'
          (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x, plusLo X R ex (dualLetter x)] κ))))
      (rcS : OExpr 𝐒𝐓 [] [𝐭 x κ, 𝐭 (dualLetter x) (𝛔 x * κ)])
      (chiES : OExpr 𝐒𝐓 ((𝐓𝐋𝐔).word wP' (leftLift (𝐓𝐋𝐔).σ wP'
          (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x, plusLo X R ex (dualLetter x)] κ)) ++ [𝐭 x κ])
        ([𝐭 x κ] ++ (𝐓𝐋𝐔).word up (leftLift (𝐓𝐋𝐔).σ up (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] κ)))),
      (⟨_, _, ePS⟩ : Σ u v, OExpr 𝐒𝐓 u v) =
          ⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex)
            (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x, plusLo X R ex (dualLetter x)] κ) eP heP⟩ ∧
        (⟨_, _, rcS⟩ : Σ u v, OExpr 𝐒𝐓 u v) = ⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ rc hrc⟩ ∧
        (⟨_, _, chiES⟩ : Σ u v, OExpr 𝐒𝐓 u v) =
          ⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex)
            (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (dualLetter x)] κ) chiE hchi⟩ ∧
        (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ (gateXE eP rc chiE)
          (untwisted_gateXE heP hrc hchi)⟩ : Σ u v, OExpr 𝐒𝐓 u v) = ⟨_, _, gateXE ePS rcS chiES⟩ :=
  exists_sigma_typedImage_gateXE (plusTypedImage X R ex) eP rc chiE κ (plusX_σ_dual' X R ex x) hU heP hrc hchi
    rfl rfl rfl rfl rfl

end SymPlGH.Paper.Section14Record
