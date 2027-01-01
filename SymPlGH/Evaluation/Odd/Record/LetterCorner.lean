module

public import SymPlGH.Evaluation.Odd.Record.LetterMapUnitLaw

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner of a letter algebra at the state of a reader

Lemma 15.17 (`H_Y = Y Y^v` for the selected piece `Y`, with unit `id_Y`),
Lemma 15.17 (the operator algebra of a piece).

For a bimodule map `Θ` on a letter `b`, its state in the letter algebra `[b, b^v]` is the bend
`θ = (Θ ⊗ 1) η` (for a reader, the unit `pieceCup` of the letter algebra of its piece). Left multiplication by
`θ` is `Θ ⊗ 1` (`physLMul_bent`, by the unit law and the passage of `Θ ⊗ 1` through the product), so an
idempotent `Θ` has an idempotent state (`stateMul_bent_self`), and a self-adjoint one a state fixed by the
reflection (`physReflect_bent`).

The corner of the letter algebra at a state `θ` is `Q = L_θ R_θ`, `x ↦ θ x θ` (`letterCorner`). By associativity
alone left and right multiplications commute (`physLMul_physRMul_comm`), right multiplication is
anti-multiplicative (`physRMul_comp`) and passes the product (`physMul_oid_otensor_physRMul`,
`physMul_physRMul_otensor`); so at an idempotent state `θ` the corner is a bimodule idempotent
(`letterCorner_idem`) whose range is closed under the product (`letterCorner_mul`) and contains `θ`
(`letterCorner_self`), and at the bend of an idempotent `Θ` its range lies on the piece, `(Θ ⊗ 1) Q = Q`
(`otensor_letterCorner`). The corner is self-adjoint and leaves the copairing `c = μ^* η` invariant as soon as the
right multiplication by `θ` is self-adjoint and satisfies `(R_θ ⊗ 1) c = (1 ⊗ L_θ) c` (`oadj_letterCorner_of`,
`letterCorner_copair_of`): `L_θ^* = L_{θ♯} = L_θ` and `(L_θ ⊗ 1) c = μ^* θ = (1 ⊗ R_θ) c` hold in general.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {b : Fin R.letters}

/-- Left multiplication applied to a state is the product of states: `L_y x = y · x`. -/
theorem physLMul_ocomp_state (y : R.OMap [] [b, R.dual b]) {x : R.OMap [] [b, R.dual b]} (hx : R.LeftLinear x) :
    ocomp laws (physLMul laws b y) x = stateMul laws b y x := by
  unfold physLMul stateMul
  rw [← ocomp_assoc]
  congr 1
  have a1 := otensor_oid_comp_oid_otensor (laws := laws) y x hx
  rw [oid_nil_otensor laws _ hx] at a1
  exact a1

/-- Right multiplication applied to a state is the product of states: `R_y x = x · y`. -/
theorem physRMul_ocomp_state {y x : R.OMap [] [b, R.dual b]} (hy : R.OBimod laws y) (hx : R.OBimod laws x) :
    ocomp laws (physRMul laws b y) x = stateMul laws b x y := by
  unfold physRMul stateMul
  rw [← ocomp_assoc]
  congr 1
  have a2 := oid_otensor_comp_otensor_oid (laws := laws) x y hx hy
  have hnil : otensor laws x (oid laws []) = x := by
    rw [otensor_oid_nil laws _ hx.1]
    rfl
  rw [hnil] at a2
  exact a2

/-- **A bimodule map on the first leg passes the product**: `(Θ ⊗ 1) μ = μ ((Θ ⊗ 1) ⊗ 1)`. -/
theorem otensor_physMul {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ) :
    ocomp laws (otensor laws Θ (oid laws [R.dual b])) (physMul laws b) =
      ocomp laws (physMul laws b)
        (otensor laws (otensor laws Θ (oid laws [R.dual b])) (oid laws [b, R.dual b])) := by
  have hX : R.OBimod laws (otensor laws (ocap laws b) (oid laws [R.dual b])) :=
    obimod_otensor (obimod_ocap laws b) (obimod_oid laws _)
  have e1 : otensor laws (otensor laws Θ (oid laws [R.dual b])) (oid laws [b, R.dual b]) =
      otensor laws Θ (oid laws [R.dual b, b, R.dual b]) := by
    rw [otensor_assoc, otensor_oid_oid]
    rfl
  rw [e1, ← otensor_cap_eq_physMul laws b]
  exact (ocomp_otensor_oid_oid_otensor Θ _ hX).trans (ocomp_oid_otensor_otensor_oid Θ _ hΘ hX).symm

/-- **Left multiplication by the bend of a map is the map on the first leg**: `L_{(Θ ⊗ 1) η} = Θ ⊗ 1`
(the unit law of the letter algebra). -/
theorem physLMul_bent (snake : R.Snake) {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ) :
    physLMul laws b (ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b)) =
      otensor laws Θ (oid laws [R.dual b]) := by
  unfold physLMul
  rw [otensor_ocomp_oid _ _ (obimod_ocup laws b), ocomp_assoc, ← otensor_physMul hΘ, ← ocomp_assoc,
    phys_unitL laws b snake, ocomp_oid_right]

/-- Bending a bimodule endomorphism of `[b]` with the cup gives a bimodule map. -/
theorem obimod_bent {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ) :
    R.OBimod laws (ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b)) :=
  obimod_ocomp (obimod_otensor hΘ (obimod_oid laws _)) (obimod_ocup laws b)

/-- **The bend of an idempotent is an idempotent state**: `θ · θ = θ` for `θ = (Θ ⊗ 1) η`, `Θ Θ = Θ`. -/
theorem stateMul_bent_self (snake : R.Snake) {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ)
    (hidem : ocomp laws Θ Θ = Θ) :
    stateMul laws b (ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b))
        (ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b)) =
      ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b) := by
  rw [← physLMul_ocomp_state _ (obimod_bent hΘ).1, physLMul_bent snake hΘ, ocomp_assoc,
    ← otensor_ocomp_oid _ _ hΘ, hidem]

/-- **The bend of a self-adjoint map is fixed by the reflection**: `θ♯ = θ` (`L_{θ♯} = L_θ^* = Θ^* ⊗ 1`). -/
theorem physReflect_bent (snake : R.Snake) {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ)
    (hadj : oadj laws Θ = Θ) :
    physReflect laws b (ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b)) =
      ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b) := by
  set θ := ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b) with hθdef
  have hθ : R.OBimod laws θ := obimod_bent hΘ
  have hη := obimod_ocup laws b
  have h1 : physLMul laws b (physReflect laws b θ) = physLMul laws b θ := by
    rw [← oadj_physLMul snake hθ, hθdef, physLMul_bent snake hΘ,
      oadj_otensor laws _ _ hΘ.2.2 (leftComm_oid laws _), hadj, oadj_oid]
  calc physReflect laws b θ = stateMul laws b (physReflect laws b θ) (ocup laws b) :=
        (stateMul_cup_right snake _ (obimod_physReflect hθ)).symm
    _ = ocomp laws (physLMul laws b (physReflect laws b θ)) (ocup laws b) :=
        (physLMul_ocomp_state _ hη.1).symm
    _ = ocomp laws (physLMul laws b θ) (ocup laws b) := by rw [h1]
    _ = stateMul laws b θ (ocup laws b) := physLMul_ocomp_state _ hη.1
    _ = θ := stateMul_cup_right snake θ hθ

/-! ### Right multiplication -/

/-- **A bimodule state on the right passes the product**: `(1 ⊗ y) μ = (μ ⊗ 1)(1 ⊗ y)`. -/
theorem oid_otensor_state_physMul {y : R.OMap [] [b, R.dual b]} (hy : R.OBimod laws y) :
    ocomp laws (otensor laws (oid laws [b, R.dual b]) y) (physMul laws b) =
      ocomp laws (otensor laws (physMul laws b) (oid laws [b, R.dual b]))
        (otensor laws (oid laws [b, R.dual b, b, R.dual b]) y) := by
  have hμ := obimod_physMul laws b
  have a1 := oid_otensor_comp_otensor_oid (laws := laws) (physMul laws b) y hμ hy
  have hnil : otensor laws (physMul laws b) (oid laws []) = physMul laws b := by
    rw [otensor_oid_nil laws _ hμ.1]
    rfl
  rw [hnil] at a1
  exact a1.trans (otensor_oid_comp_oid_otensor (laws := laws) (physMul laws b) y hy.1).symm

/-- `(x ⊗ 1_{HH})(1_H ⊗ y) = (1_{HH} ⊗ y)(x ⊗ 1_H)`: both are `x ⊗ 1_H ⊗ y`. -/
theorem state_oid_state_comm {x y : R.OMap [] [b, R.dual b]} (hx : R.OBimod laws x) (hy : R.OBimod laws y) :
    ocomp laws (v := [b, R.dual b, b, R.dual b]) (otensor laws x (oid laws [b, R.dual b, b, R.dual b]))
        (otensor laws (oid laws [b, R.dual b]) y) =
      ocomp laws (v := [b, R.dual b, b, R.dual b]) (otensor laws (oid laws [b, R.dual b, b, R.dual b]) y)
        (otensor laws x (oid laws [b, R.dual b])) := by
  have hxy : R.OBimod laws (otensor laws (oid laws [b, R.dual b]) y) := obimod_otensor (obimod_oid laws _) hy
  have hx1 : R.OBimod laws (otensor laws x (oid laws [b, R.dual b])) := obimod_otensor hx (obimod_oid laws _)
  -- the left side is `x ⊗ (1 ⊗ y)`
  have e1 : ocomp laws (v := [b, R.dual b, b, R.dual b]) (otensor laws x (oid laws [b, R.dual b, b, R.dual b]))
      (otensor laws (oid laws [b, R.dual b]) y) = otensor laws x (otensor laws (oid laws [b, R.dual b]) y) := by
    have a1 := otensor_oid_comp_oid_otensor (laws := laws) x (otensor laws (oid laws [b, R.dual b]) y) hxy.1
    rw [oid_nil_otensor laws _ hxy.1] at a1
    exact a1
  -- the right side is `(x ⊗ 1) ⊗ y`
  have e2 : ocomp laws (v := [b, R.dual b, b, R.dual b]) (otensor laws (oid laws [b, R.dual b, b, R.dual b]) y)
      (otensor laws x (oid laws [b, R.dual b])) = otensor laws (otensor laws x (oid laws [b, R.dual b])) y := by
    have a2 := oid_otensor_comp_otensor_oid (laws := laws) (otensor laws x (oid laws [b, R.dual b])) y hx1 hy
    have hnil : otensor laws (otensor laws x (oid laws [b, R.dual b])) (oid laws []) =
        otensor laws x (oid laws [b, R.dual b]) := by
      rw [otensor_oid_nil laws _ hx1.1]
      rfl
    rw [hnil] at a2
    exact a2
  rw [e1, e2, otensor_assoc]
  rfl

/-- **Left and right multiplications commute**: `L_x R_y = R_y L_x` (associativity). -/
theorem physLMul_physRMul_comm {x y : R.OMap [] [b, R.dual b]} (hx : R.OBimod laws x) (hy : R.OBimod laws y) :
    ocomp laws (physLMul laws b x) (physRMul laws b y) = ocomp laws (physRMul laws b y) (physLMul laws b x) := by
  have hμ := obimod_physMul laws b
  have h1 := state_otensor_comm x (physMul laws b) hx hμ
  have h2 := oid_otensor_state_physMul (laws := laws) hy
  have h3 := state_oid_state_comm hx hy
  unfold physLMul physRMul
  calc ocomp laws (ocomp laws (physMul laws b) (otensor laws x (oid laws [b, R.dual b])))
        (ocomp laws (physMul laws b) (otensor laws (oid laws [b, R.dual b]) y))
      = ocomp laws (physMul laws b) (ocomp laws (ocomp laws (otensor laws x (oid laws [b, R.dual b]))
          (physMul laws b)) (otensor laws (oid laws [b, R.dual b]) y)) := by
        simp only [ocomp_assoc]
    _ = ocomp laws (physMul laws b) (ocomp laws (v := [b, R.dual b, b, R.dual b])
          (ocomp laws (otensor laws (oid laws [b, R.dual b]) (physMul laws b))
            (otensor laws x (oid laws [b, R.dual b, b, R.dual b]))) (otensor laws (oid laws [b, R.dual b]) y)) := by
        rw [h1]
    _ = ocomp laws (ocomp laws (physMul laws b) (otensor laws (physMul laws b) (oid laws [b, R.dual b])))
          (ocomp laws (v := [b, R.dual b, b, R.dual b]) (otensor laws x (oid laws [b, R.dual b, b, R.dual b]))
            (otensor laws (oid laws [b, R.dual b]) y)) := by
        rw [phys_assoc laws b]
        simp only [ocomp_assoc]
    _ = ocomp laws (ocomp laws (physMul laws b) (otensor laws (physMul laws b) (oid laws [b, R.dual b])))
          (ocomp laws (v := [b, R.dual b, b, R.dual b]) (otensor laws (oid laws [b, R.dual b, b, R.dual b]) y)
            (otensor laws x (oid laws [b, R.dual b]))) := by
        rw [h3]
    _ = ocomp laws (physMul laws b) (ocomp laws (v := [b, R.dual b, b, R.dual b])
          (ocomp laws (otensor laws (physMul laws b) (oid laws [b, R.dual b]))
            (otensor laws (oid laws [b, R.dual b, b, R.dual b]) y))
          (otensor laws x (oid laws [b, R.dual b]))) := by
        simp only [ocomp_assoc]
    _ = ocomp laws (physMul laws b) (ocomp laws (v := [b, R.dual b, b, R.dual b])
          (ocomp laws (otensor laws (oid laws [b, R.dual b]) y) (physMul laws b))
          (otensor laws x (oid laws [b, R.dual b]))) := by
        rw [← h2]
    _ = ocomp laws (ocomp laws (physMul laws b) (otensor laws (oid laws [b, R.dual b]) y))
          (ocomp laws (physMul laws b) (otensor laws x (oid laws [b, R.dual b]))) := by
        simp only [ocomp_assoc]

/-- **Right multiplication is anti-multiplicative**: `R_x R_y = R_{y · x}`. -/
theorem physRMul_comp {x y : R.OMap [] [b, R.dual b]} (hx : R.OBimod laws x) (hy : R.OBimod laws y) :
    ocomp laws (physRMul laws b x) (physRMul laws b y) = physRMul laws b (stateMul laws b y x) := by
  have hμ := obimod_physMul laws b
  -- `(1_{HH} ⊗ x)(1_H ⊗ y) = 1_H ⊗ (y ⊗ x)`
  have k1 : ocomp laws (v := [b, R.dual b, b, R.dual b]) (otensor laws (oid laws [b, R.dual b, b, R.dual b]) x)
      (otensor laws (oid laws [b, R.dual b]) y) =
        (otensor laws (oid laws [b, R.dual b]) (otensor laws y x) :
          R.OMap [b, R.dual b] [b, R.dual b, b, R.dual b, b, R.dual b]) := by
    have e : otensor laws (oid laws [b, R.dual b, b, R.dual b]) x =
        otensor laws (oid laws [b, R.dual b]) (otensor laws (oid laws [b, R.dual b]) x) := by
      show otensor laws (oid laws ([b, R.dual b] ++ [b, R.dual b])) x = _
      rw [← otensor_oid_oid laws [b, R.dual b] [b, R.dual b], otensor_assoc]
      rfl
    have e' : otensor laws (oid laws [b, R.dual b]) y =
        otensor laws (oid laws [b, R.dual b]) (otensor laws y (oid laws [])) := by
      rw [otensor_oid_nil laws _ hy.1]
      rfl
    rw [e, e', ← oid_otensor_ocomp _ _ (obimod_otensor (obimod_oid laws _) hx),
      oid_otensor_comp_otensor_oid y x hy hx]
  have h2 := oid_otensor_state_physMul (laws := laws) hx
  unfold physRMul stateMul
  calc ocomp laws (ocomp laws (physMul laws b) (otensor laws (oid laws [b, R.dual b]) x))
        (ocomp laws (physMul laws b) (otensor laws (oid laws [b, R.dual b]) y))
      = ocomp laws (physMul laws b) (ocomp laws (ocomp laws (otensor laws (oid laws [b, R.dual b]) x)
          (physMul laws b)) (otensor laws (oid laws [b, R.dual b]) y)) := by
        simp only [ocomp_assoc]
    _ = ocomp laws (physMul laws b) (ocomp laws (v := [b, R.dual b, b, R.dual b])
          (ocomp laws (otensor laws (physMul laws b) (oid laws [b, R.dual b]))
            (otensor laws (oid laws [b, R.dual b, b, R.dual b]) x)) (otensor laws (oid laws [b, R.dual b]) y)) := by
        rw [h2]
    _ = ocomp laws (ocomp laws (physMul laws b) (otensor laws (oid laws [b, R.dual b]) (physMul laws b)))
          (otensor laws (oid laws [b, R.dual b]) (otensor laws y x)) := by
        rw [← k1, ← phys_assoc laws b]
        simp only [ocomp_assoc]
    _ = ocomp laws (physMul laws b)
          (otensor laws (oid laws [b, R.dual b]) (ocomp laws (physMul laws b) (otensor laws y x))) := by
        rw [oid_otensor_ocomp _ _ hμ]
        simp only [ocomp_assoc]

/-- **Right multiplication passes the product**: `μ (1 ⊗ R_y) = R_y μ` (associativity). -/
theorem physMul_oid_otensor_physRMul {y : R.OMap [] [b, R.dual b]} (hy : R.OBimod laws y) :
    ocomp laws (physMul laws b) (otensor laws (oid laws [b, R.dual b]) (physRMul laws b y)) =
      ocomp laws (physRMul laws b y) (physMul laws b) := by
  have hμ := obimod_physMul laws b
  have k1 : otensor laws (oid laws [b, R.dual b]) (otensor laws (oid laws [b, R.dual b]) y) =
      otensor laws (oid laws [b, R.dual b, b, R.dual b]) y := by
    show _ = otensor laws (oid laws ([b, R.dual b] ++ [b, R.dual b])) y
    rw [← otensor_oid_oid laws [b, R.dual b] [b, R.dual b], otensor_assoc]
    rfl
  unfold physRMul
  rw [oid_otensor_ocomp _ _ hμ, k1, ocomp_assoc, ← phys_assoc laws b, ← ocomp_assoc,
    ← oid_otensor_state_physMul hy, ocomp_assoc]

/-- **The middle associativity**: `μ (R_y ⊗ 1) = μ (1 ⊗ L_y)`. -/
theorem physMul_physRMul_otensor {y : R.OMap [] [b, R.dual b]} (hy : R.OBimod laws y) :
    ocomp laws (physMul laws b) (otensor laws (physRMul laws b y) (oid laws [b, R.dual b])) =
      ocomp laws (physMul laws b) (otensor laws (oid laws [b, R.dual b]) (physLMul laws b y)) := by
  have hμ := obimod_physMul laws b
  have h1y : R.OBimod laws (otensor laws (oid laws [b, R.dual b]) y) := obimod_otensor (obimod_oid laws _) hy
  have k : otensor laws (otensor laws (oid laws [b, R.dual b]) y) (oid laws [b, R.dual b]) =
      otensor laws (oid laws [b, R.dual b]) (otensor laws y (oid laws [b, R.dual b])) := by
    rw [otensor_assoc]
    rfl
  unfold physRMul physLMul
  rw [otensor_ocomp_oid _ _ h1y, oid_otensor_ocomp _ _ hμ, ocomp_assoc, ocomp_assoc, phys_assoc laws b, k]

variable (laws b) in
/-- **The corner of the letter algebra at a state** `θ` (Lemma 15.17: `H_Y = θ H θ` for the selected piece):
`Q = L_θ R_θ`, `x ↦ θ x θ`. -/
def letterCorner (θ : R.OMap [] [b, R.dual b]) : R.OMap [b, R.dual b] [b, R.dual b] :=
  ocomp laws (physLMul laws b θ) (physRMul laws b θ)

/-- The letter corner of a bimodule state is a bimodule map. -/
theorem obimod_letterCorner {θ : R.OMap [] [b, R.dual b]} (hθ : R.OBimod laws θ) :
    R.OBimod laws (letterCorner laws b θ) :=
  obimod_ocomp (obimod_physLMul hθ) (obimod_physRMul hθ)

/-- **The corner fixes its idempotent**: `Q θ = θ θ θ = θ`. -/
theorem letterCorner_self {θ : R.OMap [] [b, R.dual b]} (hθ : R.OBimod laws θ) (hθθ : stateMul laws b θ θ = θ) :
    ocomp laws (letterCorner laws b θ) θ = θ := by
  unfold letterCorner
  rw [← ocomp_assoc, physRMul_ocomp_state hθ hθ, hθθ, physLMul_ocomp_state _ hθ.1, hθθ]

/-- **The corner at an idempotent state is idempotent**: `L R L R = L L R R = L_{θ θ} R_{θ θ}`. -/
theorem letterCorner_idem {θ : R.OMap [] [b, R.dual b]} (hθ : R.OBimod laws θ) (hθθ : stateMul laws b θ θ = θ) :
    ocomp laws (letterCorner laws b θ) (letterCorner laws b θ) = letterCorner laws b θ := by
  have hc := physLMul_physRMul_comm (laws := laws) (b := b) hθ hθ
  unfold letterCorner
  calc ocomp laws (ocomp laws (physLMul laws b θ) (physRMul laws b θ))
        (ocomp laws (physLMul laws b θ) (physRMul laws b θ))
      = ocomp laws (physLMul laws b θ) (ocomp laws (ocomp laws (physRMul laws b θ) (physLMul laws b θ))
          (physRMul laws b θ)) := by simp only [ocomp_assoc]
    _ = ocomp laws (physLMul laws b θ) (ocomp laws (ocomp laws (physLMul laws b θ) (physRMul laws b θ))
          (physRMul laws b θ)) := by rw [← hc]
    _ = ocomp laws (ocomp laws (physLMul laws b θ) (physLMul laws b θ))
          (ocomp laws (physRMul laws b θ) (physRMul laws b θ)) := by simp only [ocomp_assoc]
    _ = ocomp laws (physLMul laws b θ) (physRMul laws b θ) := by
        rw [physLMul_comp hθ hθ, physRMul_comp hθ hθ, hθθ]

/-- The product of the corner: `μ (Q ⊗ Q) = Q μ (1 ⊗ L_θ)` at an idempotent state. -/
theorem physMul_letterCorner_eq {θ : R.OMap [] [b, R.dual b]} (hθ : R.OBimod laws θ)
    (hθθ : stateMul laws b θ θ = θ) :
    ocomp laws (physMul laws b) (otensor laws (letterCorner laws b θ) (letterCorner laws b θ)) =
      ocomp laws (letterCorner laws b θ)
        (ocomp laws (physMul laws b) (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ))) := by
  have hL := obimod_physLMul (laws := laws) (b := b) hθ
  have hR := obimod_physRMul (laws := laws) (b := b) hθ
  have hQ := obimod_letterCorner (laws := laws) (b := b) hθ
  have hc := physLMul_physRMul_comm (laws := laws) (b := b) hθ hθ
  have hLL : ocomp laws (physLMul laws b θ) (physLMul laws b θ) = physLMul laws b θ := by
    rw [physLMul_comp hθ hθ, hθθ]
  rw [← ocomp_otensor_oid_oid_otensor _ _ hQ]
  unfold letterCorner
  rw [otensor_ocomp_oid _ _ hR, oid_otensor_ocomp _ _ hL]
  calc ocomp laws (physMul laws b)
        (ocomp laws (ocomp laws (otensor laws (physLMul laws b θ) (oid laws [b, R.dual b]))
            (otensor laws (physRMul laws b θ) (oid laws [b, R.dual b])))
          (ocomp laws (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ))
            (otensor laws (oid laws [b, R.dual b]) (physRMul laws b θ))))
      = ocomp laws (ocomp laws (physMul laws b) (otensor laws (physLMul laws b θ) (oid laws [b, R.dual b])))
          (ocomp laws (otensor laws (physRMul laws b θ) (oid laws [b, R.dual b]))
            (ocomp laws (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ))
              (otensor laws (oid laws [b, R.dual b]) (physRMul laws b θ)))) := by
        simp only [ocomp_assoc]
    _ = ocomp laws (ocomp laws (physLMul laws b θ) (physMul laws b))
          (ocomp laws (otensor laws (physRMul laws b θ) (oid laws [b, R.dual b]))
            (ocomp laws (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ))
              (otensor laws (oid laws [b, R.dual b]) (physRMul laws b θ)))) := by
        rw [physMul_physLMul_otensor hθ]
    _ = ocomp laws (physLMul laws b θ)
          (ocomp laws (ocomp laws (physMul laws b) (otensor laws (physRMul laws b θ) (oid laws [b, R.dual b])))
            (ocomp laws (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ))
              (otensor laws (oid laws [b, R.dual b]) (physRMul laws b θ)))) := by
        simp only [ocomp_assoc]
    _ = ocomp laws (physLMul laws b θ)
          (ocomp laws (ocomp laws (physMul laws b) (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ)))
            (ocomp laws (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ))
              (otensor laws (oid laws [b, R.dual b]) (physRMul laws b θ)))) := by
        rw [physMul_physRMul_otensor hθ]
    _ = ocomp laws (physLMul laws b θ) (ocomp laws (physMul laws b)
          (ocomp laws (ocomp laws (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ))
              (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ)))
            (otensor laws (oid laws [b, R.dual b]) (physRMul laws b θ)))) := by
        simp only [ocomp_assoc]
    _ = ocomp laws (physLMul laws b θ) (ocomp laws (physMul laws b)
          (ocomp laws (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ))
            (otensor laws (oid laws [b, R.dual b]) (physRMul laws b θ)))) := by
        rw [← oid_otensor_ocomp _ _ hL, hLL]
    _ = ocomp laws (physLMul laws b θ) (ocomp laws (physMul laws b)
          (ocomp laws (otensor laws (oid laws [b, R.dual b]) (physRMul laws b θ))
            (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ)))) := by
        rw [← oid_otensor_ocomp _ _ hL, hc, oid_otensor_ocomp _ _ hR]
    _ = ocomp laws (physLMul laws b θ)
          (ocomp laws (ocomp laws (physMul laws b) (otensor laws (oid laws [b, R.dual b]) (physRMul laws b θ)))
            (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ))) := by
        simp only [ocomp_assoc]
    _ = ocomp laws (physLMul laws b θ)
          (ocomp laws (ocomp laws (physRMul laws b θ) (physMul laws b))
            (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ))) := by
        rw [physMul_oid_otensor_physRMul hθ]
    _ = ocomp laws (ocomp laws (physLMul laws b θ) (physRMul laws b θ))
          (ocomp laws (physMul laws b) (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ))) := by
        simp only [ocomp_assoc]

/-- **The range of the corner is closed under the product** (Lemma 15.17): `Q μ (Q ⊗ Q) = μ (Q ⊗ Q)`. -/
theorem letterCorner_mul {θ : R.OMap [] [b, R.dual b]} (hθ : R.OBimod laws θ) (hθθ : stateMul laws b θ θ = θ) :
    ocomp laws (letterCorner laws b θ)
        (ocomp laws (physMul laws b) (otensor laws (letterCorner laws b θ) (letterCorner laws b θ))) =
      ocomp laws (physMul laws b) (otensor laws (letterCorner laws b θ) (letterCorner laws b θ)) := by
  rw [physMul_letterCorner_eq hθ hθθ, ocomp_assoc, letterCorner_idem hθ hθθ]

/-- **The corner is self-adjoint when the right multiplication is**: with `θ♯ = θ`, `L_θ^* = L_{θ♯} = L_θ`, so
`Q^* = R_θ^* L_θ^* = R_θ L_θ = Q`. -/
theorem oadj_letterCorner_of (snake : R.Snake) {θ : R.OMap [] [b, R.dual b]} (hθ : R.OBimod laws θ)
    (hθs : physReflect laws b θ = θ) (hR : oadj laws (physRMul laws b θ) = physRMul laws b θ) :
    oadj laws (letterCorner laws b θ) = letterCorner laws b θ := by
  unfold letterCorner
  rw [oadj_ocomp, hR, oadj_physLMul snake hθ, hθs, physLMul_physRMul_comm hθ hθ]

/-- **The corner leaves the copairing invariant when the right multiplication does**: from
`(R_θ ⊗ 1) c = (1 ⊗ L_θ) c` and `(L_θ ⊗ 1) c = μ^* θ = (1 ⊗ R_θ) c`, `(Q ⊗ 1) c = (1 ⊗ Q) c`. -/
theorem letterCorner_copair_of (snake : R.Snake) {θ : R.OMap [] [b, R.dual b]} (hθ : R.OBimod laws θ)
    (hRc : ocomp laws (otensor laws (physRMul laws b θ) (oid laws [b, R.dual b])) (physCopair laws b) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ)) (physCopair laws b)) :
    ocomp laws (otensor laws (letterCorner laws b θ) (oid laws [b, R.dual b])) (physCopair laws b) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) (letterCorner laws b θ)) (physCopair laws b) := by
  have hL := obimod_physLMul (laws := laws) (b := b) hθ
  have hR := obimod_physRMul (laws := laws) (b := b) hθ
  have hLR : ocomp laws (otensor laws (physLMul laws b θ) (oid laws [b, R.dual b]))
      (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ)) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ))
        (otensor laws (physLMul laws b θ) (oid laws [b, R.dual b])) :=
    (ocomp_otensor_oid_oid_otensor _ _ hL).trans (ocomp_oid_otensor_otensor_oid _ _ hL hL).symm
  have hcop : ocomp laws (otensor laws (physLMul laws b θ) (oid laws [b, R.dual b])) (physCopair laws b) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) (physRMul laws b θ)) (physCopair laws b) :=
    (physLMul_copair snake hθ).trans (physRMul_copair snake hθ).symm
  unfold letterCorner
  rw [otensor_ocomp_oid _ _ hR, oid_otensor_ocomp _ _ hL, ← ocomp_assoc, hRc, ocomp_assoc, hLR, ← ocomp_assoc,
    hcop, ocomp_assoc]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
