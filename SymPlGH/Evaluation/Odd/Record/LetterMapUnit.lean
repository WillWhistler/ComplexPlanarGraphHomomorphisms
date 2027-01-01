module

public import SymPlGH.Evaluation.Odd.Record.LetterUnitLaw
public import SymPlGH.Evaluation.Odd.Record.BendTrace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import SymPlGH.Evaluation.Odd.Record.PassageTwo

/-!
# Left and right multiplication in the letter algebra `[b, b^v]`

Lemma 15.17 (the letter algebra and its reflection; standard bends; `H_Y = Y Y^v`).

For a bimodule state `y` of `[b, b^v]` write `L_y = μ (y ⊗ 1)` and `R_y = μ (1 ⊗ y)` for left and right
multiplication, `c = μ^* η` for the copairing of the letter algebra and `y♯ = (y^* ⊗ 1) c` for the
reflection.

* `phys_frobLeft`: the second Frobenius law `(1 ⊗ μ)(μ^* ⊗ 1) = μ^* μ` (the adjoint of `phys_frob`);
* `state_otensor_comm`: a bimodule state passes a bimodule map, `(y ⊗ 1) g = (1 ⊗ g)(y ⊗ 1)`;
* `oadj_physLMul`: `L_y^* = L_{y♯}`, as maps `[b, b^v] → [b, b^v]`: `μ (y♯ ⊗ 1) = (y^* ⊗ 1)(1 ⊗ μ)(μ^* ⊗ 1)(η ⊗ 1)
  = (y^* ⊗ 1) μ^* μ (η ⊗ 1) = (y^* ⊗ 1) μ^*`;
* `physLMul_comp`: `L_x L_y = L_{x · y}`; `physMul_physLMul_otensor`: `μ (L_y ⊗ 1) = L_y μ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) (b : Fin R.letters)

/-- Left multiplication `L_y = μ (y ⊗ 1)` by a state of the letter algebra. -/
def physLMul (y : R.OMap [] [b, R.dual b]) : R.OMap [b, R.dual b] [b, R.dual b] :=
  ocomp laws (physMul laws b) (otensor laws y (oid laws [b, R.dual b]))

/-- Right multiplication `R_y = μ (1 ⊗ y)` by a state of the letter algebra. -/
def physRMul (y : R.OMap [] [b, R.dual b]) : R.OMap [b, R.dual b] [b, R.dual b] :=
  ocomp laws (physMul laws b) (otensor laws (oid laws [b, R.dual b]) y)

/-- The copairing `c = μ^* η` of the letter algebra. -/
def physCopair : R.OMap [] [b, R.dual b, b, R.dual b] :=
  ocomp laws (oadj laws (physMul laws b)) (ocup laws b)

variable {laws b}

/-- Left multiplication by a bimodule state in the letter algebra is a bimodule map. -/
theorem obimod_physLMul {y : R.OMap [] [b, R.dual b]} (hy : R.OBimod laws y) : R.OBimod laws (physLMul laws b y) :=
  obimod_ocomp (obimod_physMul laws b) (obimod_otensor hy (obimod_oid laws _))

/-- Right multiplication by a bimodule state in the letter algebra is a bimodule map. -/
theorem obimod_physRMul {y : R.OMap [] [b, R.dual b]} (hy : R.OBimod laws y) : R.OBimod laws (physRMul laws b y) :=
  obimod_ocomp (obimod_physMul laws b) (obimod_otensor (obimod_oid laws _) hy)

/-- The copairing of the letter algebra is a bimodule map. -/
theorem obimod_physCopair : R.OBimod laws (physCopair laws b) :=
  obimod_ocomp (obimod_oadj laws (obimod_physMul laws b)) (obimod_ocup laws b)

variable (laws b)

/-- **The second Frobenius law** `(1 ⊗ μ)(μ^* ⊗ 1) = μ^* μ`. -/
theorem phys_frobLeft :
    ocomp laws (u := [b, R.dual b, b, R.dual b]) (v := [b, R.dual b, b, R.dual b, b, R.dual b])
        (w := [b, R.dual b, b, R.dual b])
        (otensor laws (oid laws [b, R.dual b]) (physMul laws b))
        (otensor laws (oadj laws (physMul laws b)) (oid laws [b, R.dual b])) =
      ocomp laws (oadj laws (physMul laws b)) (physMul laws b) := by
  have hμ := obimod_physMul laws b
  have h := congrArg (oadj laws) (phys_frob laws b)
  rw [oadj_ocomp, oadj_ocomp, oadj_oadj laws _ hμ.1,
    oadj_otensor laws _ _ hμ.2.2 (leftComm_oid laws _),
    oadj_otensor laws _ _ (olin_oid _) (obimod_oadj laws hμ).2.1, oadj_oid] at h
  rw [oadj_oadj laws _ hμ.1] at h
  exact h


/-! ### Interchange with identities -/

section Interchange

variable {laws}

/-- `(f ⊗ 1)(1 ⊗ g) = f ⊗ g` for a left-linear `g`. -/
theorem otensor_oid_comp_oid_otensor {u v u' v' : List (Fin R.letters)} (f : R.OMap u v) (g : R.OMap u' v')
    (hg : R.LeftLinear g) :
    ocomp laws (otensor laws f (oid laws v')) (otensor laws (oid laws u) g) = otensor laws f g := by
  rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
    ocomp_oid_left laws _ hg]

/-- `(1 ⊗ g)(f ⊗ 1) = f ⊗ g` for bimodule maps `f`, `g`. -/
theorem oid_otensor_comp_otensor_oid {u v u' v' : List (Fin R.letters)} (f : R.OMap u v) (g : R.OMap u' v')
    (hf : R.OBimod laws f) (hg : R.OBimod laws g) :
    ocomp laws (otensor laws (oid laws v) g) (otensor laws f (oid laws u')) = otensor laws f g := by
  rw [otensor_ocomp_obimod laws _ _ _ _ hf hg, ocomp_oid_left laws _ hf.1, ocomp_oid_right]

/-- **A bimodule state passes a bimodule map**: `(y ⊗ 1) g = (1 ⊗ g)(y ⊗ 1)`. -/
theorem state_otensor_comm {w u v : List (Fin R.letters)} (y : R.OMap [] w) (g : R.OMap u v)
    (hy : R.OBimod laws y) (hg : R.OBimod laws g) :
    ocomp laws (otensor laws y (oid laws v)) g =
      ocomp laws (otensor laws (oid laws w) g) (otensor laws y (oid laws u)) := by
  have a1 := otensor_oid_comp_oid_otensor (laws := laws) y g hg.1
  rw [oid_nil_otensor laws _ hg.1] at a1
  exact a1.trans (oid_otensor_comp_otensor_oid y g hy hg).symm

end Interchange

variable {laws b}

/-- `μ (y ⊗ 1_{ww}) = (y ⊗ 1_w)(1_w ⊗ μ)` for a bimodule map `y : [b, b^v] → []`: both are `y ⊗ μ`. -/
theorem physMul_otensor_left {y : R.OMap [b, R.dual b] []} (hy : R.OBimod laws y) :
    ocomp laws (physMul laws b) (otensor laws y (oid laws [b, R.dual b, b, R.dual b])) =
      ocomp laws (v := [b, R.dual b, b, R.dual b]) (otensor laws y (oid laws [b, R.dual b]))
        (otensor laws (oid laws [b, R.dual b]) (physMul laws b)) := by
  have hμ := obimod_physMul laws b
  have k1 := otensor_ocomp_obimod laws (oid laws []) (physMul laws b) y (oid laws [b, R.dual b, b, R.dual b])
    hy hμ
  rw [ocomp_oid_left laws _ hy.1, ocomp_oid_right, oid_nil_otensor laws _ hμ.1] at k1
  have k2 := otensor_ocomp_obimod laws y (oid laws [b, R.dual b]) (oid laws [b, R.dual b]) (physMul laws b)
    (obimod_oid laws _) (obimod_oid laws _)
  rw [ocomp_oid_right, ocomp_oid_left laws _ hμ.1] at k2
  exact k1.trans k2.symm

/-- **Left multiplication has the reflection as adjoint, as maps**: `L_y^* = L_{y♯}`. -/
theorem oadj_physLMul (snake : R.Snake) {y : R.OMap [] [b, R.dual b]} (hy : R.OBimod laws y) :
    oadj laws (physLMul laws b y) = physLMul laws b (physReflect laws b y) := by
  have hμ := obimod_physMul laws b
  have hμd := obimod_oadj laws hμ
  have hyd := obimod_oadj laws hy
  have hη := obimod_ocup laws b
  have hc : R.OBimod laws (physCopair laws b) := obimod_physCopair
  -- the right side
  have s1 : otensor laws (physReflect laws b y) (oid laws [b, R.dual b]) =
      ocomp laws (otensor laws (otensor laws (oadj laws y) (oid laws [b, R.dual b])) (oid laws [b, R.dual b]))
        (otensor laws (physCopair laws b) (oid laws [b, R.dual b])) :=
    otensor_ocomp_oid _ _ hc _
  have s2 : otensor laws (otensor laws (oadj laws y) (oid laws [b, R.dual b])) (oid laws [b, R.dual b]) =
      otensor laws (oadj laws y) (oid laws [b, R.dual b, b, R.dual b]) := by
    rw [otensor_assoc, otensor_oid_oid]
    rfl
  have s3 : otensor laws (physCopair laws b) (oid laws [b, R.dual b]) =
      ocomp laws (otensor laws (oadj laws (physMul laws b)) (oid laws [b, R.dual b]))
        (otensor laws (ocup laws b) (oid laws [b, R.dual b])) :=
    otensor_ocomp_oid _ _ hη _
  have s4 := physMul_otensor_left (b := b) hyd
  have s5 := phys_frobLeft laws b
  have s6 := phys_unitL laws b snake
  unfold physLMul
  rw [s1, s2, s3, ocomp_assoc, s4, ← ocomp_assoc,
    ocomp_assoc laws (otensor laws (oid laws [b, R.dual b]) (physMul laws b)), s5, ← ocomp_assoc, s6,
    ocomp_oid_right, oadj_ocomp, oadj_otensor laws _ _ hy.2.2 (leftComm_oid laws _), oadj_oid]

/-- **Left multiplication is multiplicative**: `L_x L_y = L_{x · y}`. -/
theorem physLMul_comp {x y : R.OMap [] [b, R.dual b]} (hx : R.OBimod laws x) (hy : R.OBimod laws y) :
    ocomp laws (physLMul laws b x) (physLMul laws b y) = physLMul laws b (stateMul laws b x y) := by
  have hμ := obimod_physMul laws b
  -- `(x ⊗ 1_w) μ = (1_w ⊗ μ)(x ⊗ 1_{ww})`
  have k1 : ocomp laws (u := [b, R.dual b, b, R.dual b]) (v := [b, R.dual b]) (w := [b, R.dual b, b, R.dual b])
      (otensor laws (u := []) (v := [b, R.dual b]) x (oid laws [b, R.dual b])) (physMul laws b) =
      ocomp laws (v := [b, R.dual b, b, R.dual b, b, R.dual b])
        (otensor laws (oid laws [b, R.dual b]) (physMul laws b))
        (otensor laws (u := []) (v := [b, R.dual b]) x (oid laws [b, R.dual b, b, R.dual b])) := by
    exact state_otensor_comm x (physMul laws b) hx hμ
  -- `(x ⊗ 1_{ww})(y ⊗ 1_w) = (x ⊗ y) ⊗ 1_w`
  have k2 : ocomp laws (otensor laws (u := []) (v := [b, R.dual b]) x (oid laws [b, R.dual b, b, R.dual b]))
      (otensor laws (u := []) (v := [b, R.dual b]) y (oid laws [b, R.dual b])) =
      otensor laws (otensor laws x y) (oid laws [b, R.dual b]) := by
    have a1 := otensor_ocomp_obimod laws x (oid laws [b, R.dual b, b, R.dual b]) (oid laws [])
      (otensor laws (u := []) (v := [b, R.dual b]) y (oid laws [b, R.dual b])) (obimod_oid laws _) (obimod_oid laws _)
    rw [ocomp_oid_right, ocomp_oid_left laws (u := [b, R.dual b]) (v := [b, R.dual b, b, R.dual b]) _
      (leftLinear_otensor laws _ _), oid_nil_otensor laws _ (leftLinear_otensor laws _ _)] at a1
    rw [a1, otensor_assoc]
    rfl
  have k3 : otensor laws (stateMul laws b x y) (oid laws [b, R.dual b]) =
      ocomp laws (otensor laws (physMul laws b) (oid laws [b, R.dual b]))
        (otensor laws (otensor laws x y) (oid laws [b, R.dual b])) :=
    otensor_ocomp_oid _ _ (obimod_otensor hx hy) _
  unfold physLMul
  rw [k3, ← ocomp_assoc laws (physMul laws b), ocomp_assoc laws (otensor laws (u := []) (v := [b, R.dual b]) x
    (oid laws [b, R.dual b])), k1, ← ocomp_assoc laws (otensor laws (oid laws [b, R.dual b]) (physMul laws b)), k2,
    ocomp_assoc laws (physMul laws b), ← phys_assoc laws b, ← ocomp_assoc]

/-- `L_y ⊗ 1 = (μ ⊗ 1)(y ⊗ 1_{ww})`. -/
theorem physLMul_otensor_oid {y : R.OMap [] [b, R.dual b]} (hy : R.OBimod laws y) :
    otensor laws (physLMul laws b y) (oid laws [b, R.dual b]) =
      ocomp laws (otensor laws (physMul laws b) (oid laws [b, R.dual b]))
        (otensor laws (u := []) (v := [b, R.dual b]) y (oid laws [b, R.dual b, b, R.dual b])) := by
  unfold physLMul
  rw [otensor_ocomp_oid _ _ (obimod_otensor hy (obimod_oid laws _)), otensor_assoc, otensor_oid_oid]
  rfl

/-- **Left multiplication passes the product**: `μ (L_y ⊗ 1) = L_y μ` (associativity). -/
theorem physMul_physLMul_otensor {y : R.OMap [] [b, R.dual b]} (hy : R.OBimod laws y) :
    ocomp laws (physMul laws b) (otensor laws (physLMul laws b y) (oid laws [b, R.dual b])) =
      ocomp laws (physLMul laws b y) (physMul laws b) := by
  rw [physLMul_otensor_oid hy, ocomp_assoc, phys_assoc laws b]
  unfold physLMul
  rw [← ocomp_assoc laws (physMul laws b), ← ocomp_assoc laws (physMul laws b),
    state_otensor_comm y (physMul laws b) hy (obimod_physMul laws b)]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
