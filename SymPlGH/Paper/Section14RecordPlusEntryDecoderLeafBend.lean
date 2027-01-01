module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandLeaf
public import SymPlGH.Paper.Section14RecordPlusEntryPlainExprs

/-!
# The bend of the decoder against the readout (Lemma 14.37, Section 14.10)

A decoder `D : [] → Z A` and a readout `K : A → Z` whose values are related by the bend (the decoder capped against
`Aᵛ` is the readout after the identification `cp`) have their marked readings at the unit related by the bend at
every label (`hbend_of_value`): unmarked, the two sides are the readings of two expressions with the same value, and a
marked coupon is the resolution of its unmarked reading at the twist of its node, which is the same for both when the
colour letters have the trivial permutation. Coupons retyped along equalities of their words keep these properties
(`markedCoupon_cast`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (castSource)
open scoped BigOperators Kronecker

section Casts

variable {n : ℕ} {S : CouponSignature n}

/-- Retype the target of an expression along an equality of words. -/
def castTarget {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) : Expr S u v' := h ▸ e

@[simp] theorem arity_castTarget {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    Expr.arity (castTarget h e) = Expr.arity e := by
  subst h
  rfl

theorem comp_castSource_eq {u v v' w : List (Fin n)} (h : v' = v) (f : Expr S u v) (g : Expr S v' w) :
    Expr.comp f (castSource h g) = Expr.comp (castTarget h.symm f) g := by
  subst h
  rfl

theorem castSource_comp_eq {u u' v w : List (Fin n)} (h : u = u') (f : Expr S u v) (g : Expr S v w) :
    castSource h (Expr.comp f g) = Expr.comp (castSource h f) g := by
  subst h
  rfl

theorem castTarget_comp_eq {u v w w' : List (Fin n)} (h : w = w') (f : Expr S u v) (g : Expr S v w) :
    castTarget h (Expr.comp f g) = Expr.comp f (castTarget h g) := by
  subst h
  rfl

theorem castTarget_tensor_mid {A B C X W Z₀ Z : List (Fin n)} (hZ : Z₀ = Z) (h : X ++ (Z₀ ++ W) = X ++ (Z ++ W))
    (f : Expr S A X) (M : Expr S B Z₀) (g : Expr S C W) :
    castTarget h (Expr.tensor f (Expr.tensor M g)) = Expr.tensor f (Expr.tensor (castTarget hZ M) g) := by
  subst hZ
  rfl

variable {𝕜 : Type} [CommRing 𝕜] {dim : Fin n → ℕ}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}

theorem value_castST {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v)
    (o : WordIdx dim v') (x : WordIdx dim u') :
    Expr.value dim mat (castTarget hv (castSource hu e)) o x =
      Expr.value dim mat e (cast (congrArg (WordIdx dim) hv.symm) o) (cast (congrArg (WordIdx dim) hu.symm) x) := by
  subst hu hv
  rfl

theorem value_castSource {u u' v : List (Fin n)} (hu : u = u') (e : Expr S u v)
    (o : WordIdx dim v) (x : WordIdx dim u') :
    Expr.value dim mat (castSource hu e) o x = Expr.value dim mat e o (cast (congrArg (WordIdx dim) hu.symm) x) := by
  subst hu
  rfl

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H] {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}

theorem plainAt_castST {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') {e : Expr S u v}
    (he : PlainAt dim σ P mat e) : PlainAt dim σ P mat (castTarget hv (castSource hu e)) := by
  subst hu hv
  exact he

theorem plainAt_castSource {u u' v : List (Fin n)} (hu : u = u') {e : Expr S u v}
    (he : PlainAt dim σ P mat e) : PlainAt dim σ P mat (castSource hu e) := by
  subst hu
  exact he

/-- **Plain maps tensor** when the two words of the right arm have the same permutation. -/
theorem plainAt_tensor {u v u' v' : List (Fin n)} {f : Expr S u v} {g : Expr S u' v'}
    (hf : PlainAt dim σ P mat f) (hg : PlainAt dim σ P mat g) (pg : wordPerm σ u' = wordPerm σ v') :
    PlainAt dim σ P mat (Expr.tensor f g) := fun ρ => by
  have hl : leftLift σ u' ρ = leftLift σ v' ρ := by simp [leftLift, pg]
  have hc := Plain.cable (hf (leftLift σ u' ρ)) (hg ρ)
  rw [← leftLift_append, hl, ← leftLift_append] at hc
  refine hc.reindex (appendEquiv dim u u') (appendEquiv dim v v') ?_ ?_
  · rw [wordPassageAt_append_c σ P u u' (leftLift σ (u ++ u') ρ) (leftLift σ u' ρ)
      (wordPerm_mul_leftLift_append σ u u' ρ).symm]
    rw [hl]
  · rw [wordPassageAt_append_c σ P v v' (leftLift σ (v ++ v') ρ) (leftLift σ v' ρ)
      (wordPerm_mul_leftLift_append σ v v' ρ).symm]

end Casts

section Marked

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}

variable (A dim σ P mat Pi readers Θ code hr) in
/-- **A marked coupon**: its reading at the unit marked at its label vanishes off the labels, and at a label it is the
resolution of its unmarked reading at the twist of its node. -/
def MarkedCoupon {u v : List (Fin n)} (C : Expr S u v) : Prop :=
  (∀ (ρ : H) (t : Fin d), t ∉ Set.range code → liftU A dim σ P mat Pi readers Θ code hr ρ C [0] [t] = 0) ∧
  ∀ (ρ : H) (g : G), liftU A dim σ P mat Pi readers Θ code hr ρ C [0] [code g] =
    atUnit A (Expr.resolve (Pi (nodeTwist σ u v ρ) g) (leftExtend A (liftU A dim σ P mat Pi readers Θ code hr ρ C [] [])))

/-- **A coupon is a marked coupon.** -/
theorem markedCoupon_coupon (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (k : Fin S.coupons) : MarkedCoupon A dim σ P mat Pi readers Θ code hr (Expr.coupon (S := S) k) := by
  refine ⟨fun ρ t ht => ?_, fun ρ g => ?_⟩
  · simp only [liftU]
    rw [liftSum_coupon_of_not_mem A dim σ P mat Pi readers Θ code hr ρ k t ht]
    ext p q
    simp [atUnit]
  · simp only [liftU]
    rw [liftSum_coupon A dim σ P mat Pi readers Θ code hr ρ k g,
      liftSum_nil A dim σ P mat Pi readers Θ code hr complete readers_complete, completion_eq_leftExtend,
      atUnit_leftExtend]
    rfl

/-- **A marked coupon retyped along equalities of its words is a marked coupon.** -/
theorem markedCoupon_cast {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') {C : Expr S u v}
    (hC : MarkedCoupon A dim σ P mat Pi readers Θ code hr C) :
    MarkedCoupon A dim σ P mat Pi readers Θ code hr (castSource hu (castTarget hv C)) := by
  subst hu hv
  exact hC

end Marked

section Bend

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}

/-- The decoder capped against `Aᵛ`, unmarked, read at the unit. -/
theorem liftU_capped_nil (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (aV a : Fin n) (hσv : σ aV = 1) {Z : List (Fin n)} (D : Expr S [] (Z ++ [a]))
    (capS : Expr S ((Z ++ [a]) ++ [aV]) Z) (hcap : PlainAt dim σ P mat capS)
    (capv : WordIdx dim [a] → WordIdx dim [aV] → 𝕜)
    (hcapv : ∀ o x, Expr.value dim mat capS o x =
      (if (appendEquiv dim Z [a] (appendEquiv dim (Z ++ [a]) [aV] x).1).1 = o then 1 else 0) *
        capv (appendEquiv dim Z [a] (appendEquiv dim (Z ++ [a]) [aV] x).1).2 (appendEquiv dim (Z ++ [a]) [aV] x).2)
    (ρ : H) (i : Λ) (o : WordIdx dim Z) (q : Λ) (v : WordIdx dim [aV]) :
    liftU A dim σ P mat Pi readers Θ code hr ρ (Expr.comp (Expr.tensor D (Expr.id [aV])) capS) [] [] (i, o) (q, v) =
      ∑ x, capv x v * liftU A dim σ P mat Pi readers Θ code hr ρ D [] [] (i, (appendEquiv dim Z [a]).symm (o, x)) (q, ()) := by
  have hl2 : ∀ l, leftLift σ [aV] l = l := fun l => by simp [leftLift, hσv]
  have e1 := atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ (Expr.tensor D (Expr.id [aV])) capS
    (pf := []) (pg := []) [] (by simp)
  simp only [List.map_nil, List.append_nil, List.length_nil, List.drop_zero, List.take_zero] at e1
  have ecap := liftU_of_plain (A := A) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr) complete readers_complete ρ hcap
  simp only [liftU] at ecap ⊢
  rw [e1, ecap]
  have eX : ∀ p q, atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ (Expr.tensor D (Expr.id [aV])) [] []) p q = _ :=
    fun p q => by
      have := liftU_tensor_id_right (A := A) (σ := σ) (P := P) (mat := mat) (Pi := Pi) (Θ := Θ) (code := code)
        (hr := hr) complete readers_complete ρ D [aV] (pf := []) [] (by simp) rfl p q
      simp only [List.map_nil, List.append_nil] at this
      exact this
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [eX, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, hcapv, hl2, mul_ite, mul_one, mul_zero]
  simp (config := {maxSteps := 2000000}) only [sum_app2 (Z ++ [a]) [aV], sum_app2 Z [a], Equiv.apply_symm_apply]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, ite_and]
  rfl

/-- The readout after the identification, unmarked, read at the unit. -/
theorem liftU_cpK_nil (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    {aV a : Fin n} {Z : List (Fin n)} (K : Expr S [a] Z) (cp : Expr S [aV] [a]) (hcp : PlainAt dim σ P mat cp)
    (ρ : H) (i : Λ) (o : WordIdx dim Z) (q : Λ) (v : WordIdx dim [aV]) :
    liftU A dim σ P mat Pi readers Θ code hr ρ (Expr.comp cp K) [] [] (i, o) (q, v) =
      ∑ y, liftU A dim σ P mat Pi readers Θ code hr ρ K [] [] (i, o) (q, y) * Expr.value dim mat cp y v := by
  have e1 := atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ cp K
    (pf := []) (pg := []) [] (by simp)
  simp only [List.map_nil, List.append_nil, List.length_nil, List.drop_zero, List.take_zero] at e1
  have ecp := liftU_of_plain (A := A) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr) complete readers_complete ρ hcp
  simp only [liftU] at ecp ⊢
  rw [e1, ecp, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single q (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- **The bend of the decoder against the readout at every label**, from the bend of their values: the decoder `D`
capped against `Aᵛ` by `capS` has the value of the readout `K` after the identification `cp` (`hval`). -/
theorem hbend_of_value (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (aV a : Fin n) (hσv : σ aV = 1) (hσa : σ a = 1) {Z : List (Fin n)}
    (D : Expr S [] (Z ++ [a])) (K : Expr S [a] Z) (hD : MarkedCoupon A dim σ P mat Pi readers Θ code hr D)
    (hK : MarkedCoupon A dim σ P mat Pi readers Θ code hr K)
    (capS : Expr S ((Z ++ [a]) ++ [aV]) Z) (hcap : PlainAt dim σ P mat capS) (cp : Expr S [aV] [a])
    (hcp : PlainAt dim σ P mat cp) (capv : WordIdx dim [a] → WordIdx dim [aV] → 𝕜)
    (hcapv : ∀ o x, Expr.value dim mat capS o x =
      (if (appendEquiv dim Z [a] (appendEquiv dim (Z ++ [a]) [aV] x).1).1 = o then 1 else 0) *
        capv (appendEquiv dim Z [a] (appendEquiv dim (Z ++ [a]) [aV] x).1).2 (appendEquiv dim (Z ++ [a]) [aV] x).2)
    (hval : ∀ o v, ∑ x, capv x v * Expr.value dim mat D ((appendEquiv dim Z [a]).symm (o, x)) () =
      ∑ y, Expr.value dim mat K o y * Expr.value dim mat cp y v)
    (ρ : H) (t : Fin d) (i : Λ) (o : WordIdx dim Z) (q : Λ) (v : WordIdx dim [aV]) :
    ∑ x, capv x v * liftU A dim σ P mat Pi readers Θ code hr ρ D [0] [t] (i, (appendEquiv dim Z [a]).symm (o, x)) (q, ()) =
      ∑ y, liftU A dim σ P mat Pi readers Θ code hr ρ K [0] [t] (i, o) (q, y) * Expr.value dim mat cp y v := by
  -- the unmarked bend
  have hvE : Expr.value dim mat (Expr.comp (Expr.tensor D (Expr.id [aV])) capS) =
      Expr.value dim mat (Expr.comp cp K) := by
    ext o' v'
    simp only [Expr.value, Matrix.mul_apply]
    rw [← hval o' v']
    simp (config := {maxSteps := 2000000}) only [sum_app2 (Z ++ [a]) [aV], sum_app2 Z [a],
      Equiv.apply_symm_apply, hcapv, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rfl
  have hconj : ∀ (l : H) (t' : Λ) (o' : WordIdx dim Z) (b : Λ) (v' : WordIdx dim [aV]),
      ∑ x, capv x v' * liftU A dim σ P mat Pi readers Θ code hr l D [] [] (t', (appendEquiv dim Z [a]).symm (o', x)) (b, ()) =
        ∑ y, liftU A dim σ P mat Pi readers Θ code hr l K [] [] (t', o') (b, y) * Expr.value dim mat cp y v' := by
    intro l t' o' b v'
    rw [← liftU_capped_nil complete readers_complete aV a hσv D capS hcap capv hcapv,
      ← liftU_cpK_nil complete readers_complete K cp hcp]
    have e : liftU A dim σ P mat Pi readers Θ code hr l (Expr.comp (Expr.tensor D (Expr.id [aV])) capS) [] [] =
        liftU A dim σ P mat Pi readers Θ code hr l (Expr.comp cp K) [] [] := by
      rw [liftU_nil complete readers_complete, liftU_nil complete readers_complete, hvE]
      rfl
    rw [e]
  by_cases ht : t ∈ Set.range code
  · obtain ⟨g, rfl⟩ := ht
    rw [hD.2 ρ g]
    simp only [hK.2 ρ g]
    have htw : nodeTwist σ [] (Z ++ [a]) ρ = nodeTwist σ [a] Z ρ := by
      simp [nodeTwist, leftLift, wordPerm_append, hσa]
    rw [htw]
    exact bend_resolve A (Pi (nodeTwist σ [a] Z ρ) g) _ _ (fun o' x => (appendEquiv dim Z [a]).symm (o', x)) ()
      capv (Expr.value dim mat cp) (fun t' o' b v' => hconj ρ t' o' b v') i o q v
  · simp [hD.1 ρ t ht, hK.1 ρ t ht]

end Bend

section Rail

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}

/-- **The decoder with its reads bent at the unit**: a map `DT : [] → Z A` read at the unit as the reads `RZ` on `Z`
after the decoder `D` (`eDT`), beside the identity of `Aᵛ`, closed by the cap of `A Aᵛ`, read at the unit, is the
readout `K : A → Z` with the same reads after the identification `cp`, when the decoder and the readout are related
by the bend (`hbend`). -/
theorem liftU_decoder_bend_gen (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (aV a : Fin n) (hσv : σ aV = 1) (hσa : σ a = 1) {Z : List (Fin n)}
    (D : Expr S [] (Z ++ [a])) (K : Expr S [a] Z) (RZ : Expr S Z Z) {pR : List ℕ} (bR : ∀ p ∈ pR, p < Expr.arity RZ)
    (DT : Expr S [] (Z ++ [a])) {pDT : List ℕ} (bDT : ∀ p ∈ pDT, p < Expr.arity DT)
    (capS : Expr S ((Z ++ [a]) ++ [aV]) Z) (hcap : PlainAt dim σ P mat capS) (cp : Expr S [aV] [a])
    (hcp : PlainAt dim σ P mat cp) (capv : WordIdx dim [a] → WordIdx dim [aV] → 𝕜)
    (hcapv : ∀ o x, Expr.value dim mat capS o x =
      (if (appendEquiv dim Z [a] (appendEquiv dim (Z ++ [a]) [aV] x).1).1 = o then 1 else 0) *
        capv (appendEquiv dim Z [a] (appendEquiv dim (Z ++ [a]) [aV] x).1).2 (appendEquiv dim (Z ++ [a]) [aV] x).2)
    (hbend : ∀ (ρ : H) (t : Fin d) (i : Λ) (o : WordIdx dim Z) (q : Λ) (v : WordIdx dim [aV]),
      ∑ x, capv x v * liftU A dim σ P mat Pi readers Θ code hr ρ D [0] [t] (i, (appendEquiv dim Z [a]).symm (o, x)) (q, ()) =
        ∑ y, liftU A dim σ P mat Pi readers Θ code hr ρ K [0] [t] (i, o) (q, y) * Expr.value dim mat cp y v)
    (t : Fin d) (yR : List (Fin d)) (lR : yR.length = pR.length) (lDT : (t :: yR).length = pDT.length)
    (eDT : ∀ l, liftU A dim σ P mat Pi readers Θ code hr l DT pDT (t :: yR) =
      liftU A dim σ P mat Pi readers Θ code hr l (Expr.tensor RZ (Expr.id [a])) (compM pR [] RZ) yR *
        liftU A dim σ P mat Pi readers Θ code hr l D [0] [t])
    (ρ : H) :
    liftU A dim σ P mat Pi readers Θ code hr ρ (Expr.comp (Expr.tensor DT (Expr.id [aV])) capS)
        (compM (compM pDT [] DT) [] (Expr.tensor DT (Expr.id [aV]))) (t :: yR) =
      liftU A dim σ P mat Pi readers Θ code hr ρ (Expr.comp cp (Expr.comp K RZ)) (compM [] (compM [0] pR K) cp)
        (t :: yR) := by
  have hl1 : ∀ l, leftLift σ [a] l = l := fun l => by simp [leftLift, hσa]
  have hl2 : ∀ l, leftLift σ [aV] l = l := fun l => by simp [leftLift, hσv]
  have bK : ∀ p ∈ ([0] : List ℕ), p < Expr.arity K := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact arity_pos_gen K
  have bX : ∀ p ∈ compM pDT [] DT, p < Expr.arity (Expr.tensor DT (Expr.id (S := S) [aV])) := by
    intro p hp
    simp only [compM, List.map_nil, List.append_nil, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have := bDT q hq
    simp only [Expr.arity]
    omega
  ext ⟨i, o⟩ ⟨q, v⟩
  simp only [liftU]
  rw [compM, atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ _ capS _ bX]
  conv_rhs => rw [compM]
  rw [atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ cp (Expr.comp K RZ) (pf := [])
    (pg := compM [0] pR K) _ (by simp)]
  have hd : (t :: yR).drop (compM pDT [] DT).length = [] := List.drop_eq_nil_of_le (by simp [lDT])
  have ht : (t :: yR).take (compM pDT [] DT).length = t :: yR := List.take_of_length_le (by simp [lDT])
  rw [hd, ht]
  simp only [List.length_nil, List.take_zero, List.drop_zero]
  have ecap := liftU_of_plain (A := A) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr) complete readers_complete ρ hcap
  have ecp := liftU_of_plain (A := A) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr) complete readers_complete ρ hcp
  simp only [liftU] at ecap ecp
  rw [ecap, ecp]
  have eKR : atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ (Expr.comp K RZ) (compM [0] pR K) (t :: yR)) =
      atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ RZ pR yR) *
        atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ K [0] [t]) :=
    atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ K RZ (pg := pR) (t :: yR) bK
  have eX : ∀ p q, atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ (Expr.tensor DT (Expr.id [aV]))
      (compM pDT [] DT) (t :: yR)) p q = _ :=
    fun p q => liftU_tensor_id_right (A := A) (σ := σ) (P := P) (mat := mat) (Pi := Pi) (Θ := Θ) (code := code)
      (hr := hr) complete readers_complete ρ DT [aV] (t :: yR) bDT lDT p q
  have eT : ∀ l p q, atUnit A (liftSum A dim σ P mat Pi readers Θ code hr l (Expr.tensor RZ (Expr.id [a]))
      (compM pR [] RZ) yR) p q = _ :=
    fun l p q => liftU_tensor_id_right (A := A) (σ := σ) (P := P) (mat := mat) (Pi := Pi) (Θ := Θ) (code := code)
      (hr := hr) complete readers_complete l RZ [a] yR bR lR p q
  have eDT' : ∀ l, atUnit A (liftSum A dim σ P mat Pi readers Θ code hr l DT pDT (t :: yR)) =
      atUnit A (liftSum A dim σ P mat Pi readers Θ code hr l (Expr.tensor RZ (Expr.id [a])) (compM pR [] RZ) yR) *
        atUnit A (liftSum A dim σ P mat Pi readers Θ code hr l D [0] [t]) := eDT
  rw [eKR, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [eX, eDT', Matrix.mul_apply, Fintype.sum_prod_type, eT, hl1, hl2, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, hcapv]
  simp (config := {maxSteps := 2000000}) only [sum_app2 (Z ++ [a]) [aV], sum_app2 Z [a], Equiv.apply_symm_apply]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, ite_and]
  have hv : appendEquiv dim [] [aV] v = ((), v) := rfl
  rw [hv]
  rw [show (∑ x, ∑ x_1, (∑ x_2, ∑ y,
      atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ RZ pR yR) (i, o) (x_2, y) *
        atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ K [0] [t]) (x_2, y) (q, x, x_1)) *
      Expr.value dim mat cp (x, x_1) v) =
      ∑ yy : WordIdx dim [a], (∑ x_2, ∑ y,
      atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ RZ pR yR) (i, o) (x_2, y) *
        atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ K [0] [t]) (x_2, y) (q, yy)) *
      Expr.value dim mat cp yy v by rw [Fintype.sum_prod_type]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  have e := hbend ρ t x₁ x₂ q v
  simp only [liftU] at e
  calc _ = atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ RZ pR yR) (i, o) (x₁, x₂) *
        ∑ x, capv x v * atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ D [0] [t])
          (x₁, (appendEquiv dim Z [a]).symm (x₂, x)) (q, ()) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [e, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The decoder leaf at the value `RZv` of the rail of `Z`**, for a decoder with its reads given as one map `DT`
read at the unit as the reads after the decoder: the enlarged leaf has the half of the readout with the same reads
read through the identification, inside the rail of the value `RZv`. -/
theorem halfU_leaf_rail_gen (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (aV a : Fin n) (hσv : σ aV = 1) (hσa : σ a = 1) {Z : List (Fin n)}
    (D : Expr S [] (Z ++ [a])) (K : Expr S [a] Z) (RZ : Expr S Z Z) {pR : List ℕ} (bR : ∀ p ∈ pR, p < Expr.arity RZ)
    (DT : Expr S [] (Z ++ [a])) {pDT : List ℕ} (bDT : ∀ p ∈ pDT, p < Expr.arity DT)
    (capS : Expr S ((Z ++ [a]) ++ [aV]) Z) (hcap : PlainAt dim σ P mat capS) (cp : Expr S [aV] [a])
    (hcp : PlainAt dim σ P mat cp) (capv : WordIdx dim [a] → WordIdx dim [aV] → 𝕜)
    (hcapv : ∀ o x, Expr.value dim mat capS o x =
      (if (appendEquiv dim Z [a] (appendEquiv dim (Z ++ [a]) [aV] x).1).1 = o then 1 else 0) *
        capv (appendEquiv dim Z [a] (appendEquiv dim (Z ++ [a]) [aV] x).1).2 (appendEquiv dim (Z ++ [a]) [aV] x).2)
    (hbend : ∀ (ρ : H) (t : Fin d) (i : Λ) (o : WordIdx dim Z) (q : Λ) (v : WordIdx dim [aV]),
      ∑ x, capv x v * liftU A dim σ P mat Pi readers Θ code hr ρ D [0] [t] (i, (appendEquiv dim Z [a]).symm (o, x)) (q, ()) =
        ∑ y, liftU A dim σ P mat Pi readers Θ code hr ρ K [0] [t] (i, o) (q, y) * Expr.value dim mat cp y v)
    (dl : Expr S ([aV] ++ (Z ++ [a])) Z) (hdl : PlainAt dim σ P mat dl)
    (RZv : WordIdx dim Z → WordIdx dim ([aV] ++ (Z ++ [a])) → 𝕜) (hRZ : ∀ o x, Expr.value dim mat dl o x = RZv o x)
    (t : Fin d) (yR : List (Fin d)) (lR : yR.length = pR.length) (lDT : (t :: yR).length = pDT.length)
    (eDT : ∀ l, liftU A dim σ P mat Pi readers Θ code hr l DT pDT (t :: yR) =
      liftU A dim σ P mat Pi readers Θ code hr l (Expr.tensor RZ (Expr.id [a])) (compM pR [] RZ) yR *
        liftU A dim σ P mat Pi readers Θ code hr l D [0] [t])
    (ρ : H) :
    halfU A dim σ P mat Pi readers Θ code hr ρ
        (Expr.comp (Expr.tensor (Expr.id [aV])
          (Expr.tensor (Expr.comp (Expr.tensor DT (Expr.id [aV])) capS) (Expr.id [a]))) dl)
        (compM (whiskerMarks (compM (compM pDT [] DT) [] (Expr.tensor DT (Expr.id [aV]))) [aV]
          (Expr.comp (Expr.tensor DT (Expr.id [aV])) capS)) []
          (Expr.tensor (Expr.id [aV]) (Expr.tensor (Expr.comp (Expr.tensor DT (Expr.id [aV])) capS) (Expr.id [a]))))
        (t :: yR) =
      railHalf σ P aV a RZv (Expr.value dim mat cp) ρ
        (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ [a] ρ) (Expr.comp K RZ) (compM [0] pR K) (t :: yR)) := by
  have hG : ∀ l, halfU A dim σ P mat Pi readers Θ code hr l (Expr.comp (Expr.tensor DT (Expr.id [aV])) capS)
      (compM (compM pDT [] DT) [] (Expr.tensor DT (Expr.id [aV]))) (t :: yR) =
      halfU A dim σ P mat Pi readers Θ code hr l (Expr.comp K RZ) (compM [0] pR K) (t :: yR) *
        (Expr.value dim mat cp ⊗ₖ (1 : Matrix Λ Λ 𝕜)) := by
    intro l
    have e := liftU_decoder_bend_gen complete readers_complete aV a hσv hσa D K RZ bR DT bDT capS hcap cp hcp capv
      hcapv hbend t yR lR lDT eDT l
    rw [← halfU_comp_nil_left complete readers_complete l cp]
    simp only [halfU]
    rw [e]
    rfl
  have bG : ∀ p ∈ compM (compM pDT [] DT) [] (Expr.tensor DT (Expr.id (S := S) [aV])),
      p < Expr.arity (Expr.comp (Expr.tensor DT (Expr.id (S := S) [aV])) capS) := by
    intro p hp
    simp only [compM, List.map_nil, List.append_nil, List.mem_map] at hp
    obtain ⟨p₁, ⟨p₂, hp₂, rfl⟩, rfl⟩ := hp
    have := bDT p₂ hp₂
    simp only [Expr.arity]
    omega
  have lG : (t :: yR).length = (compM (compM pDT [] DT) [] (Expr.tensor DT (Expr.id (S := S) [aV]))).length := by
    simp [lDT]
  have bW : ∀ p ∈ whiskerMarks (compM (compM pDT [] DT) [] (Expr.tensor DT (Expr.id (S := S) [aV]))) [aV]
      (Expr.comp (Expr.tensor DT (Expr.id (S := S) [aV])) capS),
      p < Expr.arity (Expr.tensor (Expr.id (S := S) [aV])
        (Expr.tensor (Expr.comp (Expr.tensor DT (Expr.id (S := S) [aV])) capS) (Expr.id [a]))) := by
    intro p hp
    simp only [whiskerMarks, List.map_nil, List.nil_append, List.append_nil, List.mem_map] at hp
    obtain ⟨p', ⟨q, hq, rfl⟩, rfl⟩ := hp
    have := bG q hq
    simp only [Expr.arity] at this ⊢
    omega
  have lW : (t :: yR).length = (whiskerMarks (compM (compM pDT [] DT) [] (Expr.tensor DT (Expr.id (S := S) [aV])))
      [aV] (Expr.comp (Expr.tensor DT (Expr.id (S := S) [aV])) capS)).length := by
    rw [lG]; simp [whiskerMarks]
  have hl1 : ∀ l, leftLift σ [a] l = l := fun l => by simp [leftLift, hσa]
  have hl2 : ∀ l, leftLift σ [aV] l = l := fun l => by simp [leftLift, hσv]
  ext ⟨i, o⟩ ⟨z, j⟩
  rw [compM, halfU_comp_plain_right complete readers_complete ρ _ hdl _ bW lW]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [whiskerMarks]
  simp only [halfU_whisker complete readers_complete _ [aV] [a] (Expr.comp (Expr.tensor DT (Expr.id [aV])) capS)
    (t :: yR) bG lG, hG, mul_kron_one_apply_sum, railHalf, Matrix.of_apply, hRZ, hl1, hl2, leftLift_append]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

end Rail

end SymPlGH.Paper.Section14Record
