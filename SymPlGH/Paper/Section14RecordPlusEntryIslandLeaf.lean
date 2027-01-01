module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandStripStep

/-!
# The decoder leaf of the island comparison (Lemma 14.37, Section 14.10)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped BigOperators Kronecker

section Bend

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

theorem atUnit_resolve_leftExtend_apply {Y V : Type} [Fintype Y] [DecidableEq Y] (A : RegAlgebra Λ 𝕜)
    (R : Matrix (Λ × Λ) (Λ × Λ) 𝕜) (X : Matrix (Λ × V) (Λ × Y) 𝕜) (i : Λ) (o : V) (q : Λ) (y : Y) :
    atUnit A (Expr.resolve R (leftExtend A X)) (i, o) (q, y) =
      ∑ u, ∑ a, ∑ b, ∑ t, A.unit u * (A.mul i (a, t) * X (t, o) (b, y) * R (a, b) (u, q)) := by
  simp only [atUnit, Expr.resolve, leftExtend, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_mul, Finset.mul_sum]

theorem sum_rot5 {M α β γ δ ε : Type} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] (f : α → β → γ → δ → ε → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, f a b c d e := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]

/-- **A bend through the resolution**: the resolution acts on the two references only, so an identity between the
conjugates read on the letters (the last output letter of `Xd` closed by `capv`, the input letter of `Xk` read by
`cpv`) passes to the resolved readings at the unit. -/
theorem bend_resolve {Od Yd Ok Yk Vv Aa : Type} [Fintype Yd] [DecidableEq Yd] [Fintype Yk] [DecidableEq Yk]
    [Fintype Aa] (A : RegAlgebra Λ 𝕜) (R : Matrix (Λ × Λ) (Λ × Λ) 𝕜)
    (Xd : Matrix (Λ × Od) (Λ × Yd) 𝕜) (Xk : Matrix (Λ × Ok) (Λ × Yk) 𝕜) (ed : Ok → Aa → Od) (yd : Yd)
    (capv : Aa → Vv → 𝕜) (cpv : Yk → Vv → 𝕜)
    (hconj : ∀ t o b v, ∑ a, capv a v * Xd (t, ed o a) (b, yd) = ∑ y, Xk (t, o) (b, y) * cpv y v)
    (i : Λ) (o : Ok) (q : Λ) (v : Vv) :
    ∑ a, capv a v * atUnit A (Expr.resolve R (leftExtend A Xd)) (i, ed o a) (q, yd) =
      ∑ y, atUnit A (Expr.resolve R (leftExtend A Xk)) (i, o) (q, y) * cpv y v := by
  simp only [atUnit_resolve_leftExtend_apply, Finset.mul_sum, Finset.sum_mul]
  have h : ∀ u a' b t : Λ, ∑ a, capv a v * (A.unit u * (A.mul i (a', t) * Xd (t, ed o a) (b, yd) * R (a', b) (u, q))) =
      ∑ y, A.unit u * (A.mul i (a', t) * Xk (t, o) (b, y) * R (a', b) (u, q)) * cpv y v := by
    intro u a' b t
    have e := hconj t o b v
    calc _ = A.unit u * A.mul i (a', t) * R (a', b) (u, q) * ∑ a, capv a v * Xd (t, ed o a) (b, yd) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [e, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  conv_lhs => rw [sum_rot5]
  conv_rhs => rw [sum_rot5]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun t _ => h u a' b t

end Bend

section LeafUnit

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}

theorem arity_pos_gen : ∀ {u v : List (Fin n)} (e : Expr S u v), 0 < Expr.arity e
  | _, _, .coupon _ => by simp [Expr.arity]
  | _, _, .id _ => by simp [Expr.arity]
  | _, _, .read _ => by simp [Expr.arity]
  | _, _, .comp _ _ => by simp only [Expr.arity]; omega
  | _, _, .tensor _ _ => by simp only [Expr.arity]; omega

theorem sum_app2 {K : Type} [AddCommMonoid K] (u v : List (Fin n)) {dim : Fin n → ℕ}
    (f : WordIdx dim (u ++ v) → K) : ∑ m, f m = ∑ x, ∑ y, f ((appendEquiv dim u v).symm (x, y)) := by
  rw [← Equiv.sum_comp (appendEquiv dim u v).symm, Fintype.sum_prod_type]

/-- The marks of a composite or a tensor product from those of its arms. -/
def compM (pf pg : List ℕ) {u v : List (Fin n)} (f : Expr S u v) : List ℕ :=
  pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))

@[simp] theorem length_compM (pf pg : List ℕ) {u v : List (Fin n)} (f : Expr S u v) :
    (compM pf pg f).length = pf.length + pg.length := by simp [compM]

theorem compM_bound {u v : List (Fin n)} {f : Expr S u v} {pf pg : List ℕ} (k : ℕ)
    (hk : Expr.arity f + 1 ≤ k) (bf : ∀ p ∈ pf, p < Expr.arity f) (m : ℕ) (bg : ∀ p ∈ pg, p < m) :
    ∀ p ∈ compM pf pg f, p < k + m := by
  intro p hp
  simp only [compM, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · have := bf q hq; omega
  · have := bg q hq; omega

/-- **The decoder bent at the unit**: the decoder `D : [] → Z A` with its reads `RZ` on `Z`, beside the identity of
`Aᵛ`, closed by the cap of `A Aᵛ`, read at the unit, is the readout `K : A → Z` with the same reads after the
identification `cp`, when their codes, read at the unit, are related by the bend (`hbend`). -/
theorem liftU_decoder_bend (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (aV a : Fin n) (hσv : σ aV = 1) (hσa : σ a = 1) {Z : List (Fin n)}
    (D : Expr S [] (Z ++ [a])) (K : Expr S [a] Z) (RZ : Expr S Z Z) {pR : List ℕ} (bR : ∀ p ∈ pR, p < Expr.arity RZ)
    (capS : Expr S ((Z ++ [a]) ++ [aV]) Z) (hcap : PlainAt dim σ P mat capS) (cp : Expr S [aV] [a])
    (hcp : PlainAt dim σ P mat cp) (capv : WordIdx dim [a] → WordIdx dim [aV] → 𝕜)
    (hcapv : ∀ o x, Expr.value dim mat capS o x =
      (if (appendEquiv dim Z [a] (appendEquiv dim (Z ++ [a]) [aV] x).1).1 = o then 1 else 0) *
        capv (appendEquiv dim Z [a] (appendEquiv dim (Z ++ [a]) [aV] x).1).2 (appendEquiv dim (Z ++ [a]) [aV] x).2)
    (hbend : ∀ (ρ : H) (t : Fin d) (i : Λ) (o : WordIdx dim Z) (q : Λ) (v : WordIdx dim [aV]),
      ∑ x, capv x v * liftU A dim σ P mat Pi readers Θ code hr ρ D [0] [t] (i, (appendEquiv dim Z [a]).symm (o, x)) (q, ()) =
        ∑ y, liftU A dim σ P mat Pi readers Θ code hr ρ K [0] [t] (i, o) (q, y) * Expr.value dim mat cp y v)
    (t : Fin d) (yR : List (Fin d)) (lR : yR.length = pR.length) (ρ : H) :
    liftU A dim σ P mat Pi readers Θ code hr ρ
        (Expr.comp (Expr.tensor (Expr.comp D (Expr.tensor RZ (Expr.id [a]))) (Expr.id [aV])) capS)
        (compM (compM (compM [0] (compM pR [] RZ) D) [] (Expr.comp D (Expr.tensor RZ (Expr.id [a]))))
          [] (Expr.tensor (Expr.comp D (Expr.tensor RZ (Expr.id [a]))) (Expr.id [aV]))) (t :: yR) =
      liftU A dim σ P mat Pi readers Θ code hr ρ (Expr.comp cp (Expr.comp K RZ)) (compM [] (compM [0] pR K) cp)
        (t :: yR) := by
  have hl1 : ∀ l, leftLift σ [a] l = l := fun l => by simp [leftLift, hσa]
  have hl2 : ∀ l, leftLift σ [aV] l = l := fun l => by simp [leftLift, hσv]
  have bD : ∀ p ∈ ([0] : List ℕ), p < Expr.arity D := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact arity_pos_gen D
  have bK : ∀ p ∈ ([0] : List ℕ), p < Expr.arity K := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact arity_pos_gen K
  have bX : ∀ p ∈ compM (compM [0] (compM pR [] RZ) D) [] (Expr.comp D (Expr.tensor RZ (Expr.id (S := S) [a]))),
      p < Expr.arity (Expr.tensor (Expr.comp D (Expr.tensor RZ (Expr.id (S := S) [a]))) (Expr.id (S := S) [aV])) := by
    intro p hp
    have hD := arity_pos_gen D
    simp only [compM, List.map_cons, List.map_nil, List.append_nil, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    simp only [Expr.arity]
    rcases hp with ⟨p', rfl | ⟨q, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩
    · omega
    · have := bR r hr; omega
  have bKR : ∀ p ∈ compM [0] pR K, p < Expr.arity (Expr.comp K RZ) := by
    intro p hp
    have hK := arity_pos_gen K
    simp only [compM, List.map_cons, List.map_nil, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    simp only [Expr.arity]
    rcases hp with rfl | ⟨r, hr, rfl⟩
    · omega
    · have := bR r hr; omega
  ext ⟨i, o⟩ ⟨q, v⟩
  simp only [liftU]
  rw [compM, atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ _ capS _ bX]
  conv_rhs => rw [compM]
  rw [atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ cp (Expr.comp K RZ) (pf := [])
    (pg := compM [0] pR K) _ (by simp)]
  simp only [List.length_nil, List.take_zero, List.drop_zero, length_compM, List.length_cons, Nat.add_zero]
  rw [List.drop_eq_nil_of_le (show (t :: yR).length ≤ 0 + 1 + pR.length by simp [lR]),
    List.take_of_length_le (show (t :: yR).length ≤ 0 + 1 + pR.length by simp [lR])]
  have ecap := liftU_of_plain (A := A) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr) complete readers_complete ρ hcap
  have ecp := liftU_of_plain (A := A) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr) complete readers_complete ρ hcp
  simp only [liftU] at ecap ecp
  rw [ecap, ecp]
  have eKR : atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ (Expr.comp K RZ) (compM [0] pR K) (t :: yR)) =
      atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ RZ pR yR) *
        atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ K [0] [t]) :=
    atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ K RZ (pg := pR) (t :: yR) bK
  have eDT : ∀ l, atUnit A (liftSum A dim σ P mat Pi readers Θ code hr l (Expr.comp D (Expr.tensor RZ (Expr.id [a])))
      (compM [0] (compM pR [] RZ) D) (t :: yR)) =
      atUnit A (liftSum A dim σ P mat Pi readers Θ code hr l (Expr.tensor RZ (Expr.id [a])) (compM pR [] RZ) yR) *
        atUnit A (liftSum A dim σ P mat Pi readers Θ code hr l D [0] [t]) := fun l =>
    atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete l D
      (Expr.tensor RZ (Expr.id [a])) (pg := compM pR [] RZ) (t :: yR) bD
  have bDT : ∀ p ∈ compM [0] (compM pR [] RZ) D, p < Expr.arity (Expr.comp D (Expr.tensor RZ (Expr.id (S := S) [a]))) := by
    intro p hp
    have hD := arity_pos_gen D
    simp only [compM, List.map_cons, List.map_nil, List.append_nil, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    simp only [Expr.arity]
    rcases hp with rfl | ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    · omega
    · have := bR r hr; omega
  have eX : ∀ p q, atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ
      (Expr.tensor (Expr.comp D (Expr.tensor RZ (Expr.id [a]))) (Expr.id [aV]))
      (compM (compM [0] (compM pR [] RZ) D) [] (Expr.comp D (Expr.tensor RZ (Expr.id [a])))) (t :: yR)) p q = _ :=
    fun p q => liftU_tensor_id_right (A := A) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr) complete
      readers_complete ρ (Expr.comp D (Expr.tensor RZ (Expr.id [a]))) [aV] (t :: yR) bDT (by simp [lR]; omega) p q
  have eT : ∀ l p q, atUnit A (liftSum A dim σ P mat Pi readers Θ code hr l (Expr.tensor RZ (Expr.id [a]))
      (compM pR [] RZ) yR) p q = _ :=
    fun l p q => liftU_tensor_id_right (A := A) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr) complete
      readers_complete l RZ [a] yR bR lR p q
  rw [eKR, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [eX, eDT, Matrix.mul_apply, Fintype.sum_prod_type, eT, hl1, hl2, kroneckerMap_apply, Matrix.one_apply,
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

/-- The marks of the bent decoder with its reads. -/
def bentMarks {Z : List (Fin n)} (aV a : Fin n) (D : Expr S [] (Z ++ [a])) (RZ : Expr S Z Z) (pR : List ℕ) : List ℕ :=
  compM (compM (compM [0] (compM pR [] RZ) D) [] (Expr.comp D (Expr.tensor RZ (Expr.id [a]))))
    [] (Expr.tensor (Expr.comp D (Expr.tensor RZ (Expr.id [a]))) (Expr.id [aV]))

/-- The bent decoder with its reads. -/
abbrev bentDec {Z : List (Fin n)} (aV a : Fin n) (D : Expr S [] (Z ++ [a])) (RZ : Expr S Z Z)
    (capS : Expr S ((Z ++ [a]) ++ [aV]) Z) : Expr S ([] ++ [aV]) Z :=
  Expr.comp (Expr.tensor (Expr.comp D (Expr.tensor RZ (Expr.id [a]))) (Expr.id [aV])) capS

/-- **The decoder leaf of the island comparison** at the value `RZv` of the rail of `Z`: the enlarged leaf (the bent
decoder with its reads between the identities of the rails, then the plain leaf table of the value `RZv`) has the half
of the readout with the same reads read through the identification, inside the rail of the value `RZv`. -/
theorem halfU_leaf_rail (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (aV a : Fin n) (hσv : σ aV = 1) (hσa : σ a = 1) {Z : List (Fin n)}
    (D : Expr S [] (Z ++ [a])) (K : Expr S [a] Z) (RZ : Expr S Z Z) {pR : List ℕ} (bR : ∀ p ∈ pR, p < Expr.arity RZ)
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
    (t : Fin d) (yR : List (Fin d)) (lR : yR.length = pR.length) (ρ : H) :
    halfU A dim σ P mat Pi readers Θ code hr ρ
        (Expr.comp (Expr.tensor (Expr.id [aV]) (Expr.tensor (bentDec aV a D RZ capS) (Expr.id [a]))) dl)
        (compM (whiskerMarks (bentMarks aV a D RZ pR) [aV] (bentDec aV a D RZ capS)) []
          (Expr.tensor (Expr.id [aV]) (Expr.tensor (bentDec aV a D RZ capS) (Expr.id [a])))) (t :: yR) =
      railHalf σ P aV a RZv (Expr.value dim mat cp) ρ
        (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ [a] ρ) (Expr.comp K RZ) (compM [0] pR K) (t :: yR)) := by
  have hG : ∀ l, halfU A dim σ P mat Pi readers Θ code hr l (bentDec aV a D RZ capS) (bentMarks aV a D RZ pR) (t :: yR) =
      halfU A dim σ P mat Pi readers Θ code hr l (Expr.comp K RZ) (compM [0] pR K) (t :: yR) *
        (Expr.value dim mat cp ⊗ₖ (1 : Matrix Λ Λ 𝕜)) := by
    intro l
    have e := liftU_decoder_bend complete readers_complete aV a hσv hσa D K RZ bR capS hcap cp hcp capv hcapv hbend
      t yR lR l
    rw [← halfU_comp_nil_left complete readers_complete l cp]
    simp only [halfU]
    rw [bentMarks, e]
    rfl
  have bK : ∀ p ∈ ([0] : List ℕ), p < Expr.arity K := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact arity_pos_gen K
  have bG : ∀ p ∈ bentMarks aV a D RZ pR, p < Expr.arity (bentDec aV a D RZ capS) := by
    intro p hp
    have hD := arity_pos_gen D
    simp only [bentMarks, compM, List.map_cons, List.map_nil, List.append_nil, List.mem_append, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [bentDec, Expr.arity]
    rcases hp with ⟨p₁, ⟨p₂, rfl | ⟨q, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    · omega
    · have := bR r hr; omega
  have lG : (t :: yR).length = (bentMarks aV a D RZ pR).length := by
    simp only [bentMarks, length_compM, List.length_cons, List.length_nil, lR]; omega
  have bW : ∀ p ∈ whiskerMarks (bentMarks aV a D RZ pR) [aV] (bentDec aV a D RZ capS),
      p < Expr.arity (Expr.tensor (Expr.id (S := S) [aV]) (Expr.tensor (bentDec aV a D RZ capS) (Expr.id [a]))) := by
    intro p hp
    simp only [whiskerMarks, List.map_nil, List.nil_append, List.append_nil, List.mem_map] at hp
    obtain ⟨p', ⟨q, hq, rfl⟩, rfl⟩ := hp
    have := bG q hq
    simp only [bentDec, Expr.arity] at this ⊢
    omega
  have lW : (t :: yR).length = (whiskerMarks (bentMarks aV a D RZ pR) [aV] (bentDec aV a D RZ capS)).length := by
    rw [lG]; simp [whiskerMarks]
  have hl1 : ∀ l, leftLift σ [a] l = l := fun l => by simp [leftLift, hσa]
  have hl2 : ∀ l, leftLift σ [aV] l = l := fun l => by simp [leftLift, hσv]
  ext ⟨i, o⟩ ⟨z, j⟩
  rw [compM, halfU_comp_plain_right complete readers_complete ρ _ hdl _ bW lW]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [whiskerMarks]
  simp only [halfU_whisker complete readers_complete _ [aV] [a] (bentDec aV a D RZ capS) (t :: yR) bG lG, hG,
    mul_kron_one_apply_sum, railHalf, Matrix.of_apply, hRZ, hl1, hl2, leftLift_append]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

end LeafUnit

end SymPlGH.Paper.Section14Record
