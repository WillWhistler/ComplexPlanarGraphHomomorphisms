module

public import SymPlGH.Paper.RealHadamard.CofacialPinsSolutions
public import SymPlGH.Paper.Example.TwinSum

/-!
# Elimination with cofacial pins: the evaluation formula

Let `H` be the twist of order sixteen,
`H((i,x),(j,y)) = (-1)^(i·y + x·j + Q(x)Q(y))` with `i, x, j, y ∈ 𝔽₂²` and
`Q(x) = x₁x₂` (Section 49), and `M(H)` its twinned double. Prescribe
the colours of the vertices of a set `P` (the pins). The pinned partition
function splits as follows (Section 49):

* the shores: a weight is nonzero only on a proper shore assignment agreeing
  with the pins, and since `H` is symmetric every such assignment contributes the
  same sum;
* the twin bits: each free vertex gives `2` at even degree and `0` otherwise, each
  pin its prescribed sign;
* the free `i, j`: each gives `4` times the neighbour equation for the labels
  `ℓ` (the `x` bits on the left, the `y` bits on the right);
* what remains is the sum of `(-1)` to the phase over the affine solution space.

When the pins lie on one face the phase has degree at most two there, and the sum
is computed by pair completion from the polar table on a basis of the direction
space.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example
open SymPlGH.Complexity.Structured

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- The phase of the twist: `(i,x), (j,y) ↦ i·y + x·j + Q(x)Q(y)`. -/
def twistExponent (a b : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) : ZMod 2 :=
  dot a.1 b.2 + dot a.2 b.1 + quadQ a.2 * quadQ b.2

/-- The partition function with prescribed colours `κ` on the pins `P`: the sum
over colourings agreeing with `κ` on `P` of the product of the matrix entries
over the edge occurrences. -/
def pinnedPartitionFunction {C R : Type} [Fintype C] [DecidableEq C] [CommRing R]
    (G : MultiGraph V E) (M : Matrix C C R) (P : Finset V) (κ : V → C) : R :=
  ∑ σ : V → C, if ∀ v ∈ P, σ v = κ v then ∏ e, M (σ (G.src e)) (σ (G.dst e)) else 0

/-- The number of proper shore assignments that agree with the shores of the
pins. -/
def shoreCount (G : MultiGraph V E) (P : Finset V) (shore : V → Bool) : ℕ :=
  (Finset.univ.filter fun side : V → Bool => G.ProperSide side ∧ ∀ v ∈ P, side v = shore v).card

/-- The factor of the twin bits: `2` for each free vertex if all free degrees are
even, else `0`, times the prescribed signs `(-1)^(u_p deg p)` of the pins. -/
def twinFactor (G : MultiGraph V E) (P : Finset V) (twin : V → Bool) : ℤ :=
  (if ∀ v ∉ P, Even (degree G v) then 2 ^ Pᶜ.card else 0) *
    ∏ v ∈ P, (-1) ^ ((twin v).toNat * degree G v)

/-- The sum of `(-1)` to the phase over the solution space. -/
def solutionSum (G : MultiGraph V E) (P : Finset V) (κx κk : V → ZMod 2 × ZMod 2) : ℤ :=
  ∑ ℓ : V → ZMod 2 × ZMod 2, if (∀ v ∈ P, ℓ v = κx v) ∧ ∀ v ∉ P, neighbourSum G ℓ v = 0 then
    bitSign ℤ (pinPhase G P κk ℓ) else 0

section Sums

theorem prod_ite_mem_compl {R : Type} [CommMonoid R] (P : Finset V) (a b : V → R) :
    ∏ v, (if v ∈ P then a v else b v) = (∏ v ∈ P, a v) * ∏ v ∈ Pᶜ, b v := by
  rw [← Finset.prod_mul_prod_compl P]
  congr 1
  · exact Finset.prod_congr rfl fun v hv => ite_eq_left hv
  · exact Finset.prod_congr rfl fun v hv => ite_eq_right (Finset.mem_compl.mp hv)

/-- A sum over pinned assignments of a product over vertices factorises. -/
theorem sum_pinned_prod {X R : Type} [Fintype X] [DecidableEq X] [CommRing R] (P : Finset V)
    (κ : V → X) (g : V → X → R) :
    ∑ f : V → X, (if ∀ v ∈ P, f v = κ v then ∏ v, g v (f v) else 0) =
      (∏ v ∈ P, g v (κ v)) * ∏ v ∈ Pᶜ, ∑ x, g v x := by
  have h1 : ∀ f : V → X, (if ∀ v ∈ P, f v = κ v then ∏ v, g v (f v) else 0) =
      ∏ v, (if v ∈ P then (if f v = κ v then g v (f v) else 0) else g v (f v)) := by
    intro f
    by_cases hf : ∀ v ∈ P, f v = κ v
    · rw [ite_eq_left hf]
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases hv : v ∈ P
      · rw [ite_eq_left hv, ite_eq_left (hf v hv)]
      · rw [ite_eq_right hv]
    · rw [ite_eq_right hf]
      push Not at hf
      obtain ⟨v, hv, hne⟩ := hf
      exact (Finset.prod_eq_zero (Finset.mem_univ v)
          (by rw [ite_eq_left hv, ite_eq_right hne])).symm
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun v x => if v ∈ P then (if x = κ v then g v x else 0) else g v x)]
  rw [← prod_ite_mem_compl]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hv : v ∈ P
  · simp only [hv, ite_true]
    rw [Finset.sum_ite_eq']
    simp
  · simp only [hv, ite_false]

theorem prod_bitSign {ι K : Type} [CommRing K] (s : Finset ι) (f : ι → ZMod 2) :
    ∏ i ∈ s, bitSign K (f i) = bitSign K (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitSign_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, bitSign_add]

theorem cast_bitSign {K : Type} [CommRing K] (z : ZMod 2) :
    ((bitSign ℤ z : ℤ) : K) = bitSign K z := by
  unfold bitSign
  split_ifs <;> simp

theorem sum_bitSign_dot : ∀ N : ZMod 2 × ZMod 2,
    ∑ x : ZMod 2 × ZMod 2, bitSign ℤ (dot x N) = if N = 0 then 4 else 0 := by
  rintro ⟨a, b⟩
  simp only [Fintype.sum_prod_type, sum_zmod_two, dot]
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [bitSign_zero, bitSign_one, zmod_two_one_add_one]

theorem twistPhase_comm (a b : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) :
    twistExponent a b = twistExponent b a := by
  unfold twistExponent dot
  ring

/-- The pairing of the `i, j` with the neighbour sums, as a sum over edges. -/
theorem sum_dot_neighbourSum (G : MultiGraph V E) (k ℓ : V → ZMod 2 × ZMod 2) :
    ∑ v, dot (k v) (neighbourSum G ℓ v) =
      ∑ e, (dot (k (G.src e)) (ℓ (G.dst e)) + dot (k (G.dst e)) (ℓ (G.src e))) := by
  have h1 := sum_mul_scalarNeighbourSum G (fun v => (k v).1) (fun v => (ℓ v).1)
  have h2 := sum_mul_scalarNeighbourSum G (fun v => (k v).2) (fun v => (ℓ v).2)
  have hfst : ∀ v, (neighbourSum G ℓ v).1 = scalarNeighbourSum G (fun w => (ℓ w).1) v := fun v =>
    map_neighbourSum G ℓ (AddMonoidHom.fst _ _) v
  have hsnd : ∀ v, (neighbourSum G ℓ v).2 = scalarNeighbourSum G (fun w => (ℓ w).2) v := fun v =>
    map_neighbourSum G ℓ (AddMonoidHom.snd _ _) v
  unfold dot
  simp only [Finset.sum_add_distrib, hfst, hsnd, h1, h2]
  abel

theorem sum_twistPhase (G : MultiGraph V E) (k ℓ : V → ZMod 2 × ZMod 2) :
    ∑ e, twistExponent (k (G.src e), ℓ (G.src e)) (k (G.dst e), ℓ (G.dst e)) =
      ∑ v, dot (k v) (neighbourSum G ℓ v) + quarticPhase G ℓ := by
  rw [sum_dot_neighbourSum, quarticPhase, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold twistExponent dot
  ring

end Sums

variable {H : Matrix (Fin 16) (Fin 16) ℤ} {dec : Fin 16 ≃ (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)}

/-- The prescribed `i` (or `j`) bits of the pins. -/
def pinIndexBits (dec : Fin 16 ≃ (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) (κ : V → Colour 16) :
    V → ZMod 2 × ZMod 2 :=
  fun v => (dec (κ v).2.1).1

/-- The prescribed `x` (or `y`) bits of the pins: the prescribed labels. -/
def pinLabelBits (dec : Fin 16 ≃ (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) (κ : V → Colour 16) :
    V → ZMod 2 × ZMod 2 :=
  fun v => (dec (κ v).2.1).2

theorem twinFactor_eq (G : MultiGraph V E) (P : Finset V) (twin : V → Bool) :
    ∑ u : V → Bool, (if ∀ v ∈ P, u v = twin v then
      ∏ e, (-1 : ℤ) ^ ((u (G.src e)).toNat + (u (G.dst e)).toNat) else 0) =
      twinFactor G P twin := by
  have h1 : ∀ u : V → Bool, ∏ e, (-1 : ℤ) ^ ((u (G.src e)).toNat + (u (G.dst e)).toNat) =
      ∏ v, ((-1 : ℤ) ^ (u v).toNat) ^ degree G v := by
    intro u
    simp only [pow_add, Finset.prod_mul_distrib]
    rw [prod_comp_endpoint G.src (fun v => (-1 : ℤ) ^ (u v).toNat),
      prod_comp_endpoint G.dst (fun v => (-1 : ℤ) ^ (u v).toNat), ← Finset.prod_mul_distrib]
    simp only [degree, pow_add]
  simp_rw [h1]
  rw [sum_pinned_prod P twin (fun v x => ((-1 : ℤ) ^ x.toNat) ^ degree G v)]
  have h2 : ∀ v, ∑ x : Bool, ((-1 : ℤ) ^ x.toNat) ^ degree G v =
      if Even (degree G v) then 2 else 0 := by
    intro v
    simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, pow_one, pow_zero, one_pow]
    split_ifs with h
    · rw [h.neg_one_pow]; norm_num
    · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; norm_num
  simp_rw [h2]
  rw [Finset.prod_ite_zero, mul_comm]
  unfold twinFactor
  congr 1
  · simp only [Finset.mem_compl, Finset.prod_const]
  · exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul]

/-- The sum over the indices `(i, x)` of the twist with pinned indices. -/
theorem indexSum_eq (hH : ∀ a b, H a b = bitSign ℤ (twistExponent (dec a) (dec b)))
    (G : MultiGraph V E) (P : Finset V) (κ : V → Colour 16) :
    ∑ a : V → Fin 16, (if ∀ v ∈ P, a v = (κ v).2.1 then ∏ e, H (a (G.src e)) (a (G.dst e))
      else 0) =
      4 ^ Pᶜ.card * solutionSum G P (pinLabelBits dec κ) (pinIndexBits dec κ) := by
  let eqv : (V → Fin 16) ≃ (V → ZMod 2 × ZMod 2) × (V → ZMod 2 × ZMod 2) :=
    (Equiv.arrowCongr (Equiv.refl V) dec).trans
      (Equiv.arrowProdEquivProdArrow V (fun _ => ZMod 2 × ZMod 2) (fun _ => ZMod 2 × ZMod 2))
  rw [Fintype.sum_equiv eqv _
    (fun t => if (∀ v ∈ P, t.1 v = pinIndexBits dec κ v) ∧ (∀ v ∈ P, t.2 v = pinLabelBits dec κ v)
      then bitSign ℤ (∑ e, twistExponent (t.1 (G.src e), t.2 (G.src e))
          (t.1 (G.dst e), t.2 (G.dst e)))
      else 0) ?_]
  swap
  · intro a
    have hc : (∀ v ∈ P, a v = (κ v).2.1) ↔ (∀ v ∈ P, (eqv a).1 v = pinIndexBits dec κ v) ∧
        (∀ v ∈ P, (eqv a).2 v = pinLabelBits dec κ v) := by
      simp only [eqv, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm,
        Equiv.coe_refl, Function.comp_apply, id, Equiv.arrowProdEquivProdArrow_apply,
        pinIndexBits, pinLabelBits]
      constructor
      · intro h
        exact ⟨fun v hv => by rw [h v hv], fun v hv => by rw [h v hv]⟩
      · intro h v hv
        exact dec.injective (Prod.ext (h.1 v hv) (h.2 v hv))
    rw [if_congr hc rfl rfl]
    congr 1
    rw [← prod_bitSign]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [hH]
    rfl
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  unfold solutionSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hk : ∀ k : V → ZMod 2 × ZMod 2,
      (if (∀ v ∈ P, k v = pinIndexBits dec κ v) ∧ (∀ v ∈ P, ℓ v = pinLabelBits dec κ v) then
        bitSign ℤ (∑ e, twistExponent (k (G.src e), ℓ (G.src e)) (k (G.dst e), ℓ (G.dst e)))
        else 0) =
      if ∀ v ∈ P, ℓ v = pinLabelBits dec κ v then bitSign ℤ (quarticPhase G ℓ) *
        (if ∀ v ∈ P, k v = pinIndexBits dec κ v then
          ∏ v, bitSign ℤ (dot (k v) (neighbourSum G ℓ v)) else 0) else 0 := by
    intro k
    rw [sum_twistPhase, bitSign_add, ← prod_bitSign]
    by_cases h1 : ∀ v ∈ P, ℓ v = pinLabelBits dec κ v
    · by_cases h2 : ∀ v ∈ P, k v = pinIndexBits dec κ v
      · rw [ite_eq_left ⟨h2, h1⟩, ite_eq_left h1, ite_eq_left h2, mul_comm]
      · rw [ite_eq_right (fun h => h2 h.1), ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right (fun h => h1 h.2), ite_eq_right h1]
  simp_rw [hk]
  by_cases h1 : ∀ v ∈ P, ℓ v = pinLabelBits dec κ v
  · simp only [ite_eq_left h1]
    rw [← Finset.mul_sum, sum_pinned_prod P (pinIndexBits dec κ)
      (fun v x => bitSign ℤ (dot x (neighbourSum G ℓ v)))]
    simp_rw [sum_bitSign_dot]
    rw [Finset.prod_ite_zero, prod_bitSign]
    by_cases h2 : ∀ v ∉ P, neighbourSum G ℓ v = 0
    · rw [ite_eq_left (fun v hv => h2 v (Finset.mem_compl.mp hv)), ite_eq_left ⟨h1, h2⟩,
        Finset.prod_const, pinPhase, bitSign_add]
      simp only [pinLinear, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      ring
    · rw [ite_eq_right (fun h => h2 fun v hv => h v (Finset.mem_compl.mpr hv)),
        ite_eq_right (fun h => h2 h.2)]
      ring
  · simp only [ite_eq_right h1, Finset.sum_const_zero]
    rw [ite_eq_right (fun h => h1 h.1), mul_zero]

theorem twist_symm (hH : ∀ a b, H a b = bitSign ℤ (twistExponent (dec a) (dec b))) (a b : Fin 16) :
    H a b = H b a := by
  rw [hH, hH, twistPhase_comm]

/-- **The pinned partition function of the twist.** It is the number of shore
choices agreeing with the pins, times the twin factor, times `4` per free vertex,
times the sum of `(-1)` to the phase over the solution space. -/
theorem pinnedPartitionFunction_eq_solutionSum
    (hH : ∀ a b, H a b = bitSign ℤ (twistExponent (dec a) (dec b))) (G : MultiGraph V E)
    (P : Finset V) (κ : V → Colour 16) :
    pinnedPartitionFunction G (twinnedDouble H) P κ =
      shoreCount G P (fun v => (κ v).1) * twinFactor G P (fun v => (κ v).2.2) *
        (4 ^ Pᶜ.card * solutionSum G P (pinLabelBits dec κ) (pinIndexBits dec κ)) := by
  unfold pinnedPartitionFunction
  rw [Fintype.sum_equiv (colourSplit V 16)
    (fun σ => if ∀ v ∈ P, σ v = κ v then ∏ e, twinnedDouble H (σ (G.src e)) (σ (G.dst e)) else 0)
    (fun t => if ∀ v ∈ P, (t.1 v, t.2.1 v, t.2.2 v) = κ v then
      ∏ e, twinnedDouble H (t.1 (G.src e), t.2.1 (G.src e), t.2.2 (G.src e))
        (t.1 (G.dst e), t.2.1 (G.dst e), t.2.2 (G.dst e)) else 0) (fun σ => rfl)]
  simp only [Fintype.sum_prod_type]
  have hside : ∀ side : V → Bool, (∑ a : V → Fin 16, ∑ u : V → Bool,
      if ∀ v ∈ P, (side v, a v, u v) = κ v then
        ∏ e, twinnedDouble H (side (G.src e), a (G.src e), u (G.src e))
          (side (G.dst e), a (G.dst e), u (G.dst e)) else 0) =
      (if G.ProperSide side ∧ ∀ v ∈ P, side v = (κ v).1 then 1 else 0) *
        (twinFactor G P (fun v => (κ v).2.2) *
          (4 ^ Pᶜ.card * solutionSum G P (pinLabelBits dec κ) (pinIndexBits dec κ))) := by
    intro side
    by_cases hag : ∀ v ∈ P, side v = (κ v).1
    · by_cases hp : G.ProperSide side
      · rw [ite_eq_left ⟨hp, hag⟩, one_mul, ← twinFactor_eq, ← indexSum_eq hH, Finset.sum_mul_sum,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
        have hc : (∀ v ∈ P, (side v, a v, u v) = κ v) ↔
            (∀ v ∈ P, u v = (κ v).2.2) ∧ ∀ v ∈ P, a v = (κ v).2.1 := by
          constructor
          · intro h
            exact ⟨fun v hv => by rw [← h v hv], fun v hv => by rw [← h v hv]⟩
          · intro h v hv
            rw [hag v hv, h.1 v hv, h.2 v hv]
        have hprod : ∏ e, twinnedDouble H (side (G.src e), a (G.src e), u (G.src e))
            (side (G.dst e), a (G.dst e), u (G.dst e)) =
            (∏ e, (-1 : ℤ) ^ ((u (G.src e)).toNat + (u (G.dst e)).toNat)) *
              ∏ e, H (a (G.src e)) (a (G.dst e)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun e _ => ?_
          simp only [twinnedDouble, ite_eq_right (hp e)]
          congr 1
          split_ifs
          · rfl
          · exact twist_symm hH _ _
        rw [if_congr hc rfl rfl, hprod]
        by_cases h1 : ∀ v ∈ P, u v = (κ v).2.2
        · by_cases h2 : ∀ v ∈ P, a v = (κ v).2.1
          · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2]
          · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2, mul_zero]
        · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, zero_mul]
      · rw [ite_eq_right (fun h => hp h.1), zero_mul]
        simp only [MultiGraph.ProperSide, not_forall, not_not] at hp
        obtain ⟨e, he⟩ := hp
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun u _ => ?_
        split_ifs
        · exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [twinnedDouble, he])
        · rfl
    · rw [ite_eq_right (fun h => hag h.2), zero_mul]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun u _ => ?_
      rw [ite_eq_right]
      intro h
      exact hag fun v hv => by rw [← h v hv]
  rw [Finset.sum_congr rfl fun side _ => hside side, ← Finset.sum_mul, Finset.sum_boole]
  unfold shoreCount
  ring

open Classical in
/-- The sum over the solution space as a sum over the direction space. -/
theorem solutionSum_eq_sum_direction {G : MultiGraph V E} {P : Finset V}
    {κx : V → ZMod 2 × ZMod 2} (κk : V → ZMod 2 × ZMod 2) {s₀ : V → ZMod 2 × ZMod 2}
    (hs₀ : s₀ ∈ solutionSet G P κx) :
    solutionSum G P κx κk = ∑ d : directionSpace G P, bitSign ℤ (pinPhase G P κk (s₀ + d)) := by
  unfold solutionSum
  rw [Fintype.sum_equiv (Equiv.subRight s₀) _
    (fun d => if d ∈ directionSpace G P then bitSign ℤ (pinPhase G P κk (s₀ + d)) else 0)
    (fun ℓ => by
      have hiff : ((∀ v ∈ P, ℓ v = κx v) ∧ ∀ v ∉ P, neighbourSum G ℓ v = 0) ↔
          ℓ - s₀ ∈ directionSpace G P := mem_solutionSet_iff hs₀ ℓ
      simp only [Equiv.subRight_apply, add_sub_cancel]
      exact if_congr hiff rfl rfl)]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun d => by simp) _

/-- **Elimination with cofacial pins: the evaluation formula.** Let the pins `P`
of a plane multigraph lie on one face, and prescribe their colours `κ` for the
twinned double of the twist of order sixteen. If `s₀` is a labelling in the
solution space and `b` a basis of the direction space, then the pinned partition
function is the number of agreeing shore choices, times the twin factor, times
`4` per free vertex, times `(-1)^φ(s₀)` and the value of the pair-completion
elimination of the polar table of the phase `φ` and its unary phases on `b`.
Any ring with a square root `ι` of `-1` may receive the value. -/
theorem pinnedPartitionFunction_twist_cofacial
    (hH : ∀ a b, H a b = bitSign ℤ (twistExponent (dec a) (dec b))) {G : MultiGraph V E}
    {P : Finset V} (hplane : (apexGraph G P).IsPlane) (κ : V → Colour 16) {K : Type}
    [CommRing K] (ι : K) (hι : ι ^ 2 = -1) {s₀ : V → ZMod 2 × ZMod 2}
    (hs₀ : s₀ ∈ solutionSet G P (pinLabelBits dec κ)) {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2) (directionSpace G P)) :
    ((pinnedPartitionFunction G (twinnedDouble H) P κ : ℤ) : K) =
      shoreCount G P (fun v => (κ v).1) * twinFactor G P (fun v => (κ v).2.2) * 4 ^ Pᶜ.card *
        (bitSign K (pinPhase G P (pinIndexBits dec κ) s₀) *
          gaussianPairValue ι (booleanFullPhaseGaussianPair
            (booleanMatrixOfFn (polarMatrix (pinPhase G P (pinIndexBits dec κ)) s₀
                fun i => (b i : V → ZMod 2 × ZMod 2)),
              List.ofFn (phaseRow (pinPhase G P (pinIndexBits dec κ)) s₀
                fun i => (b i : V → ZMod 2 × ZMod 2))))) := by
  classical
  rw [pinnedPartitionFunction_eq_solutionSum hH G P κ]
  by_cases hc : shoreCount G P (fun v => (κ v).1) = 0
  · simp [hc]
  obtain ⟨side, hside⟩ := Finset.card_ne_zero.mp hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hside
  have hsum := solutionSum_eq_sum_direction (pinIndexBits dec κ) hs₀
  have hcast : ((solutionSum G P (pinLabelBits dec κ) (pinIndexBits dec κ) : ℤ) : K) =
      ∑ d : directionSpace G P, bitSign K (pinPhase G P (pinIndexBits dec κ) (s₀ + d)) := by
    rw [hsum]
    push_cast
    simp only [cast_bitSign]
  push_cast
  rw [hcast, sum_bitSign_eq_gaussianPair ι hι
    (thirdDifferences_pinPhase hplane hside.1 _ (pinIndexBits dec κ) hs₀) b]
  ring

/-- With an empty solution space the pinned partition function vanishes. -/
theorem pinnedPartitionFunction_twist_eq_zero
    (hH : ∀ a b, H a b = bitSign ℤ (twistExponent (dec a) (dec b))) (G : MultiGraph V E)
    (P : Finset V) (κ : V → Colour 16) (hempty : solutionSet G P (pinLabelBits dec κ) = ∅) :
    pinnedPartitionFunction G (twinnedDouble H) P κ = 0 := by
  rw [pinnedPartitionFunction_eq_solutionSum hH G P κ]
  have : solutionSum G P (pinLabelBits dec κ) (pinIndexBits dec κ) = 0 := by
    refine Finset.sum_eq_zero fun ℓ _ => ite_eq_right fun h => ?_
    have hmem : ℓ ∈ solutionSet G P (pinLabelBits dec κ) := h
    rw [hempty] at hmem
    exact hmem
  rw [this, mul_zero, mul_zero]

end SymPlGH.Paper.RealHadamard
