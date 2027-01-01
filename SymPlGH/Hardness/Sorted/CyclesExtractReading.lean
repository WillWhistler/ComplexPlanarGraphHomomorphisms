module

public import SymPlGH.Hardness.Sorted.CyclesExtractNet
public import SymPlGH.Hardness.Sorted.CyclesExtractValue
public import SymPlGH.Hardness.Sorted.CyclesDuality

/-!
# Colourings constant around the variables

A colouring of the edges of a complete incidence code that is invariant
under the variable rotation `nL` is the colouring induced by a colour per
variable row (`uniform_iff_exists`). Summing a function of the induced
colouring over all colours of the variable rows counts each such
colouring once per colouring of the isolated rows (`sum_varColour`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.IsingProbes
open scoped BigOperators Classical

variable (Ω : RawCode) (hleft : ∀ edge : Fin Ω.edgeCount, (sidePorts Ω.left).count edge = 1)

/-- The left rotation keeps the variable of an edge. -/
theorem varOf_nL (e : Fin Ω.edgeCount) : varOf Ω hleft (nL Ω hleft e) = varOf Ω hleft e := by
  obtain ⟨p, rfl⟩ := (sidePortEquiv Ω.left hleft).surjective e
  change varOf Ω hleft (nL Ω hleft (edgeAt Ω.left p)) = varOf Ω hleft (edgeAt Ω.left p)
  rw [nL_edgeAt, varOf_edgeAt, varOf_edgeAt]
  rfl

/-- Iterating the port rotation of a row from its first port reaches port `i`. -/
theorem rotateRowPorts_pow {n : ℕ} (rows : List (Row n)) (v : Fin rows.length) :
    ∀ (i : ℕ) (hi : i < (rows.get v).ports.length),
      (rotateRowPorts rows ^ i) ⟨v, ⟨0, by omega⟩⟩ = ⟨v, ⟨i, hi⟩⟩
  | 0, _ => rfl
  | i + 1, hi => by
    rw [pow_succ', Equiv.Perm.mul_apply, rotateRowPorts_pow rows v i (by omega)]
    change (⟨v, finRotate _ ⟨i, _⟩⟩ : RowPort rows) = _
    congr 1
    ext
    rw [finRotate_val, Nat.mod_eq_of_lt hi]

/-- Iterating the left rotation from the first port of a variable reaches port `i`. -/
theorem nL_pow_edgeAt (v : Fin Ω.left.length) (i : ℕ) (hi : i < (Ω.left.get v).ports.length) :
    (nL Ω hleft ^ i) (edgeAt Ω.left ⟨v, ⟨0, by omega⟩⟩) = edgeAt Ω.left ⟨v, ⟨i, hi⟩⟩ := by
  have key : ∀ (k : ℕ) (p : RowPort Ω.left),
      (nL Ω hleft ^ k) (edgeAt Ω.left p) = edgeAt Ω.left ((rotateRowPorts Ω.left ^ k) p) := by
    intro k
    induction k with
    | zero => intro p; rfl
    | succ k ih =>
      intro p
      rw [pow_succ', Equiv.Perm.mul_apply, ih, nL_edgeAt, pow_succ', Equiv.Perm.mul_apply]
  rw [key, rotateRowPorts_pow]

/-- **Invariant colourings are induced by the variable rows.** -/
theorem uniform_iff_exists {α : Type} [Inhabited α] (ys : Fin Ω.edgeCount → α) :
    (∀ e, ys (nL Ω hleft e) = ys e) ↔ ∃ σ : Fin Ω.left.length → α, ys = σ ∘ varOf Ω hleft := by
  constructor
  · intro h
    have hpow : ∀ (k : ℕ) e, ys ((nL Ω hleft ^ k) e) = ys e := by
      intro k
      induction k with
      | zero => intro e; rfl
      | succ k ih => intro e; rw [pow_succ', Equiv.Perm.mul_apply, h, ih]
    refine ⟨fun v => if hv : 0 < (Ω.left.get v).ports.length then
      ys (edgeAt Ω.left ⟨v, ⟨0, hv⟩⟩) else default, ?_⟩
    · funext e
      obtain ⟨⟨v, ⟨i, hi⟩⟩, rfl⟩ := (sidePortEquiv Ω.left hleft).surjective e
      change ys (edgeAt Ω.left ⟨v, ⟨i, hi⟩⟩) = _
      simp only [Function.comp_apply]
      rw [show (sidePortEquiv Ω.left hleft) ⟨v, ⟨i, hi⟩⟩ = edgeAt Ω.left ⟨v, ⟨i, hi⟩⟩ from rfl,
        varOf_edgeAt]
      simp only [show 0 < (Ω.left.get v).ports.length by omega, ↓reduceDIte]
      rw [← nL_pow_edgeAt Ω hleft v i hi, hpow]
  · rintro ⟨σ, rfl⟩ e
    simp [varOf_nL]

/-- Every nonempty variable row is the variable of some edge. -/
theorem varOf_surjective_nonempty (v : Fin Ω.left.length) (hv : 0 < (Ω.left.get v).ports.length) :
    ∃ e, varOf Ω hleft e = v :=
  ⟨edgeAt Ω.left ⟨v, ⟨0, hv⟩⟩, varOf_edgeAt Ω hleft _⟩

/-- The colourings of the rows inducing a given colouring. -/
theorem card_fiber {α : Type} [Fintype α] [DecidableEq α] (σ₀ : Fin Ω.left.length → α) :
    (Finset.univ.filter fun σ : Fin Ω.left.length → α =>
      σ ∘ varOf Ω hleft = σ₀ ∘ varOf Ω hleft).card =
      Fintype.card α ^ (Ω.left.filter fun r => r.ports.isEmpty).length := by
  have hset : (Finset.univ.filter fun σ : Fin Ω.left.length → α =>
      σ ∘ varOf Ω hleft = σ₀ ∘ varOf Ω hleft) =
      Finset.univ.filter fun σ => ∀ v, 0 < (Ω.left.get v).ports.length → σ v = σ₀ v := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h v hv
      obtain ⟨e, rfl⟩ := varOf_surjective_nonempty Ω hleft v hv
      exact congrFun h e
    · intro h
      funext e
      exact h _ (by
        obtain ⟨p, rfl⟩ := (sidePortEquiv Ω.left hleft).surjective e
        change 0 < (Ω.left.get (varOf Ω hleft (edgeAt Ω.left p))).ports.length
        rw [varOf_edgeAt]
        exact Nat.zero_lt_of_lt p.2.isLt)
  rw [hset]
  let heq : {σ : Fin Ω.left.length → α // ∀ v, 0 < (Ω.left.get v).ports.length → σ v = σ₀ v} ≃
      ({v : Fin Ω.left.length // ¬ 0 < (Ω.left.get v).ports.length} → α) :=
    { toFun := fun σ v => σ.1 v.1
      invFun := fun f => ⟨fun v => if hv : 0 < (Ω.left.get v).ports.length then σ₀ v else f ⟨v, hv⟩,
        fun v hv => by simp only [hv, ↓reduceDIte]⟩
      left_inv := fun σ => by
        apply Subtype.ext
        funext v
        by_cases hv : 0 < (Ω.left.get v).ports.length
        · simp only [hv, ↓reduceDIte, σ.2 v hv]
        · simp only [hv, ↓reduceDIte]
      right_inv := fun f => by
        funext v
        simp only [v.2, ↓reduceDIte] }
  rw [← Fintype.card_subtype, Fintype.card_congr heq, Fintype.card_fun]
  congr 1
  have h1 := card_active_row_indices Ω.left
  have h2 : Fintype.card {v : Fin Ω.left.length // ¬ 0 < (Ω.left.get v).ports.length} +
      Fintype.card {v : Fin Ω.left.length // 0 < (Ω.left.get v).ports.length} = Ω.left.length := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have := Fintype.card_subtype_le (fun v : Fin Ω.left.length => 0 < (Ω.left.get v).ports.length)
    simp only [Fintype.card_fin] at this
    omega
  have h3 : (Ω.left.filter fun r => r.ports.isEmpty).length +
      (Ω.left.filter fun r => !r.ports.isEmpty).length = Ω.left.length := by
    have := List.length_eq_length_filter_add (l := Ω.left) (fun r => r.ports.isEmpty)
    rw [this]
  omega

/-- **Sums over the colourings of the variable rows.** -/
theorem sum_varColour {α R : Type} [Fintype α] [DecidableEq α] [Inhabited α] [AddCommMonoid R]
    (G : (Fin Ω.edgeCount → α) → R) :
    ∑ σ : Fin Ω.left.length → α, G (σ ∘ varOf Ω hleft) =
      (Fintype.card α ^ (Ω.left.filter fun r => r.ports.isEmpty).length) •
        ∑ ys : Fin Ω.edgeCount → α, if ∀ e, ys (nL Ω hleft e) = ys e then G ys else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ => σ ∘ varOf Ω hleft)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.smul_sum]
  refine Finset.sum_congr rfl fun ys _ => ?_
  by_cases hU : ∀ e, ys (nL Ω hleft e) = ys e
  · rw [show (if ∀ e, ys (nL Ω hleft e) = ys e then G ys else 0) = G ys from by
      simp only [hU, implies_true, ↓reduceIte]]
    obtain ⟨σ₀, rfl⟩ := (uniform_iff_exists Ω hleft ys).mp hU
    have : ∀ σ ∈ Finset.univ.filter (fun σ : Fin Ω.left.length → α =>
        σ ∘ varOf Ω hleft = σ₀ ∘ varOf Ω hleft), G (σ ∘ varOf Ω hleft) = G (σ₀ ∘ varOf Ω hleft) := by
      intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_fiber]
  · rw [show (if ∀ e, ys (nL Ω hleft e) = ys e then G ys else 0) = 0 from by simp only [hU, ↓reduceIte], smul_zero]
    refine Finset.sum_eq_zero fun σ hσ => absurd ?_ hU
    exact (uniform_iff_exists Ω hleft ys).mpr ⟨σ, (Finset.mem_filter.mp hσ).2.symm⟩

/-! ### The value as a network value -/

/-- A product over a mapped list is the product over its indices. -/
theorem prod_map_rows {β R : Type} [CommMonoid R] (rows : List β) (f : β → R) :
    (rows.map f).prod = ∏ c : Fin rows.length, f (rows.get c) := by
  conv_lhs => rw [← List.ofFn_get rows]
  rw [List.map_ofFn, List.prod_ofFn]
  rfl


/-- The value of an extraction code summed over the colours of the
variable rows. -/
theorem holant_extraction_value_sigma {K : Type} [CommSemiring K] {d : ℕ} [NeZero d] (pal : Palette K d)
    (j eqL isoL seedL : ℕ) (conL : ℕ → ℕ) (S : Matrix (Fin d) (Fin d) K)
    (Tab : (r : Row Ω.edgeCount) → (Fin r.ports.length → Fin d) → K)
    (hid : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d) (a b),
      rowValue pal.right x (⟨0, [a, b]⟩ : Row (Ω.edgeCount * (2 * j + 4))) =
        if x a = x b then 1 else 0)
    (hring : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d) (a b c),
      rowValue pal.left x (⟨eqL, [a, b, c]⟩ : Row (Ω.edgeCount * (2 * j + 4))) =
        if x a = x b ∧ x b = x c then 1 else 0)
    (hseed : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d) (a b),
      rowValue pal.left x (⟨seedL, [a, b]⟩ : Row (Ω.edgeCount * (2 * j + 4))) = S (x a) (x b))
    (hiso : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d),
      rowValue pal.left x (⟨isoL, []⟩ : Row (Ω.edgeCount * (2 * j + 4))) = (d : K))
    (hcon : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d), ∀ r ∈ Ω.right,
      rowValue pal.left x (⟨conL r.label, r.ports.map fun e => flagEdge (.inr (e, some (qPos j)))⟩ :
        Row (Ω.edgeCount * (2 * j + 4))) =
        Tab r (fun p => x (flagEdge (.inr (r.ports.get p, some (qPos j)))))) :
    holant pal (extractionCode Ω hleft j eqL isoL seedL conL) =
      ∑ σ : Fin Ω.left.length → Fin d, ∑ τ : Fin Ω.edgeCount → Fin d,
        (∏ c : Fin Ω.right.length, Tab (Ω.right.get c) (fun p => τ ((Ω.right.get c).ports.get p))) *
          ∏ e, (S ^ j) (σ (varOf Ω hleft e)) (τ e) := by
  have : Inhabited (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  rw [holant_extractionCode Ω hleft j eqL isoL seedL conL pal S Tab hid hring hseed hiso hcon]
  have hsum := sum_varColour Ω hleft (R := K) (fun ys => ∑ τ : Fin Ω.edgeCount → Fin d,
    (∏ c : Fin Ω.right.length, Tab (Ω.right.get c) (fun p => τ ((Ω.right.get c).ports.get p))) *
      ∏ e, (S ^ j) (ys e) (τ e))
  simp only [Function.comp_apply] at hsum
  rw [hsum, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun ys _ => ?_
  split_ifs
  · refine Finset.sum_congr rfl fun τ _ => ?_
    rw [prod_map_rows]
  · rfl


variable (hright : ∀ edge : Fin Ω.edgeCount, (sidePorts Ω.right).count edge = 1)

/-- The universal finset does not depend on the choice of `Fintype` instance. -/
theorem Finset.univ_eq_univ' {α : Type} (i₁ i₂ : Fintype α) :
    @Finset.univ α i₁ = @Finset.univ α i₂ := by
  congr 1; exact Subsingleton.elim _ _

/-- A sum over colourings may be transported along an equivalence of colours. -/
theorem sum_cube_comp {X M D : Type} [Fintype X] [Fintype D]
    {C : Type} [Fintype C] [AddCommMonoid M] (cube : D ≃ C) (F : (X → C) → M) :
    ∑ σ : X → C, F σ = ∑ σ : X → D, F (cube ∘ σ) :=
  (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl X) cube) _ _ (fun _ => rfl)).symm

/-- **The value of an extraction code is a network value** of the
incidence network: constraints read the tensors `Qt`, every link the
binary `T` (between its constraint end and its variable). -/
theorem holant_extraction_origValue {K : Type} [CommSemiring K] {d e : ℕ} [NeZero d]
    (pal : Palette K d)
    (j eqL isoL seedL : ℕ) (conL : ℕ → ℕ) (cube : Fin d ≃ PlanarHom.Boolean.Cube e)
    (emb : K →+* ℂ) (S : Matrix (Fin d) (Fin d) K)
    (Tab : (r : Row Ω.edgeCount) → (Fin r.ports.length → Fin d) → K)
    (Qt : Fin Ω.right.length → Tensor e) (T : CubeMatrix e ℂ) (κ : ℂ)
    (hid : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d) (a b),
      rowValue pal.right x (⟨0, [a, b]⟩ : Row (Ω.edgeCount * (2 * j + 4))) =
        if x a = x b then 1 else 0)
    (hring : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d) (a b c),
      rowValue pal.left x (⟨eqL, [a, b, c]⟩ : Row (Ω.edgeCount * (2 * j + 4))) =
        if x a = x b ∧ x b = x c then 1 else 0)
    (hseed : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d) (a b),
      rowValue pal.left x (⟨seedL, [a, b]⟩ : Row (Ω.edgeCount * (2 * j + 4))) = S (x a) (x b))
    (hiso : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d),
      rowValue pal.left x (⟨isoL, []⟩ : Row (Ω.edgeCount * (2 * j + 4))) = (d : K))
    (hcon : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d), ∀ r ∈ Ω.right,
      rowValue pal.left x (⟨conL r.label, r.ports.map fun e => flagEdge (.inr (e, some (qPos j)))⟩ :
        Row (Ω.edgeCount * (2 * j + 4))) =
        Tab r (fun p => x (flagEdge (.inr (r.ports.get p, some (qPos j))))))
    (hTab : ∀ c (u : Fin (Ω.right.get c).ports.length → Fin d),
      emb (Tab (Ω.right.get c) u) = Qt c (List.ofFn fun p => cube (u p)))
    (hS : ∀ a b, emb ((S ^ j) a b) = κ * T (cube b) (cube a)) :
    emb (holant pal (extractionCode Ω hleft j eqL isoL seedL conL)) =
      κ ^ Ω.edgeCount * (incNet Ω hleft hright).origValue Qt (fun _ => T) := by
  rw [holant_extraction_value_sigma Ω hleft pal j eqL isoL seedL conL S Tab hid hring hseed hiso hcon]
  simp only [map_sum, map_mul, map_prod, hTab, hS]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Net.origValue, Finset.mul_sum]
  rw [sum_cube_comp cube]
  refine Finset.sum_congr (Finset.univ_eq_univ' _ _) fun σ _ => ?_
  rw [Finset.mul_sum, sum_cube_comp cube]
  refine Finset.sum_congr (Finset.univ_eq_univ' _ _) fun τ _ => ?_
  have hlink : ∀ b, (incNet Ω hleft hright).linkEnd (cube ∘ σ) (cube ∘ τ) b = cube (τ b) := by
    intro b
    simp [Net.linkEnd, incNet]
  simp only [hlink]
  have htgt : ∀ b, (incNet Ω hleft hright).tgt b = varOf Ω hleft b := fun b => rfl
  simp only [htgt]
  have hleg : ∀ c, (incNet Ω hleft hright).leg c = (Ω.right.get c).ports.get := fun c => rfl
  simp only [hleg]
  rw [← mul_assoc, mul_comm _ (κ ^ Ω.edgeCount), mul_assoc]
  congr 2

end SymPlGH.Hardness.Sorted.Cycles.Extract
