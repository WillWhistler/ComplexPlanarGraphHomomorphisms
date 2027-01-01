module

public import SymPlGH.FiniteType.Fans
public import SymPlGH.FiniteType.OrdinaryConnect

/-!
# The encoding of an ordinary sheet by degree-one words

Lemma 7.6 and Section 6 (at distinct
marked vertices the physical tensor is the class tensor pulled back to
the physical colours, multiplied by `∏_v ξ_{x_v}^{deg v}`).

At each of the `m` marks of an ordinary boundary value, of degree `k`,
choose `1 ≤ r ≤ h` with `r ≡ k mod h` and attach a fan of `r` paths
(one edge at the new mark, `h-1` at the old one); close the old marks.
The new marks all have degree one. Reading the result on words that are
constant on each fan and dividing by a fixed nonzero constant gives the
old value back: each path identifies classes with phase `ξ_y ξ̄_x`, and
the physical value changes inside a class by `ξ^k`, `k ≡ r`. The linear
left inverse depends only on the choice of the `r`, so at most `h^m`
maps occur, on words of length at most `h m`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Assembly
open scoped BigOperators Classical

/-- Total length of the fans. -/
def tot : (a : ℕ) → (Fin a → ℕ) → ℕ
  | 0, _ => 0
  | a + 1, r => r 0 + tot a (fun i => r i.succ)

/-- The total of entries bounded by `h` is at most `h` times their number. -/
theorem tot_le (h : ℕ) : ∀ (a : ℕ) (r : Fin a → ℕ), (∀ i, r i ≤ h) → tot a r ≤ h * a
  | 0, _, _ => by simp [tot]
  | a + 1, r, hr => by
    have := tot_le h a (fun i => r i.succ) (fun i => hr _)
    have h0 := hr 0
    simp only [tot]
    rw [Nat.mul_succ]
    omega

/-- The word constant on each fan. -/
def diagFill {C : Type} : (a : ℕ) → (r : Fin a → ℕ) → (Fin a → C) → (Fin (tot a r) → C)
  | 0, _, _ => Fin.elim0
  | a + 1, r, u =>
    Fin.append (fun _ : Fin (r 0) => u 0) (diagFill a (fun i => r i.succ) (fun i => u i.succ))

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- For an `h`-th root of unity, powers depend only on the exponent modulo `h`. -/
theorem pow_eq_pow_of_mod {z : ℂ} {h r d : ℕ} (hz : z ^ h = 1) (hrd : r % h = d % h) :
    z ^ r = z ^ d := by
  rw [← Nat.div_add_mod r h, ← Nat.div_add_mod d h, pow_add, pow_add, pow_mul, pow_mul, hz,
    one_pow, one_pow, hrd]

/-- **One fan identifies a class** (Lemma 7.6: the map on this leg is
`e_x ↦ q^r e_x^{⊗ r}` by orthogonality), at a mark where the value
changes inside a class by the phase to a power `d ≡ r`. -/
theorem fan_class_sum (G : Fin q → ℂ) (u0 : Fin q) {r d : ℕ} (hr : 1 ≤ r)
    (hrd : r % L.period = d % L.period)
    (htw : ∀ X, L.rowClass X = L.rowClass u0 → G X * L.rowPhase u0 ^ d = G u0 * L.rowPhase X ^ d) :
    ∑ X, G X * (ι (pathT M L.period u0 X)) ^ r =
      (L.scale ^ L.period * (L.colSize * L.order : ℂ)) ^ r * L.rowSize * G u0 := by
  set κ : ℂ := L.scale ^ L.period * (L.colSize * L.order : ℂ)
  have hp := L.period_pos
  have term : ∀ X, G X * (ι (pathT M L.period u0 X)) ^ r =
      (if L.rowClass u0 = L.rowClass X then (1 : ℂ) else 0) * (κ ^ r * G u0) := by
    intro X
    unfold pathT
    rw [L.path_value]
    by_cases hX : L.rowClass u0 = L.rowClass X
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hX), mul_one, one_mul]
      have hb0 : L.rowPhase u0 ^ d ≠ 0 := pow_ne_zero _ (L.rowPhase_ne_zero u0)
      apply mul_right_cancel₀ hb0
      have e1 : L.rowPhase u0 ^ r = L.rowPhase u0 ^ d :=
        pow_eq_pow_of_mod (L.rowPhase_torsion' u0) hrd
      have e2 : L.rowPhase X ^ d * (L.rowPhase X ^ (L.period - 1)) ^ r = 1 := by
        rw [← pow_mul, ← pow_eq_pow_of_mod (L.rowPhase_torsion' X) hrd, ← pow_add]
        have : r + (L.period - 1) * r = L.period * r := by
          rw [Nat.sub_mul, one_mul]
          have : r ≤ L.period * r := Nat.le_mul_of_pos_left r hp
          omega
        rw [this, pow_mul, L.rowPhase_torsion', one_pow]
      have tw := htw X hX.symm
      calc G X * (κ * L.rowPhase u0 * L.rowPhase X ^ (L.period - 1)) ^ r * L.rowPhase u0 ^ d
          = κ ^ r * L.rowPhase u0 ^ r * (L.rowPhase X ^ (L.period - 1)) ^ r *
              (G X * L.rowPhase u0 ^ d) := by ring
        _ = κ ^ r * L.rowPhase u0 ^ r * G u0 *
              (L.rowPhase X ^ d * (L.rowPhase X ^ (L.period - 1)) ^ r) := by rw [tw]; ring
        _ = κ ^ r * G u0 * L.rowPhase u0 ^ d := by rw [e2, e1]; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hX), mul_zero, zero_pow (by omega), mul_zero,
        zero_mul]
  simp only [term]
  rw [ordinary_class_sum L u0 (fun _ => κ ^ r * G u0) (fun _ _ => rfl)]
  ring

/-- Twin covariance at the first mark from the mark degree. -/
theorem first_twin {a b : ℕ} {d : Fin (a + 1 + b) → ℕ} {g : (Fin (a + 1 + b) → Fin q) → K}
    (hg : g ∈ degTensors M (a + 1 + b) d) (u : Fin a → Fin q) (v : Fin b → Fin q) (X u0 : Fin q)
    (hX : L.rowClass X = L.rowClass u0) :
    ι (g (Fin.append (Fin.cons X u) v)) * L.rowPhase u0 ^ d 0 =
      ι (g (Fin.append (Fin.cons u0 u) v)) * L.rowPhase X ^ d 0 := by
  obtain ⟨V, E, _, _, G, -, hdeg, rfl⟩ := hg
  have hcl : ∀ i, L.rowClass (Fin.append (Fin.cons X u) v i) =
      L.rowClass (Fin.append (Fin.cons u0 u) v i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa using hX
      · simp
    · simp
  have tw := ordinary_twin ι L G _ _ hcl
  simp only [hdeg] at tw
  have split : ∀ x : Fin q, (∏ i, L.rowPhase (Fin.append (Fin.cons x u) v i) ^ d i) =
      L.rowPhase x ^ d 0 * ((∏ i : Fin a, L.rowPhase (u i) ^ d (Fin.castAdd b i.succ)) *
        ∏ j : Fin b, L.rowPhase (v j) ^ d (Fin.natAdd (a + 1) j)) := by
    intro x
    rw [Fin.prod_univ_add, Fin.prod_univ_succ]
    simp only [Fin.append_left, Fin.append_right, Fin.cons_zero, Fin.cons_succ]
    rw [mul_assoc]
    rfl
  rw [split, split] at tw
  have hne : ((∏ i : Fin a, L.rowPhase (u i) ^ d (Fin.castAdd b i.succ)) *
      ∏ j : Fin b, L.rowPhase (v j) ^ d (Fin.natAdd (a + 1) j)) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (L.rowPhase_ne_zero _))
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (L.rowPhase_ne_zero _))
  have : (ι (boundaryGraphValue G (fun _ => M) (fun _ => 1) (Fin.append (Fin.cons X u) v)) *
      L.rowPhase u0 ^ d 0) * ((∏ i : Fin a, L.rowPhase (u i) ^ d (Fin.castAdd b i.succ)) *
        ∏ j : Fin b, L.rowPhase (v j) ^ d (Fin.natAdd (a + 1) j)) =
      (ι (boundaryGraphValue G (fun _ => M) (fun _ => 1) (Fin.append (Fin.cons u0 u) v)) *
      L.rowPhase X ^ d 0) * ((∏ i : Fin a, L.rowPhase (u i) ^ d (Fin.castAdd b i.succ)) *
        ∏ j : Fin b, L.rowPhase (v j) ^ d (Fin.natAdd (a + 1) j)) := by
    linear_combination tw
  exact mul_right_cancel₀ hne this

section Words

variable {C : Type}

/-- Prepending `X` to a concatenation, read through the length cast, is the concatenation of `X`
    prepended to the first word with the second. -/
theorem cons_append_cast {a b : ℕ} (X : C) (u : Fin a → C) (v : Fin b → C) :
    Fin.cons X (Fin.append u v) ∘ Fin.cast (by omega : a + 1 + b = a + b + 1) =
      Fin.append (Fin.cons X u) v := by
  funext j
  simp only [Function.comp_apply, append_apply_val, cons_apply_val, Fin.val_cast]
  by_cases h0 : (j : ℕ) = 0
  · have : (j : ℕ) < a + 1 := by omega
    simp [h0]
  · by_cases h1 : (j : ℕ) < a + 1
    · have h2 : (j : ℕ) - 1 < a := by omega
      simp only [h0, h1, h2, dite_true, dite_false]
    · have h2 : ¬ ((j : ℕ) - 1 < a) := by omega
      simp only [h0, h1, h2, dite_false]
      congr 1
      ext
      simp only
      omega

/-- The first `a + b` entries of `u`, `v` and `A` appended are `u` appended with `v`. -/
theorem front_append {a b c N : ℕ} (hN : N = a + (b + c)) (u : Fin a → C) (v : Fin b → C)
    (A : Fin c → C) :
    (fun i : Fin (a + b) => (Fin.append u (Fin.append v A) ∘ Fin.cast hN) ⟨i, by omega⟩) =
      Fin.append u v := by
  funext i
  simp only [Function.comp_apply, append_apply_val, Fin.val_cast]
  have hi := i.isLt
  by_cases h1 : (i : ℕ) < a
  · simp only [h1, dite_true]
  · have h2 : (i : ℕ) - a < b := by omega
    simp only [h1, h2, dite_false, dite_true]

/-- The last entries of the appended word are `x`. -/
theorem back_append {a b c N : ℕ} (hN : N = a + (b + c)) (u : Fin a → C) (v : Fin b → C)
    (x : C) (l : ℕ) (hl : a + b + l < N) :
    (Fin.append u (Fin.append v (fun _ : Fin c => x)) ∘ Fin.cast hN) ⟨a + b + l, hl⟩ = x := by
  simp only [Function.comp_apply, append_apply_val, Fin.val_cast]
  have h1 : ¬ (a + b + l < a) := by omega
  have h2 : ¬ (a + b + l - a < b) := by omega
  simp only [h1, h2, dite_false]

end Words

/-- **The encoding recursion**: fans at the first `a` marks, the last `b`
marks being already new. -/
theorem encode_aux : ∀ (a b : ℕ) (r : Fin a → ℕ) (dOld : Fin a → ℕ), (∀ i, 1 ≤ r i) →
    (∀ i, r i % L.period = dOld i % L.period) →
    ∀ g ∈ degTensors M (a + b) (Fin.append dOld (fun _ : Fin b => 1)),
    ∃ s ∈ degTensors M (b + tot a r) (fun _ => 1), ∀ (u : Fin a → Fin q) (v : Fin b → Fin q),
      ι (s (Fin.append v (diagFill a r u))) =
        (∏ i, ((L.scale ^ L.period * (L.colSize * L.order : ℂ)) ^ r i * L.rowSize)) *
          ι (g (Fin.append u v))
  | 0, b, r, dOld, _, _, g, hg => by
    have hs := degTensors_cast hg (by omega : 0 + b = b + 0)
    refine ⟨_, degTensors_congr hs ?_ rfl, fun u v => ?_⟩
    · funext i
      simp only [Function.comp_apply, append_apply_val, Fin.val_cast]
      simp
    · simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Function.comp_apply]
      congr 2
      funext i
      have : (i : ℕ) < b + 0 := by have := i.isLt; omega
      show Fin.append v (diagFill 0 r u) (Fin.cast _ i) = Fin.append u v i
      rw [append_apply_val, append_apply_val]
      simp only [Nat.not_lt_zero, dite_false, Nat.sub_zero]
      split_ifs with hh
      · rfl
      · exfalso; apply hh; show (i : ℕ) < b; omega
  | a + 1, b, r, dOld, hr, hres, g, hg => by
    obtain ⟨r0, hr0⟩ : ∃ r0, r 0 = r0 + 1 := ⟨r 0 - 1, by have := hr 0; omega⟩
    have h1 := degTensors_cast hg (by omega : a + 1 + b = a + b + 1)
    have h2 := degTensors_fan L.period h1 r0
    have h3 := degTensors_cast h2 (by omega : a + b + r0 + 1 = a + (b + r 0))
    have h3' := degTensors_congr h3 (d' := Fin.append (fun i => dOld i.succ) (fun _ : Fin (b + r 0) => 1)) ?deg rfl
    case deg =>
      funext j
      simp only [Function.comp_apply, append_apply_val, Fin.val_cast]
      have hj := j.isLt
      by_cases hab : (j : ℕ) < a + b
      · simp only [hab, dite_true]
        by_cases ha : (j : ℕ) < a
        · have : (j : ℕ) + 1 < a + 1 := by omega
          simp only [ha, this, dite_true]
          rfl
        · have : ¬ ((j : ℕ) + 1 < a + 1) := by omega
          simp only [ha, this, dite_false]
      · have ha : ¬ (j : ℕ) < a := by omega
        simp only [hab, ha, dite_false]
    obtain ⟨s', hs', hval⟩ := encode_aux a (b + r 0) (fun i => r i.succ) (fun i => dOld i.succ)
      (fun i => hr _) (fun i => hres _) _ h3'
    have e4 : b + r 0 + tot a (fun i => r i.succ) = b + tot (a + 1) r := by
      simp only [tot]; omega
    have hs := degTensors_cast hs' e4
    refine ⟨_, degTensors_congr hs rfl rfl, fun u v => ?_⟩
    show ι (s' (Fin.append v (diagFill (a + 1) r u) ∘ Fin.cast e4)) = _
    have e5 : Fin.append v (diagFill (a + 1) r u) ∘ Fin.cast e4 =
        Fin.append (Fin.append v (fun _ : Fin (r 0) => u 0))
          (diagFill a (fun i => r i.succ) (fun i => u i.succ)) := by
      rw [Fin.append_assoc]
      rfl
    rw [e5, hval (fun i => u i.succ) (Fin.append v (fun _ : Fin (r 0) => u 0))]
    set κ : ℂ := L.scale ^ L.period * (L.colSize * L.order : ℂ)
    have hsum : ι (∑ X, g ((Fin.cons X fun i : Fin (a + b) =>
          (Fin.append (fun i => u i.succ) (Fin.append v (fun _ : Fin (r 0) => u 0)) ∘
            Fin.cast (by omega : a + b + r0 + 1 = a + (b + r 0))) ⟨i, by omega⟩) ∘
              Fin.cast (by omega : a + 1 + b = a + b + 1)) *
          ∏ l : Fin (r0 + 1), pathT M L.period
            ((Fin.append (fun i => u i.succ) (Fin.append v (fun _ : Fin (r 0) => u 0)) ∘
              Fin.cast (by omega : a + b + r0 + 1 = a + (b + r 0))) ⟨a + b + l, by omega⟩) X) =
        ∑ X, ι (g (Fin.append (Fin.cons X (fun i => u i.succ)) v)) *
          (ι (pathT M L.period (u 0) X)) ^ r 0 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [front_append, cons_append_cast, map_mul, map_prod]
      congr 1
      rw [Finset.prod_congr rfl (fun (l : Fin (r0 + 1)) _ => by
        rw [back_append (by omega) (fun i => u i.succ) v (u 0) l (by omega)])]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hr0]
    rw [hsum]
    have htw : ∀ X, L.rowClass X = L.rowClass (u 0) →
        ι (g (Fin.append (Fin.cons X (fun i => u i.succ)) v)) * L.rowPhase (u 0) ^ dOld 0 =
          ι (g (Fin.append (Fin.cons (u 0) (fun i => u i.succ)) v)) * L.rowPhase X ^ dOld 0 := by
      intro X hX
      have := first_twin L hg (fun i => u i.succ) v X (u 0) hX
      have e : Fin.append dOld (fun _ : Fin b => 1) (0 : Fin (a + 1 + b)) = dOld 0 := by
        rw [append_apply_val]; simp
      rw [e] at this
      exact this
    rw [fan_class_sum L _ (u 0) (hr 0) (hres 0) htw, Fin.prod_univ_succ]
    have : Fin.cons (u 0) (fun i => u i.succ) = u := Fin.cons_self_tail u
    rw [this]
    ring

/-- The constant read back on constant fans, in the base field. -/
def fanConst {m : ℕ} (r : Fin m → ℕ) : K :=
  ∏ j, ((if hq : 0 < q then M ⟨0, hq⟩ ⟨0, hq⟩ ^ L.period * (L.colSize * L.order : K) else 1) ^ r j *
    (L.rowSize : K))

/-- The left inverse attached to a choice of fan lengths. -/
def fanInverse {m : ℕ} (r : Fin m → ℕ) : ((Fin (tot m r) → Fin q) → K) →ₗ[K] ((Fin m → Fin q) → K) where
  toFun s x := (fanConst L r)⁻¹ * s (diagFill m r x)
  map_add' s t := by funext x; simp [mul_add]
  map_smul' c s := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- For `0 < h`, `((d + h - 1) % h + 1) % h = d % h`. -/
theorem fan_residue {h d : ℕ} (hh : 0 < h) : ((d + h - 1) % h + 1) % h = d % h := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have : d + h - 1 + 1 = d + h := by omega
  rw [this, Nat.add_mod_right]

/-- **`OrdinaryEncoding` for every ordinary sheet** (Lemma 7.6, encoding
paragraph): at most `h^m` linear maps, on degree-one words of length at
most `h m`. -/
theorem ordinaryEncoding_of_lift : OrdinaryEncoding M L.period := by
  intro m
  have hp := L.period_pos
  let rr : Fin (L.period ^ m) → Fin m → ℕ := fun i j => (finFunctionFinEquiv.symm i j : ℕ) + 1
  refine ⟨L.period ^ m, fun i => tot m (rr i), fun i => fanInverse L (rr i), le_rfl,
    fun i => tot_le L.period m (rr i) (fun j => (finFunctionFinEquiv.symm i j).isLt), ?_⟩
  intro f hf
  obtain ⟨d, hd⟩ := degTensors_of_mem hf
  let ρ : Fin m → Fin L.period := fun j => ⟨(d j + L.period - 1) % L.period, Nat.mod_lt _ hp⟩
  refine ⟨finFunctionFinEquiv ρ, ?_⟩
  have hrr : rr (finFunctionFinEquiv ρ) = fun j => (d j + L.period - 1) % L.period + 1 := by
    funext j
    simp only [rr, Equiv.symm_apply_apply, ρ]
  have hg : f ∈ degTensors M (m + 0) (Fin.append d (fun _ : Fin 0 => 1)) := by
    refine degTensors_congr hd ?_ rfl
    funext j
    rw [append_apply_val]
    simp
  obtain ⟨s0, hs0, hval⟩ := encode_aux L m 0 (rr (finFunctionFinEquiv ρ)) d
    (fun j => by rw [hrr]; exact Nat.le_add_left 1 _) (fun j => by rw [hrr]; exact fan_residue hp) f hg
  have hs := degTensors_cast hs0 (Nat.zero_add _)
  refine ⟨_, degTensors_degreeOne (degTensors_congr hs rfl rfl), ?_⟩
  funext x
  change f x = (fanConst L (rr (finFunctionFinEquiv ρ)))⁻¹ *
    s0 (diagFill m (rr (finFunctionFinEquiv ρ)) x ∘ Fin.cast (Nat.zero_add _))
  have hv := hval x Fin.elim0
  rw [Fin.elim0_append] at hv
  have hx : Fin.append x (Fin.elim0 : Fin 0 → Fin q) = x := by
    funext j; rw [append_apply_val]; simp
  rw [hx] at hv
  -- the constant
  have hc : ι (fanConst L (rr (finFunctionFinEquiv ρ))) =
      ∏ j, ((L.scale ^ L.period * (L.colSize * L.order : ℂ)) ^ rr (finFunctionFinEquiv ρ) j *
        L.rowSize) := by
    by_cases hm : m = 0
    · subst hm; simp [fanConst]
    · have hq : 0 < q := by
        have := (x ⟨0, by omega⟩).isLt
        omega
      simp only [fanConst, dite_eq_left hq, map_prod, map_mul, map_pow, map_natCast]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [L.entry_pow_period]
  have hc0 : fanConst L (rr (finFunctionFinEquiv ρ)) ≠ 0 := by
    intro h0
    have := congrArg ι h0
    rw [hc, map_zero] at this
    refine (Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (pow_ne_zero _ ?_) ?_) this
    · refine mul_ne_zero (pow_ne_zero _ L.scale_ne_zero) (mul_ne_zero ?_ ?_)
      · exact_mod_cast L.colSize_pos.ne'
      · exact_mod_cast L.order_pos.ne'
    · exact_mod_cast L.rowSize_pos.ne'
  rw [← hc, ← map_mul] at hv
  rw [ι.injective hv, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]

end SymPlGH.FiniteType
