module

public import SymPlGH.Even.Direct.IslandOpposite
public import SymPlGH.Even.Direct.HostPassage
public import SymPlGH.Even.Direct.AssignmentLaws

/-!
# The opposite strand moves past the own blocks of an island state

Theorem 14.1 (the source cube of a word), Lemma 14.22 (the island state is natural for the opposite
strand). By the source cube of `Y`,
`Σ_(f,c) σa(f, c; y, x) h_(z f) j_(w c) = Σ_(v,k) σb(z, w; v, k) j_(v y) h_(k x)` (`h` the passage of `A_L`, `j`
that of `A_R`), with the crossing coefficients unitary, a product of an opposite block and an own block is a
combination of the products in the other order. Applied to a state natural for the opposite strand, the
opposite block disappears (`oppositeSwap_false`, `oppositeSwap_true`):

* shore L: `j_(j i) h_(x z) ψ = Σ_(a,b) (Σ_w conj σb(a, w; j, x) σa(b, w; i, z)) h_(a b) ψ`;
* shore R: `h_(j i) j_(x z) ψ = Σ_(a,b) (Σ_x₀ conj σa(i, z; b, x₀) σb(j, x; a, x₀)) j_(a b) ψ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH
open scoped BigOperators

variable {K : Type} [Field K] [StarRing K] {dim : ℕ → ℕ} {q : ℕ} {hL hR : Blocks K} {Y : Word}

omit [StarRing K] in
/-- In four nested finite sums, the third sum can be moved to the outside. -/
theorem sum_comm_12_island {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (f : A → B → C → D → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := by
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [StarRing K] in
/-- Summing over the assignments of a word commutes with right multiplication by a constant. -/
theorem sumOver_mul_right' (w : Word) (f : List ℕ → K) (c : K) :
    sumOver dim w (fun l => f l * c) = sumOver dim w f * c :=
  sumOver_mul_right w f c

omit [StarRing K] in
/-- A state applied after a product of two word passages. -/
theorem sumOver_wordBlock_wordBlock (A B : Blocks K) (j i x z : ℕ) (ψ : List ℕ → K) (y' : List ℕ) :
    sumOver dim Y (fun y => wordBlock q A Y j i y' y * sumOver dim Y (fun y'' => wordBlock q B Y x z y y'' * ψ y'')) =
      sumOver dim Y (fun y'' => wmul dim Y (wordBlock q A Y j i) (wordBlock q B Y x z) y' y'' * ψ y'') := by
  unfold wmul
  simp only [← sumOver_mul_left, ← sumOver_mul_right']
  rw [sumOver_comm]
  exact sumOver_congr _ _ fun y _ => sumOver_congr _ _ fun y'' _ => by ring

/-- **The shore L**: the passage of `A_R` moves past an own block of `A_L` applied to a state natural for `A_R`. -/
theorem oppositeSwap_left (σa σb : ℕ → ℕ → ℕ → ℕ → K) (cube : WordCube dim q hL hR Y σa σb)
    (unit : ∀ v k v' k' : Fin q, ∑ z : Fin q, ∑ w : Fin q, star (σb z.val w.val v.val k.val) * σb z.val w.val v'.val k'.val =
      if v = v' ∧ k = k' then 1 else 0)
    (ψ : List ℕ → K) (natR : IsNaturalState dim q hR Y ψ)
    (i j x z : ℕ) (hi : i < q) (hj : j < q) (hx : x < q) (hz : z < q) (y' : List ℕ) (vy' : Valid dim Y y') :
    sumOver dim Y (fun y => wordBlock q hR Y j i y' y * sumOver dim Y (fun y'' => wordBlock q hL Y x z y y'' * ψ y'')) =
      ∑ a : Fin q, ∑ b : Fin q, (∑ w : Fin q, star (σb a.val w.val j x) * σa b.val w.val i z) *
        sumOver dim Y (fun y'' => wordBlock q hL Y a.val b.val y' y'' * ψ y'') := by
  rw [sumOver_wordBlock_wordBlock]
  -- the product in the other order, by the unitarity of `σb`
  have inv : ∀ y'', Valid dim Y y'' →
      wmul dim Y (wordBlock q hR Y j i) (wordBlock q hL Y x z) y' y'' =
        ∑ z₀ : Fin q, ∑ w₀ : Fin q, star (σb z₀.val w₀.val j x) * ∑ f : Fin q, ∑ c : Fin q, σa f.val c.val i z *
          wmul dim Y (wordBlock q hL Y z₀.val f.val) (wordBlock q hR Y w₀.val c.val) y' y'' := by
    intro y'' vy''
    have e : ∀ z₀ w₀ : Fin q, (∑ f : Fin q, ∑ c : Fin q, σa f.val c.val i z *
        wmul dim Y (wordBlock q hL Y z₀.val f.val) (wordBlock q hR Y w₀.val c.val) y' y'') =
        ∑ v : Fin q, ∑ k : Fin q, σb z₀.val w₀.val v.val k.val *
          wmul dim Y (wordBlock q hR Y v.val i) (wordBlock q hL Y k.val z) y' y'' :=
      fun z₀ w₀ => cube ⟨i, hi⟩ ⟨z, hz⟩ z₀ w₀ y' y'' vy' vy''
    simp only [e, Finset.mul_sum]
    calc
      _ = ∑ v : Fin q, ∑ k : Fin q, (if (⟨j, hj⟩ : Fin q) = v ∧ (⟨x, hx⟩ : Fin q) = k then 1 else 0) *
            wmul dim Y (wordBlock q hR Y v.val i) (wordBlock q hL Y k.val z) y' y'' := by
        rw [Finset.sum_eq_single ⟨j, hj⟩, Finset.sum_eq_single ⟨x, hx⟩]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · simp
        · intro v _ hv
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [Ne.symm hv]
        · simp
      _ = _ := by
        simp only [← unit ⟨j, hj⟩ ⟨x, hx⟩, Finset.sum_mul]
        rw [sum_comm_22_island]
        exact Finset.sum_congr rfl fun z₀ _ => Finset.sum_congr rfl fun w₀ _ =>
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => by ring
  rw [sumOver_congr _ _ fun y'' vy'' => by rw [inv y'' vy'']]
  -- a product with an opposite block applied to `ψ`
  have nat : ∀ z₀ f w₀ c : Fin q, sumOver dim Y (fun y'' =>
        wmul dim Y (wordBlock q hL Y z₀.val f.val) (wordBlock q hR Y w₀.val c.val) y' y'' * ψ y'') =
      (if w₀ = c then 1 else 0) * sumOver dim Y (fun y'' => wordBlock q hL Y z₀.val f.val y' y'' * ψ y'') := by
    intro z₀ f w₀ c
    unfold wmul
    simp only [← sumOver_mul_right']
    rw [sumOver_comm]
    calc
      _ = sumOver dim Y (fun m => wordBlock q hL Y z₀.val f.val y' m *
            sumOver dim Y (fun y'' => wordBlock q hR Y w₀.val c.val m y'' * ψ y'')) := by
        refine sumOver_congr _ _ fun m _ => ?_
        rw [← sumOver_mul_left]
        exact sumOver_congr _ _ fun y'' _ => by ring
      _ = _ := by
        rw [← sumOver_mul_left]
        refine sumOver_congr _ _ fun m vm => ?_
        rw [natR c.val w₀.val c.isLt w₀.isLt m vm]
        by_cases e : w₀ = c
        · subst e; simp
        · have : ¬ w₀.val = c.val := fun h => e (Fin.ext h)
          simp [this, e]
  have expand : ∀ y'', (∑ z₀ : Fin q, ∑ w₀ : Fin q, star (σb z₀.val w₀.val j x) * ∑ f : Fin q, ∑ c : Fin q,
        σa f.val c.val i z * wmul dim Y (wordBlock q hL Y z₀.val f.val) (wordBlock q hR Y w₀.val c.val) y' y'') * ψ y'' =
      ∑ z₀ : Fin q, ∑ f : Fin q, ∑ w₀ : Fin q, ∑ c : Fin q, star (σb z₀.val w₀.val j x) * σa f.val c.val i z *
        (wmul dim Y (wordBlock q hL Y z₀.val f.val) (wordBlock q hR Y w₀.val c.val) y' y'' * ψ y'') := by
    intro y''
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₀ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun w₀ _ => Finset.sum_congr rfl fun c _ => by ring
  rw [sumOver_congr _ _ fun y'' _ => expand y'']
  simp only [sumOver_finset_sum, sumOver_mul_left, nat]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single w]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · simp

/-- **The shore R**: the passage of `A_L` moves past an own block of `A_R` applied to a state natural for `A_L`. -/
theorem oppositeSwap_right (σa σb : ℕ → ℕ → ℕ → ℕ → K) (cube : WordCube dim q hL hR Y σa σb)
    (unit : ∀ f c f' c' : Fin q, ∑ y₀ : Fin q, ∑ x₀ : Fin q, star (σa f.val c.val y₀.val x₀.val) * σa f'.val c'.val y₀.val x₀.val =
      if f = f' ∧ c = c' then 1 else 0)
    (ψ : List ℕ → K) (nat_l : IsNaturalState dim q hL Y ψ)
    (i j x z : ℕ) (hi : i < q) (hj : j < q) (hx : x < q) (hz : z < q) (y' : List ℕ) (vy' : Valid dim Y y') :
    sumOver dim Y (fun y => wordBlock q hL Y j i y' y * sumOver dim Y (fun y'' => wordBlock q hR Y x z y y'' * ψ y'')) =
      ∑ a : Fin q, ∑ b : Fin q, (∑ x₀ : Fin q, star (σa i z b.val x₀.val) * σb j x a.val x₀.val) *
        sumOver dim Y (fun y'' => wordBlock q hR Y a.val b.val y' y'' * ψ y'') := by
  rw [sumOver_wordBlock_wordBlock]
  have inv : ∀ y'', Valid dim Y y'' →
      wmul dim Y (wordBlock q hL Y j i) (wordBlock q hR Y x z) y' y'' =
        ∑ y₀ : Fin q, ∑ x₀ : Fin q, star (σa i z y₀.val x₀.val) * ∑ v : Fin q, ∑ k : Fin q, σb j x v.val k.val *
          wmul dim Y (wordBlock q hR Y v.val y₀.val) (wordBlock q hL Y k.val x₀.val) y' y'' := by
    intro y'' vy''
    have e : ∀ y₀ x₀ : Fin q, (∑ v : Fin q, ∑ k : Fin q, σb j x v.val k.val *
        wmul dim Y (wordBlock q hR Y v.val y₀.val) (wordBlock q hL Y k.val x₀.val) y' y'') =
        ∑ f : Fin q, ∑ c : Fin q, σa f.val c.val y₀.val x₀.val *
          wmul dim Y (wordBlock q hL Y j f.val) (wordBlock q hR Y x c.val) y' y'' :=
      fun y₀ x₀ => (cube y₀ x₀ ⟨j, hj⟩ ⟨x, hx⟩ y' y'' vy' vy'').symm
    simp only [e, Finset.mul_sum]
    calc
      _ = ∑ f : Fin q, ∑ c : Fin q, (if (⟨i, hi⟩ : Fin q) = f ∧ (⟨z, hz⟩ : Fin q) = c then 1 else 0) *
            wmul dim Y (wordBlock q hL Y j f.val) (wordBlock q hR Y x c.val) y' y'' := by
        rw [Finset.sum_eq_single ⟨i, hi⟩, Finset.sum_eq_single ⟨z, hz⟩]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · simp
        · intro v _ hv
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [Ne.symm hv]
        · simp
      _ = _ := by
        simp only [← unit ⟨i, hi⟩ ⟨z, hz⟩, Finset.sum_mul]
        rw [sum_comm_22_island]
        exact Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun x₀ _ =>
          Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => by ring
  rw [sumOver_congr _ _ fun y'' vy'' => by rw [inv y'' vy'']]
  have nat : ∀ v y₀ k x₀ : Fin q, sumOver dim Y (fun y'' =>
        wmul dim Y (wordBlock q hR Y v.val y₀.val) (wordBlock q hL Y k.val x₀.val) y' y'' * ψ y'') =
      (if k = x₀ then 1 else 0) * sumOver dim Y (fun y'' => wordBlock q hR Y v.val y₀.val y' y'' * ψ y'') := by
    intro v y₀ k x₀
    unfold wmul
    simp only [← sumOver_mul_right']
    rw [sumOver_comm]
    calc
      _ = sumOver dim Y (fun m => wordBlock q hR Y v.val y₀.val y' m *
            sumOver dim Y (fun y'' => wordBlock q hL Y k.val x₀.val m y'' * ψ y'')) := by
        refine sumOver_congr _ _ fun m _ => ?_
        rw [← sumOver_mul_left]
        exact sumOver_congr _ _ fun y'' _ => by ring
      _ = _ := by
        rw [← sumOver_mul_left]
        refine sumOver_congr _ _ fun m vm => ?_
        rw [nat_l x₀.val k.val x₀.isLt k.isLt m vm]
        by_cases e : k = x₀
        · subst e; simp
        · have : ¬ k.val = x₀.val := fun h => e (Fin.ext h)
          simp [this, e]
  have expand : ∀ y'', (∑ y₀ : Fin q, ∑ x₀ : Fin q, star (σa i z y₀.val x₀.val) * ∑ v : Fin q, ∑ k : Fin q,
        σb j x v.val k.val * wmul dim Y (wordBlock q hR Y v.val y₀.val) (wordBlock q hL Y k.val x₀.val) y' y'') * ψ y'' =
      ∑ v : Fin q, ∑ y₀ : Fin q, ∑ x₀ : Fin q, ∑ k : Fin q, star (σa i z y₀.val x₀.val) * σb j x v.val k.val *
        (wmul dim Y (wordBlock q hR Y v.val y₀.val) (wordBlock q hL Y k.val x₀.val) y' y'' * ψ y'') := by
    intro y''
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [sum_comm_12_island]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun x₀ _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [sumOver_congr _ _ fun y'' _ => expand y'']
  simp only [sumOver_finset_sum, sumOver_mul_left, nat]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [Finset.sum_eq_single x₀]
  · simp
  · intro c _ hc; simp [hc]
  · simp

end SymPlGH.Record.Direct
