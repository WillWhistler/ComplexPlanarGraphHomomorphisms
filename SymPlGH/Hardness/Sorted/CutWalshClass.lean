module

public import SymPlGH.Hardness.Sorted.CyclesSlices
public import SymPlGH.Geometry.PlanarBoundaryValue

/-!
# The Walsh transforms of a plane class form a term class

Section 27 (the cut binaries are plane binary gadgets), in Walsh
coordinates. For a plane class `C`, `WalshMem C n F` says that the positional tensor `F`
of `n` legs is the Walsh transform `l ↦ walshL l f` of a member `f ∈ C.mem n`.

* `walsh_term_class C`: these Walsh transforms form a `SymPlGH.Geometry.TermClass`:
  juxtaposition and rotation commute with the transform; the contraction of two adjacent
  legs becomes, up to the factor `2^e`, the summation of a common label
  (`δ(z, z') = 2^{-e} Σ_γ χ_γ(z) χ_γ(z')`); the unit and the identity come from the tied
  edge with all weights one.
* `WalshMem.smul`: scalars of the coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.Core
open PlaneClass
open scoped Classical

variable {e : ℕ} {G : Type} {group : Fin e → G}

/-- The Walsh transform of a member, as a positional tensor. -/
def WalshMem (C : PlaneClass group) (n : ℕ) (F : List (Cube e) → ℂ) : Prop :=
  ∃ f ∈ C.mem n, ∀ l : List (Cube e), l.length = n → F l = walshL l f

variable (C : PlaneClass group)

/-- Every power of two lies in the coefficient field of the class. -/
theorem two_pow_mem (k : ℕ) : ((2 : ℂ) ^ k) ∈ C.coeff :=
  C.coeff.pow_mem (by exact_mod_cast natCast_mem C.coeff 2) k

/-- Every inverse power of two lies in the coefficient field of the class. -/
theorem two_pow_inv_mem (k : ℕ) : ((2 : ℂ) ^ k)⁻¹ ∈ C.coeff := C.coeff.inv_mem (two_pow_mem C k)

/-- Walsh membership is preserved by multiplication by a coefficient of the class. -/
theorem WalshMem.smul {n : ℕ} {F : List (Cube e) → ℂ} (h : WalshMem C n F) {c : ℂ}
    (hc : c ∈ C.coeff) : WalshMem C n fun l => c * F l := by
  obtain ⟨f, hf, hF⟩ := h
  exact ⟨_, C.smul c hc hf, fun l hl => by simp only; rw [hF l hl, walshL_mul_left]⟩

/-- The tied edge with all weights one is `2^e` times the identity. -/
theorem tiedEdge_one (x y : Cube e) :
    tiedEdge group (fun _ _ => (1 : ℂ)) x y = if x = y then (2 : ℂ) ^ e else 0 := by
  have := sum_chr_mul_chr' (e := e) x y
  simp only [tiedEdge, tiedWeight, Matrix.of_apply, Finset.prod_const_one, one_mul]
  exact this

/-- The identity binary on the cube. -/
def idBinary : Tensor e := fun l => if l.getD 0 cube0 = l.getD 1 cube0 then 1 else 0

/-- The identity binary is a member of arity two. -/
theorem idBinary_mem : idBinary ∈ C.mem 2 := by
  have h := C.smul _ (two_pow_inv_mem C e) (C.tied (fun _ _ => 1) fun _ _ => C.coeff.one_mem)
  refine C.congr h fun l _ => ?_
  simp only [ofBinary, tiedEdge_one, idBinary]
  split_ifs <;> simp

/-- The constant one is a member of arity zero. -/
theorem one_mem : (fun _ => (1 : ℂ)) ∈ C.mem 0 := by
  have h := C.contract (m := 0) (k := 0) (idBinary_mem C)
  have h' := C.smul _ (two_pow_inv_mem C e) h
  refine C.congr h' fun l _ => ?_
  simp only [idBinary, List.take_zero, List.drop_zero, List.nil_append, List.getD_cons_zero,
    List.getD_cons_succ, ↓reduceIte, Finset.sum_const, Finset.card_univ]
  rw [show Fintype.card (Cube e) = 2 ^ e by simp]
  simp

/-- **Walsh contraction**: summing a common label of two adjacent legs is `2^e` times the
transform of the contraction. -/
theorem walshL_contract (m : ℕ) (f : Tensor e) (as bs : List (Cube e)) (has : as.length = m) :
    ∑ γ, walshL (as ++ γ :: γ :: bs) f =
      (2 : ℂ) ^ e * walshL (as ++ bs) (fun l => ∑ z, f (l.take m ++ z :: z :: l.drop m)) := by
  have key : ∀ l : List (Cube e), l.length = m →
      ∑ γ, walshL (γ :: γ :: bs) (fun l' => f (l ++ l')) =
        (2 : ℂ) ^ e * walshL bs (fun l' => ∑ z, f ((l ++ l').take m ++ z :: z :: (l ++ l').drop m)) := by
    intro l hl
    have inner : ∀ l', (∑ z, f ((l ++ l').take m ++ z :: z :: (l ++ l').drop m)) =
        ∑ z, f (l ++ z :: z :: l') := fun l' => by
      rw [List.take_left' hl, List.drop_left' hl]
    simp only [inner, walshL_sum, walshL_cons, Finset.mul_sum]
    rw [← sum_comm3]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : ∀ y, ∑ γ, chr γ x * (chr γ y * walshL bs (fun l' => f (l ++ x :: y :: l'))) =
        (if x = y then (2 : ℂ) ^ e else 0) * walshL bs (fun l' => f (l ++ x :: y :: l')) := fun y => by
      rw [← sum_chr_mul_chr' x y, Finset.sum_mul]
      exact Finset.sum_congr rfl fun γ _ => by ring
    rw [Finset.sum_congr rfl fun y _ => h1 y,
      Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp
  simp only [walshL_append]
  rw [← walshL_sum, ← walshL_mul_left]
  exact walshL_congr as fun l hl => key l (by rw [hl, has])

/-- The Walsh transform of a juxtaposition is the product of the Walsh transforms. -/
theorem walshL_juxt (m : ℕ) (f g : Tensor e) (l : List (Cube e)) (hl : m ≤ l.length) :
    walshL l (fun l' => f (l'.take m) * g (l'.drop m)) = walshL (l.take m) f * walshL (l.drop m) g := by
  conv_lhs => rw [← List.take_append_drop m l]
  rw [walshL_append]
  have hm : (l.take m).length = m := by simp; omega
  rw [walshL_congr (l.take m) (g := fun l₁ => f l₁ * walshL (l.drop m) g) fun l₁ hl₁ => by
    rw [← walshL_mul_left]
    refine walshL_congr _ fun l₂ _ => ?_
    rw [hm] at hl₁
    rw [List.take_left' hl₁, List.drop_left' hl₁]]
  rw [show (fun l₁ => f l₁ * walshL (l.drop m) g) = fun l₁ => walshL (l.drop m) g * f l₁ from
    funext fun _ => mul_comm _ _, walshL_mul_left, mul_comm]

/-- **The Walsh transforms of the members form a term class.** -/
theorem walsh_term_class : SymPlGH.Geometry.TermClass (WalshMem C) where
  congr := by
    rintro n F F' ⟨f, hf, hF⟩ h
    exact ⟨f, hf, fun l hl => (h l hl).symm.trans (hF l hl)⟩
  unit := ⟨_, one_mem C, fun l hl => by
    rw [List.length_eq_zero_iff] at hl
    subst hl
    rfl⟩
  cup := by
    refine ⟨_, C.smul _ (two_pow_inv_mem C e) (idBinary_mem C), fun l hl => ?_⟩
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
    rw [walshL_mul_left, walshL_pair]
    have : ∀ x : Cube e, ∑ y, chr a x * chr b y * idBinary [x, y] = chr a x * chr b x := by
      intro x
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [idBinary, Ne.symm hy]) (by simp)]
      simp [idBinary]
    simp only [this, sum_chr_mul_chr]
    split_ifs <;> simp
  rotate := by
    rintro n F ⟨f, hf, hF⟩
    refine ⟨_, C.rotate hf, fun l hl => ?_⟩
    rcases l with _ | ⟨a, rest⟩
    · simp only [List.rotate_nil]
      rw [hF [] hl]
      rfl
    · have hrot : (a :: rest).rotate 1 = rest ++ [a] := by simp
      simp only
      rw [hrot, hF _ (by rw [← hl]; simp), walshL_rotate rest [a] f]
      rfl
  juxt := by
    rintro m n F G ⟨f, hf, hF⟩ ⟨g, hg, hG⟩
    refine ⟨_, C.juxt hf hg, fun l hl => ?_⟩
    simp only
    rw [walshL_juxt m f g l (by omega), hF _ (by simp; omega), hG _ (by simp; omega)]
  contract := by
    rintro m k F ⟨f, hf, hF⟩
    refine ⟨_, C.smul _ (two_pow_mem C e) (C.contract hf), fun l hl => ?_⟩
    have hm : (l.take m).length = m := by simp; omega
    rw [walshL_mul_left]
    have hsum : ∀ γ, F (l.take m ++ γ :: γ :: l.drop m) = walshL (l.take m ++ γ :: γ :: l.drop m) f :=
      fun γ => hF _ (by simp; omega)
    simp only [hsum]
    rw [walshL_contract m f (l.take m) (l.drop m) hm, List.take_append_drop]

end SymPlGH.Hardness.Sorted.Cycles
