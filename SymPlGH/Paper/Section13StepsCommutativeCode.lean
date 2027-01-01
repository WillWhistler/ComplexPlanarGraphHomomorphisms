module

public import SymPlGH.Paper.Section13StepsWedderburnFunctions
public import SymPlGH.Evaluation.Frames.SlotResolutionExists
public import SymPlGH.Evaluation.Frames.FrameCarrier
public import SymPlGH.Paper.Section13Renumberings
public import SymPlGH.Evaluation.Odd.Record.Member.MemberAct
public import SymPlGH.Evaluation.Frames.RegularCentral
public import SymPlGH.Evaluation.Frames.FrameLeftMerge

/-!
# The algebra of numberings of one label wire is commutative iff the self-passage is the exchange
(Lemma 13.18)

One label wire `L_s` of a family `F`, with `d = n + 2` labels and the list wire of `d` slots, is the
family `F.single s` with one wire, all slots of the list wire being of its sort. Its algebra of
numberings, in orthonormal coordinates `R` of the regular range (which exist,
`code_slotResolution_exists`), is `famAlg R`.

* `commutative_code`: the product of `N` is commutative if and only if the self-passage
  `F.cross s s` is the exchange of the basis vectors, and then `N` is the algebra of the functions
  on the `d!` numberings, with the unit the constant function and `γ_j(e_a)` the indicator of the
  numberings that put `a` at `j`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsCommutativeCode

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Paper.StepsNumberedAlgebra
open SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsWedderburnExchange
open SymPlGH.Paper.StepsWedderburnFunctions
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

/-- All slots of the list wire of one label wire have its sort. -/
abbrev codeSort : Fin (n + 2) → Unit := fun _ => ()

theorem code_full (full : Fintype.card (F.X s) = n + 2) :
    ∀ u, (F.single s).slotCount (codeSort n) u = Fintype.card ((F.single s).X u) := by
  intro u
  change (Finset.univ.filter fun i : Fin (n + 2) => () = u).card = Fintype.card (F.X s)
  rw [full, Finset.filter_true_of_mem (fun i _ => Subsingleton.elim _ _), Finset.card_univ,
    Fintype.card_fin]

/-- Orthonormal coordinates of the algebra of numberings of one label wire exist. -/
theorem code_slotResolution_exists (full : Fintype.card (F.X s) = n + 2) :
    ∃ k, Nonempty ((F.single s).SlotResolution (codeSort n) k) :=
  (F.single s).slotResolution_exists (codeSort n) (code_full F s n full)

/-- **Lemma 13.18 for one label wire.** Let `L_s` have `d = n + 2` labels, its self-passage fixing
the copying tensor. The product of its algebra of numberings `N` is commutative if and only if the
self-passage is the exchange of the basis vectors; and then `N` is the algebra of the functions on
the numberings, by an isomorphism that carries the product of functions to the product of `N`, the
constant function `1` to the unit, and the indicator of the numberings that put the label `a` at the
number `j` to `γ_j(e_a)`. -/
theorem commutative_code (full : Fintype.card (F.X s) = n + 2) {k : ℕ}
    (R : (F.single s).SlotResolution (codeSort n) k) :
    ((∀ x y : Fin k → ℂ, (famAlg R).mul x y = (famAlg R).mul y x) ↔ IsExchange (F.cross s s)) ∧
    (IsExchange (F.cross s s) →
      ∃ Φ : (Numberings (F.single s) (codeSort n) → ℂ) ≃ₗ[ℂ] (Fin k → ℂ),
        (∀ f g, Φ (f * g) = (famAlg R).mul (Φ f) (Φ g)) ∧ Φ 1 = (famAlg R).u ∧
        ∀ j a, Φ (fun x => if x.1 ((F.single s).slotAt (codeSort n) () j) = ⟨(), a⟩ then 1 else 0) =
          (famWires R (code_full F s n full)).γ () j a) := by
  have hiff := famAlg_comm_iff R (code_full F s n full)
  have single : (∀ u v : Unit, IsExchange ((F.single s).cross u v)) ↔ IsExchange (F.cross s s) :=
    ⟨fun h => h () (), fun h _ _ => h⟩
  refine ⟨hiff.trans single, fun hX => ?_⟩
  obtain ⟨Φ, hm, hu, hγ⟩ := famAlg_functions R (code_full F s n full) (single.mpr hX)
  exact ⟨Φ, hm, hu, fun j a => hγ () j a⟩

/-! ### Sufficiency: two numbers that commute on different labels -/

section Pair

variable {K : Type} [Fintype K] [DecidableEq K] {A : NumAlg K}
  {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (W : NumWires A ι X J)

/-- If `γ_j(e_a)` and `γ_{j'}(e_b)` commute for `a ≠ b`, they commute for all `a, b`, the products
at equal labels vanishing. -/
theorem pair_comm_all {s : ι} {j j' : J s} (hj : j ≠ j')
    (pc : ∀ a b, a ≠ b → A.mul (W.γ s j a) (W.γ s j' b) = A.mul (W.γ s j' b) (W.γ s j a))
    (a b : X s) : A.mul (W.γ s j a) (W.γ s j' b) = A.mul (W.γ s j' b) (W.γ s j a) := by
  by_cases hab : a = b
  · subst hab
    rw [W.mul_point, W.mul_point, if_neg hj, if_neg (Ne.symm hj)]
  · exact pc a b hab

theorem pair_fpair_mul {s : ι} {j j' : J s} (hj : j ≠ j')
    (pc : ∀ a b, a ≠ b → A.mul (W.γ s j a) (W.γ s j' b) = A.mul (W.γ s j' b) (W.γ s j a))
    (a a' b b' : X s) :
    A.mul (fpair W s s j j' a b) (fpair W s s j j' a' b') =
      if a = a' ∧ b = b' then fpair W s s j j' a b else 0 := by
  simp only [fpair]
  have e : A.mul (A.mul (W.γ s j a) (W.γ s j' b)) (A.mul (W.γ s j a') (W.γ s j' b')) =
      A.mul (A.mul (W.γ s j a) (W.γ s j a')) (A.mul (W.γ s j' b) (W.γ s j' b')) := by
    rw [mul_assoc', ← mul_assoc' A (W.γ s j' b), ← pair_comm_all W hj pc a' b, mul_assoc',
      ← mul_assoc']
  rw [e, W.mul_same, W.mul_same]
  by_cases ha : a = a'
  · by_cases hb : b = b'
    · subst ha hb
      rw [if_pos rfl, if_pos rfl, if_pos ⟨rfl, rfl⟩]
    · simp [hb, mul_zero_right]
  · simp only [ha, if_false, false_and]
    funext k; simp [NumAlg.mul]

/-- **Lemma 13.18, sufficiency**: if `γ_j(e_a)` and `γ_{j'}(e_b)` commute for two numbers `j ≠ j'`
and all labels `a ≠ b`, and `f_{ab} ≠ 0` for `a ≠ b`, then the self-passage, which is self-adjoint
and whose blocks fix or kill the constant vector, is the exchange. -/
theorem isExchange_of_pair_comm (s : ι) (j j' : J s) (hj : j ≠ j')
    (P : Matrix (X s × X s) (X s × X s) ℂ)
    (h : A.m * (W.Gam s j ⊗ₖ W.Gam s j') = A.m * (W.Gam s j' ⊗ₖ W.Gam s j) * P)
    (pc : ∀ a b, a ≠ b → A.mul (W.γ s j a) (W.γ s j' b) = A.mul (W.γ s j' b) (W.γ s j a))
    (nz : ∀ a b, a ≠ b → fpair W s s j j' a b ≠ 0) (herm : Pᴴ = P)
    (flip : ∀ a b : X s, passageBlock P a b *ᵥ (fun _ : X s => (1 : ℂ)) =
      if a = b then (fun _ => (1 : ℂ)) else (0 : X s → ℂ)) : IsExchange P := by
  have swap : ∀ (a' b' : X s), fpair W s s j' j b' a' = fpair W s s j j' a' b' := fun a' b' =>
    (pair_comm_all W hj pc a' b').symm
  have entry : ∀ (a a'' b b'' : X s), P (b'', a'') (a, b) • fpair W s s j j' a'' b'' =
      if a = a'' ∧ b = b'' then fpair W s s j j' a b else 0 := by
    intro a a'' b b''
    have hf := fpair_exchange W s s j j' P h a b
    have m : A.mul (fpair W s s j j' a b) (fpair W s s j j' a'' b'') =
        A.mul (∑ q : X s × X s, P q (a, b) • fpair W s s j' j q.1 q.2) (fpair W s s j j' a'' b'') := by
      rw [← hf]
    rw [pair_fpair_mul W hj pc, mul_sum_smul_left] at m
    rw [m, Fintype.sum_prod_type, Finset.sum_eq_single b'', Finset.sum_eq_single a'']
    · rw [swap, pair_fpair_mul W hj pc]; simp
    · intro a' _ ha'; rw [swap, pair_fpair_mul W hj pc]; simp [ha']
    · simp
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [swap, pair_fpair_mul W hj pc]; simp [hb']
    · simp
  have off : ∀ a'' b'' a b, a'' ≠ b'' → P (b'', a'') (a, b) = if a'' = a ∧ b'' = b then 1 else 0 := by
    intro a'' b'' a b hne
    have e := entry a a'' b b''
    by_cases hab : a'' = a ∧ b'' = b
    · obtain ⟨rfl, rfl⟩ := hab
      simp only [and_self, ite_true] at e ⊢
      have : (P (b'', a'') (a'', b'') - 1) • fpair W s s j j' a'' b'' = 0 := by
        rw [sub_smul, e, one_smul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right (nz _ _ hne))
    · have hab' : ¬ (a = a'' ∧ b = b'') := fun h' => hab ⟨h'.1.symm, h'.2.symm⟩
      simp only [hab', ite_false] at e
      simp only [hab, ite_false]
      exact (smul_eq_zero.mp e).resolve_right (nz _ _ hne)
  have diagOff : ∀ c a b, a ≠ b → P (c, c) (a, b) = 0 := by
    intro c a b hab
    have e : P (c, c) (a, b) = star (P (a, b) (c, c)) := by
      conv_lhs => rw [← herm]
      rfl
    rw [e, off b a c c (Ne.symm hab)]
    have : ¬ (b = c ∧ a = c) := fun h' => hab (h'.2.trans h'.1.symm)
    simp [this]
  have diag : ∀ c d, P (c, c) (d, d) = if c = d then 1 else 0 := by
    intro c d
    have e := congrFun (flip c d) c
    simp only [Matrix.mulVec, dotProduct, passageBlock, mul_one] at e
    rw [Finset.sum_eq_single d (fun z _ hz => diagOff c d z (Ne.symm hz)) (by simp)] at e
    rw [e]
    by_cases hcd : c = d <;> simp [hcd]
  intro v u u' v'
  by_cases huv : u = v
  · subst huv
    by_cases hu' : u' = v'
    · subst hu'
      rw [diag]
      by_cases h' : u = u' <;> simp [h']
    · rw [diagOff u u' v' hu']
      have : ¬ (u = u' ∧ u = v') := fun h' => hu' (h'.1.symm.trans h'.2)
      simp [this]
  · exact off u v u' v' huv

end Pair

/-! ### Lemma 13.18 for one label wire, with the renumberings -/

/-- A renumbering acts on the numberings by precomposition with its slot permutation. -/
def renNumbering {k : ℕ} (g : SlotPerm ((F.single s).slotCount (codeSort n)))
    (x : Numberings (F.single s) (codeSort n)) : Numberings (F.single s) (codeSort n) :=
  ⟨x.1 ∘ slotPerm (codeSort n) g, x.2.1.comp (slotPerm (codeSort n) g).injective, fun _ => rfl⟩

theorem slotAt_code_surj (i : Fin (n + 2)) :
    ∃ j, (F.single s).slotAt (codeSort n) () j = i :=
  ⟨(slotSigma (codeSort n) i).2, (slotSigma (codeSort n)).symm_apply_apply i⟩

/-- **Lemma 13.18 for one label wire, in full.** Let `L_s` have `d = n + 2` labels, its self-passage
fixing the copying tensor, and let `N` be its algebra of numberings in coordinates `R`.
(a) The product of `N` is commutative if and only if the self-passage is the exchange.
(b) For this it suffices that `γ_j(e_a)` and `γ_{j'}(e_b)` commute for two numbers `j ≠ j'` and all
labels `a ≠ b`.
(c) Then `N` is the algebra of the functions on the `d!` numberings: there is a linear isomorphism
`Φ` carrying products to products, `1` to the unit, the indicator of the numberings that put `a` at
`j` to `γ_j(e_a)`, and precomposition with a renumbering `g` to the renumbering `α_g` of `N`. -/
theorem commutative_code_full_core (full : Fintype.card (F.X s) = n + 2) {k : ℕ}
    (R : (F.single s).SlotResolution (codeSort n) k) :
    ((∀ x y : Fin k → ℂ, (famAlg R).mul x y = (famAlg R).mul y x) ↔ IsExchange (F.cross s s)) ∧
    (∀ j j' : Fin ((F.single s).slotCount (codeSort n) ()), j ≠ j' →
      (∀ a b, a ≠ b → (famAlg R).mul ((famWires R (code_full F s n full)).γ () j a)
          ((famWires R (code_full F s n full)).γ () j' b) =
        (famAlg R).mul ((famWires R (code_full F s n full)).γ () j' b)
          ((famWires R (code_full F s n full)).γ () j a)) →
      IsExchange (F.cross s s)) ∧
    (IsExchange (F.cross s s) →
      ∃ Φ : (Numberings (F.single s) (codeSort n) → ℂ) ≃ₗ[ℂ] (Fin k → ℂ),
        (∀ f g, Φ (f * g) = (famAlg R).mul (Φ f) (Φ g)) ∧ Φ 1 = (famAlg R).u ∧
        (∀ j a, Φ (fun x => if x.1 ((F.single s).slotAt (codeSort n) () j) = ⟨(), a⟩ then 1 else 0) =
          (famWires R (code_full F s n full)).γ () j a) ∧
        ∀ (g : SlotPerm ((F.single s).slotCount (codeSort n))) f,
          R.α g *ᵥ Φ f = Φ (f ∘ renNumbering F s n (k := k) g)) := by
  have fullG := code_full F s n full
  set W := famWires R fullG
  have hiff := famAlg_comm_iff R fullG
  have single : (∀ u v : Unit, IsExchange ((F.single s).cross u v)) ↔ IsExchange (F.cross s s) :=
    ⟨fun h => h () (), fun h _ _ => h⟩
  refine ⟨hiff.trans single, fun j j' hj pc => ?_, fun hX => ?_⟩
  · have ren : ∀ g : ∀ t, Equiv.Perm (Fin ((F.single s).slotCount (codeSort n) t)),
        ∃ φ : Matrix (Fin k) (Fin k) ℂ,
          (∀ x y, φ *ᵥ (famAlg R).mul x y = (famAlg R).mul (φ *ᵥ x) (φ *ᵥ y)) ∧
            ∀ t j x, φ *ᵥ W.γ t j x = W.γ t (g t j) x :=
      fun g => ⟨R.α g, famAlg_renumber R fullG g⟩
    have hu := famAlg_unit_ne_zero R fullG
    have rel : (famAlg R).m * (W.Gam () j ⊗ₖ W.Gam () j') =
        (famAlg R).m * (W.Gam () j' ⊗ₖ W.Gam () j) * (F.single s).cross () () := by
      have h := W.mul_exchange () () j j' _ ((F.single s).cross () ()) (fam_selfEq R fullG () j)
        (famPass R fullG ((F.single s).lineCarrier ())).iso
        ((famPass R fullG ((F.single s).lineCarrier ())).slide_mat () j')
        ((F.single s).unitary () ()).2
      rwa [(F.single s).opposite () (), Matrix.conjTranspose_conjTranspose] at h
    refine isExchange_of_pair_comm W () j j' hj ((F.single s).cross () ()) rel pc
      (fun a b hab => fpair_ne_zero_self W ren hu hj hab) ?_ ((F.single s).unitFlip () ())
    rw [← (F.single s).opposite () ()]
  · obtain ⟨Φ, hm, hu, hγ⟩ := famAlg_functions R fullG (single.mpr hX)
    refine ⟨Φ, hm, hu, fun j a => hγ () j a, fun g f => ?_⟩
    obtain ⟨hhom, hmove⟩ := famAlg_renumber R fullG g
    have hunit : R.α g *ᵥ (famAlg R).u = (famAlg R).u := Renumberings.resolution_unit R g
    -- the generators
    have gen : ∀ (i : Fin (n + 2)) (c : (F.single s).Pt),
        R.α g *ᵥ Φ (fun y : Numberings (F.single s) (codeSort n) => if y.1 i = c then 1 else 0) =
          Φ ((fun y : Numberings (F.single s) (codeSort n) => if y.1 i = c then 1 else 0) ∘
            renNumbering F s n (k := k) g) := by
      intro i c
      obtain ⟨j, rfl⟩ := slotAt_code_surj F s n i
      obtain ⟨u, a⟩ := c
      cases u
      rw [hγ () j a, hmove]
      have e : ((fun y : Numberings (F.single s) (codeSort n) =>
          if y.1 ((F.single s).slotAt (codeSort n) () j) = ⟨(), a⟩ then (1 : ℂ) else 0) ∘
            renNumbering F s n (k := k) g) =
          fun y => if y.1 ((F.single s).slotAt (codeSort n) () (g () j)) = ⟨(), a⟩ then 1 else 0 := by
        funext y
        simp only [Function.comp_apply, renNumbering, CodeFamily.slotAt, slotPerm_symm_mk]
        congr
      rw [e, hγ () (g () j) a]
    -- products of generators
    have prodL : ∀ l : List (Numberings (F.single s) (codeSort n) → ℂ),
        (∀ G ∈ l, R.α g *ᵥ Φ G = Φ (G ∘ renNumbering F s n (k := k) g)) →
          R.α g *ᵥ Φ l.prod = Φ (l.prod ∘ renNumbering F s n (k := k) g) := by
      intro l
      induction l with
      | nil => intro _; simp only [List.prod_nil]; rw [hu]; exact hunit.trans hu.symm
      | cons G l ih =>
        intro hl
        rw [List.prod_cons, hm, hhom, hl G (List.mem_cons_self), ih fun G' hG' => hl G'
          (List.mem_cons_of_mem _ hG'), ← hm]
        rfl
    -- the indicator of one numbering
    have delta : ∀ x : Numberings (F.single s) (codeSort n),
        (fun y : Numberings (F.single s) (codeSort n) => if y = x then (1 : ℂ) else 0) =
          ((List.finRange (n + 2)).map fun i =>
            fun y : Numberings (F.single s) (codeSort n) => if y.1 i = x.1 i then (1 : ℂ) else 0).prod := by
      intro x
      funext y
      rw [Pi.list_prod_apply]
      simp only [List.map_map]
      by_cases hxy : y = x
      · subst hxy
        rw [if_pos rfl]
        refine (List.prod_eq_one fun c hc => ?_).symm
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
        simp
      · rw [if_neg hxy]
        obtain ⟨i, hi⟩ : ∃ i, y.1 i ≠ x.1 i := by
          by_contra hc; push_neg at hc; exact hxy (Subtype.ext (funext hc))
        refine (List.prod_eq_zero (List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩)).symm
        simp [hi]
    have hdelta : ∀ x : Numberings (F.single s) (codeSort n),
        R.α g *ᵥ Φ (fun y => if y = x then (1 : ℂ) else 0) =
          Φ ((fun y => if y = x then (1 : ℂ) else 0) ∘ renNumbering F s n (k := k) g) := by
      intro x
      rw [delta x]
      refine prodL _ fun G hG => ?_
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hG
      exact gen i (x.1 i)
    have hf : f = ∑ x, f x • (fun y : Numberings (F.single s) (codeSort n) =>
        if y = x then (1 : ℂ) else 0) := by
      funext y
      simp [Finset.sum_apply]
    have hfc : f ∘ renNumbering F s n (k := k) g = ∑ x, f x • ((fun y : Numberings (F.single s) (codeSort n) =>
        if y = x then (1 : ℂ) else 0) ∘ renNumbering F s n (k := k) g) := by
      conv_lhs => rw [hf]
      funext y
      simp [Finset.sum_apply]
    conv_lhs => rw [hf]
    rw [hfc, map_sum, map_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, map_smul, Matrix.mulVec_smul, hdelta]

/-! ### The formulas in the list coordinates -/

section ListFormulas

variable (full : Fintype.card (F.X s) = n + 2) {k : ℕ}
  (R : (F.single s).SlotResolution (codeSort n) k)

/-- A list of the list wire of one label wire, as a map of the slots to the labels. -/
def tupPlain (t : (F.single s).Tup (codeSort n)) : Fin (n + 2) → F.X s := fun i => t i

/-- A numbering: a list with different labels at different slots. -/
def IsNumbering (t : (F.single s).Tup (codeSort n)) : Prop := Function.Injective (tupPlain F s n t)

noncomputable instance (t : (F.single s).Tup (codeSort n)) : Decidable (IsNumbering F s n t) :=
  Classical.dec _

/-- The column of a vector. -/
abbrev numCol₁ {K : Type} (x : K → ℂ) : Matrix K Unit ℂ := Matrix.of fun t _ => x t

theorem famAlg_mul_col (x y : Fin k → ℂ) :
    numCol₁ ((famAlg R).mul x y) = (F.single s).compMulOf (codeSort n) R.ι * columnTensor (numCol₁ x) (numCol₁ y) := by
  ext t u
  simp only [numCol₁, Matrix.of_apply, famAlg_mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    columnTensor_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

include full in
/-- **Lemma 13.18, the formulas in the list coordinates**: when the self-passage is the exchange,
the projection `p = ι ι^*` of the lists onto the numberings is diagonal, `p e_u = e_u` for a
numbering `u` (an injective list) and `p e_u = 0` otherwise; the product of `N` is the product of
functions on the lists, `ι(η η') = ι(η) ι(η')`; and `ι γ_j(e_a)` is the indicator of the numberings
that put `a` at `j`. -/
theorem code_listFormulas (hX : IsExchange (F.cross s s)) :
    R.ι * R.ιᴴ = Matrix.diagonal (fun t : (F.single s).Tup (codeSort n) =>
      if IsNumbering F s n t then (1 : ℂ) else 0) ∧
    (∀ x y : Fin k → ℂ, R.ι *ᵥ (famAlg R).mul x y = fun t => (R.ι *ᵥ x) t * (R.ι *ᵥ y) t) ∧
    ∀ j a, R.ι *ᵥ (famWires R (code_full F s n full)).γ () j a = fun t =>
      if IsNumbering F s n t ∧ t ((F.single s).slotAt (codeSort n) () j) = a then 1 else 0 := by
  set J := (F.single s).sectorMat (codeSort n) with hJ
  set Q := (F.single s).fQ n with hQ
  set p := R.ι * R.ιᴴ with hp
  have fullG := code_full F s n full
  have hXG : ∀ u v, IsExchange ((F.single s).cross u v) := fun _ _ => hX
  have fm := frameMul_of_exchange (F.single s) hXG (codeSort n)
  have pidem : p * p = p := by
    rw [hp, Matrix.mul_assoc, ← Matrix.mul_assoc R.ιᴴ, R.iso, Matrix.one_mul]
  have pι : p * R.ι = R.ι := by rw [hp, Matrix.mul_assoc, R.iso, Matrix.mul_one]
  -- `p` is diagonal
  have hdiag : ∀ z x, x ≠ z → p z x = 0 := by
    intro z x hxz
    have e := congrFun (congrFun R.frameMul_regular_left z) (x, z)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      fm] at e
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
      Finset.sum_ite_irrel] at e
    rw [if_neg (fun h => hxz h.symm)] at e
    simpa [hp, Matrix.mul_apply] using e
  set χ : (F.single s).Tup (codeSort n) → ℂ := fun z => p z z with hχ
  have hpd : p = Matrix.diagonal χ := by
    ext z x
    by_cases h : z = x
    · subst h; simp [hχ]
    · rw [Matrix.diagonal_apply_ne _ h, hdiag z x (Ne.symm h)]
  have χidem : ∀ z, χ z * χ z = χ z := by
    intro z
    have e := congrFun (congrFun pidem z) z
    rw [hpd, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at e
    exact e
  have χ01 : ∀ z, χ z = 0 ∨ χ z = 1 := by
    intro z
    have h := χidem z
    have : χ z * (χ z - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have pv : ∀ (v : (F.single s).Tup (codeSort n) → ℂ) z, (p *ᵥ v) z = χ z * v z := by
    intro v z; rw [hpd, Matrix.mulVec_diagonal]
  have ιfix : ∀ x : Fin k → ℂ, ∀ z, (R.ι *ᵥ x) z = χ z * (R.ι *ᵥ x) z := by
    intro x z
    rw [← pv, Matrix.mulVec_mulVec, pι]
  -- the product
  have hprod : ∀ x y : Fin k → ℂ, R.ι *ᵥ (famAlg R).mul x y = fun t => (R.ι *ᵥ x) t * (R.ι *ᵥ y) t := by
    intro x y
    funext z
    have e : R.ι * numCol₁ ((famAlg R).mul x y) =
        p * ((F.single s).frameMul (codeSort n) * columnTensor (R.ι * numCol₁ x) (R.ι * numCol₁ y)) := by
      rw [famAlg_mul_col, SymPlGH.Evaluation.Odd.Record.compMulOf_eq R, hp]
      simp only [Matrix.mul_assoc]
      rw [kronecker_mul_columnTensor]
    have e' := congrFun (congrFun e z) ()
    have l : (R.ι * numCol₁ ((famAlg R).mul x y)) z () = (R.ι *ᵥ (famAlg R).mul x y) z := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have fmc : ∀ (u w : Matrix ((F.single s).Tup (codeSort n)) Unit ℂ) z',
        ((F.single s).frameMul (codeSort n) * columnTensor u w) z' () = u z' () * w z' () := by
      intro u w z'
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single z' (fun x _ hx => Finset.sum_eq_zero fun y _ => by
        rw [fm, if_neg (fun h => hx h.1), zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single z' (fun y _ hy => by rw [fm, if_neg (fun h => hy h.2), zero_mul])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [fm, if_pos ⟨rfl, rfl⟩, one_mul, columnTensor_apply]
    have pm : ∀ (M : Matrix ((F.single s).Tup (codeSort n)) Unit ℂ) z', (p * M) z' () = χ z' * M z' () := by
      intro M z'
      rw [hpd, Matrix.diagonal_mul]
    rw [← l, e', pm, fmc]
    have cx : (R.ι * numCol₁ x) z () = (R.ι *ᵥ x) z := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have cy : (R.ι * numCol₁ y) z () = (R.ι *ᵥ y) z := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [cx, cy]
    conv_rhs => rw [ιfix x z]
    ring
  -- the images of the labels
  have Jq : Jᴴ * Q = p * Jᴴ := by
    have hΛ : J * Jᴴ = (F.single s).sortProjection (codeSort n) := (F.single s).sectorMat_range (codeSort n)
    have hQΛ : Q * (F.single s).sortProjection (codeSort n) = (F.single s).sortProjection (codeSort n) * Q :=
      (F.single s).fusedRegular_sortProjection n (codeSort n)
    have hJΛ : Jᴴ * (F.single s).sortProjection (codeSort n) = Jᴴ := by
      rw [← hΛ, ← Matrix.mul_assoc, (F.single s).sectorMat_iso (codeSort n), Matrix.one_mul]
    have hpr : p = Jᴴ * Q * J := R.range
    calc Jᴴ * Q = Jᴴ * (F.single s).sortProjection (codeSort n) * Q := by rw [hJΛ]
      _ = Jᴴ * (Q * (F.single s).sortProjection (codeSort n)) := by rw [Matrix.mul_assoc, ← hQΛ]
      _ = Jᴴ * Q * J * Jᴴ := by rw [← hΛ]; simp only [Matrix.mul_assoc]
      _ = p * Jᴴ := by rw [hpr]
  have gam : ∀ j a, R.ι *ᵥ (famWires R fullG).γ () j a = fun t =>
      χ t * if t ((F.single s).slotAt (codeSort n) () j) = a then 1 else 0 := by
    intro j a
    funext z
    set i := (F.single s).slotAt (codeSort n) () j
    have e : R.ι * (F.single s).compSlotImage (codeSort n) R ⟨(), a⟩ i =
        p * (Jᴴ * Matrix.of fun (v : Fin (n + 2) → (F.single s).Pt) (_ : Unit) => if v i = ⟨(), a⟩ then (1 : ℂ) else 0) := by
      unfold CodeFamily.compSlotImage
      rw [CodeFamily.fusedSlotPoint_literal, ← hJ, ← hQ, ← Matrix.mul_assoc Jᴴ Q, Jq,
        ← Matrix.mul_assoc R.ι, ← hp, Matrix.mul_assoc p Jᴴ, ← Matrix.mul_assoc p p, pidem]
    have e' := congrFun (congrFun e z) ()
    have l : (R.ι * (F.single s).compSlotImage (codeSort n) R ⟨(), a⟩ i) z () =
        (R.ι *ᵥ (famWires R fullG).γ () j a) z := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rfl
    rw [← l, e', hpd, Matrix.diagonal_mul]
    congr 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hJ, CodeFamily.sectorMat, Matrix.of_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp [CodeFamily.sectorEmb]
  -- `χ` vanishes off the numberings
  have off : ∀ z : (F.single s).Tup (codeSort n), ¬ IsNumbering F s n z → χ z = 0 := by
    intro z hz
    obtain ⟨i₁, i₂, he, hne⟩ : ∃ i₁ i₂, tupPlain F s n z i₁ = tupPlain F s n z i₂ ∧ i₁ ≠ i₂ := by
      unfold IsNumbering Function.Injective at hz
      push_neg at hz
      exact hz
    obtain ⟨j₁, s₁⟩ := slotAt_code_surj F s n i₁
    obtain ⟨j₂, s₂⟩ := slotAt_code_surj F s n i₂
    have hj : j₁ ≠ j₂ := fun h => hne (s₁.symm.trans (h ▸ s₂))
    have zero := (famWires R fullG).mul_point () j₁ j₂ (z i₁)
    rw [if_neg hj] at zero
    have e := congrFun (hprod ((famWires R fullG).γ () j₁ (z i₁)) ((famWires R fullG).γ () j₂ (z i₁))) z
    rw [zero, Matrix.mulVec_zero, gam, gam] at e
    have c₁ : z ((F.single s).slotAt (codeSort n) () j₁) = z i₁ := by rw [s₁]
    have c₂ : z ((F.single s).slotAt (codeSort n) () j₂) = z i₁ := by rw [s₂]; exact he.symm
    simp only [Pi.zero_apply, c₁, c₂, if_pos, mul_one] at e
    have h2 : χ z * χ z = 0 := by simpa using e.symm
    rwa [χidem] at h2
  -- and is `1` on them, by counting
  have tr : ∑ z, χ z = (Fintype.card (Numberings (F.single s) (codeSort n)) : ℂ) := by
    rw [card_numberings R fullG]
    have := Matrix.trace_mul_comm R.ι R.ιᴴ
    rw [R.iso, Matrix.trace_one, Fintype.card_fin] at this
    rw [← this]
    simp only [Matrix.trace, Matrix.diag, hχ, hp]
  have cardInj : Fintype.card (Numberings (F.single s) (codeSort n)) =
      (Finset.univ.filter fun t : (F.single s).Tup (codeSort n) => IsNumbering F s n t).card := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun x => ⟨fun i => (x.1 i).2, fun a b h => x.2.1 (Sigma.ext (Subsingleton.elim _ _)
          (heq_of_eq h))⟩
        invFun := fun t => ⟨fun i => ⟨(), t.1 i⟩, fun a b h => t.2 (eq_of_heq (Sigma.mk.inj h).2),
          fun _ => rfl⟩
        left_inv := fun x => Subtype.ext (funext fun i => Sigma.ext (Subsingleton.elim _ _) HEq.rfl)
        right_inv := fun t => rfl }
  have on : ∀ z : (F.single s).Tup (codeSort n), IsNumbering F s n z → χ z = 1 := by
    set S := Finset.univ.filter fun t : (F.single s).Tup (codeSort n) => χ t = 1
    set I := Finset.univ.filter fun t : (F.single s).Tup (codeSort n) => IsNumbering F s n t
    have hS : S ⊆ I := by
      intro t ht
      simp only [S, I, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      by_contra hn
      rw [off t hn] at ht
      exact zero_ne_one ht
    have sumS : ∑ z, χ z = (S.card : ℂ) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun z _ => ?_
      rcases χ01 z with h | h
      · rw [h, if_neg zero_ne_one]
      · rw [h, if_pos rfl]
    have hc : I.card ≤ S.card := by
      have := tr.symm.trans sumS
      rw [cardInj] at this
      exact le_of_eq (by exact_mod_cast this)
    have hSI := Finset.eq_of_subset_of_card_le hS hc
    intro z hz
    have : z ∈ S := hSI ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩ : z ∈ I)
    exact (Finset.mem_filter.mp this).2
  have hχeq : χ = fun t => if IsNumbering F s n t then 1 else 0 := by
    funext t
    by_cases h : IsNumbering F s n t
    · rw [if_pos h, on t h]
    · rw [if_neg h, off t h]
  refine ⟨hpd.trans (by rw [hχeq]), hprod, fun j a => ?_⟩
  rw [gam, hχeq]
  funext t
  by_cases h : IsNumbering F s n t
  · simp only [h, if_true, true_and, one_mul]
  · simp only [h, if_false, false_and, zero_mul]

end ListFormulas

end SymPlGH.Paper.StepsCommutativeCode
