module

public import SymPlGH.Hardness.Sorted.PolynomialsNet

/-!
# (Lemma 27.12): the network polynomial as an original-coordinate value

See Lemma 27.9. The network polynomial `Net.Z` of
Lemma 27.9 is written in Walsh coordinates. Here it is identified,
up to a power of two, with the value of the network in the original
coordinates: every constraint `c` carries the tensor `Qt c`, every
variable is an equality, and every link carries a tied frame edge whose
Walsh eigenvalues are `(1, s(b, g))` on the bits of the group `g`.

* `Net.origValue`: the original-coordinate value of a network.
* `Net.origValue_tiedEdge`: the duality
  `origValue = 2^(e (|V| + #links with a variable source)) · Z(s)`,
  with the Walsh transforms of the `Qt c` at the constraints.

The proof expands each tied edge in characters, sums out the colours
of the variables (which forces the labels to sum to zero at every
variable, `Net.VarOK`), and sums out the colours of the links, which
turns each constraint into its Walsh transform; a link with a variable
source carries no colour of its own and contributes a free factor `2^e`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH.Core MvPolynomial
open scoped Classical

variable {e : ℕ} {G : Type} {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]

namespace Net

variable (N : Net Lk Cn V)

/-- The colour at the source end of a link: the link's own colour when
the source is a constraint, the variable's colour when it is a variable. -/
def linkEnd (σ : V → Cube e) (τ : Lk → Cube e) (b : Lk) : Cube e :=
  Sum.elim (fun _ => τ b) σ (N.src b)

/-- **The original-coordinate value** of a network: constraints read
the colours `τ` of their legs, every variable carries one colour `σ`
(an equality), and every link `b` carries the binary `T b` between its
source end and its target variable. -/
def origValue (Qt : Cn → Tensor e) (T : Lk → CubeMatrix e ℂ) : ℂ :=
  ∑ σ : V → Cube e, ∑ τ : Lk → Cube e,
    (∏ c, Qt c (List.ofFn (τ ∘ N.leg c))) * ∏ b, T b (N.linkEnd σ τ b) (σ (N.tgt b))

/-- The links whose source is a variable. -/
abbrev RightLinks := {b : Lk // (N.src b).isRight = true}

/-- Every link is a leg of a unique constraint or has a variable source. -/
def linkSplit : (Σ c, Fin (N.ar c)) ⊕ N.RightLinks → Lk :=
  Sum.elim (fun p => N.leg p.1 p.2) Subtype.val

/-- The link split is bijective. -/
theorem linkSplit_bijective : Function.Bijective N.linkSplit := by
  constructor
  · rintro (⟨c, k⟩ | ⟨b, hb⟩) (⟨c', k'⟩ | ⟨b', hb'⟩) h
    · simp only [linkSplit, Sum.elim_inl] at h
      have hc : c = c' := by
        have := congrArg N.src h
        rw [N.src_leg, N.src_leg] at this
        exact Sum.inl_injective this
      subst hc
      rw [N.leg_inj c h]
    · simp only [linkSplit, Sum.elim_inl, Sum.elim_inr] at h
      subst h
      rw [N.src_leg] at hb'
      simp at hb'
    · simp only [linkSplit, Sum.elim_inl, Sum.elim_inr] at h
      subst h
      rw [N.src_leg] at hb
      simp at hb
    · simp only [linkSplit, Sum.elim_inr] at h
      subst h
      rfl
  · intro b
    rcases hs : N.src b with c | v
    · obtain ⟨k, hk⟩ := N.leg_of_src b c hs
      exact ⟨.inl ⟨c, k⟩, hk⟩
    · exact ⟨.inr ⟨b, by simp [hs]⟩, rfl⟩

/-- The link set as legs of constraints plus the links with a variable source. -/
def linkEquiv : (Σ c, Fin (N.ar c)) ⊕ N.RightLinks ≃ Lk :=
  Equiv.ofBijective _ N.linkSplit_bijective

/-- The inverse link equivalence sends the link of a leg to that leg. -/
theorem linkEquiv_symm_leg (c : Cn) (k : Fin (N.ar c)) :
    N.linkEquiv.symm (N.leg c k) = .inl ⟨c, k⟩ :=
  N.linkEquiv.symm_apply_eq.mpr rfl

/-- Colourings of the links are colourings of the legs of every
constraint together with colourings of the links with a variable source. -/
def colourEquiv :
    ((c : Cn) → Fin (N.ar c) → Cube e) × (N.RightLinks → Cube e) ≃ (Lk → Cube e) where
  toFun XY b := Sum.elim (fun p => XY.1 p.1 p.2) XY.2 (N.linkEquiv.symm b)
  invFun τ := (fun c k => τ (N.leg c k), fun r => τ r.1)
  left_inv XY := by
    obtain ⟨X, Y⟩ := XY
    refine Prod.ext ?_ ?_
    · funext c k
      simp [linkEquiv_symm_leg]
    · funext r
      have : N.linkEquiv.symm r.1 = .inr r := N.linkEquiv.symm_apply_eq.mpr rfl
      simp [this]
  right_inv τ := by
    funext b
    have hb := N.linkEquiv.apply_symm_apply b
    rcases h : N.linkEquiv.symm b with ⟨c, k⟩ | r
    · rw [h] at hb
      change Sum.elim _ _ (N.linkEquiv.symm b) = τ b
      rw [h]
      exact congrArg τ hb
    · rw [h] at hb
      change Sum.elim _ _ (N.linkEquiv.symm b) = τ b
      rw [h]
      exact congrArg τ hb

/-- The colouring of the network reads at a leg the colour assigned to that leg. -/
theorem colourEquiv_leg (XY : ((c : Cn) → Fin (N.ar c) → Cube e) × (N.RightLinks → Cube e))
    (c : Cn) (k : Fin (N.ar c)) : N.colourEquiv XY (N.leg c k) = XY.1 c k := by
  simp [colourEquiv, linkEquiv_symm_leg]

/-- The number of right links is the number of links with a right source. -/
theorem card_rightLinks :
    Fintype.card N.RightLinks = (Finset.univ.filter fun b => (N.src b).isRight).card :=
  Fintype.card_subtype _

end Net

/-! ### Characters -/

/-- The sum of a character over the cube is `2 ^ e` for the trivial character and zero otherwise. -/
theorem sum_chr (c : Cube e) : ∑ x : Cube e, chr c x = if c = cube0 then (2 : ℂ) ^ e else 0 := by
  have := sum_chr_mul_chr c (cube0 : Cube e)
  simpa [chr_cube0] using this

/-- A product of powers of characters at one point is the character of
the parity of the weighted label count. -/
theorem prod_chr_pow {ι : Type} [Fintype ι] (a : ι → Cube e) (k : ι → ℕ) (x : Cube e) :
    ∏ b, chr (a b) x ^ k b =
      chr (fun i => decide (Odd (∑ b, k b * (if a b i then 1 else 0)))) x := by
  unfold chr booleanCharacter
  simp only [← Finset.prod_pow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hx : x i
  · simp only [hx, ↓reduceIte, decide_eq_true_eq]
    have hterm : ∀ b, (if a b i then (-1 : ℂ) else 1) ^ k b =
        (-1) ^ (k b * (if a b i then 1 else 0)) := fun b => by
      by_cases hb : a b i <;> simp [hb]
    rw [Finset.prod_congr rfl fun b _ => hterm b, Finset.prod_pow_eq_pow_sum]
    by_cases ho : Odd (∑ b, k b * (if a b i then 1 else 0))
    · simp only [ho, ↓reduceIte]
      exact ho.neg_one_pow
    · simp only [ho, ↓reduceIte]
      exact (Nat.not_odd_iff_even.mp ho).neg_one_pow
  · simp [hx]

namespace Net

variable (N : Net Lk Cn V)

/-- The parity label of `η` at a variable. -/
def varLabel (η : Lk → Cube e) (v : V) : Cube e :=
  fun i => decide (Odd (∑ a, N.endCount v a * (if η a i then 1 else 0)))

/-- A labelling is admissible exactly when every variable label vanishes. -/
theorem varOK_iff (η : Lk → Cube e) : N.VarOK η ↔ ∀ v, N.varLabel η v = cube0 := by
  constructor
  · intro h v
    funext i
    simp only [varLabel, cube0]
    exact decide_eq_false (Nat.not_odd_iff_even.mpr (h v i))
  · intro h v i
    have := congrFun (h v) i
    simp only [varLabel, cube0, decide_eq_false_iff_not] at this
    exact Nat.not_odd_iff_even.mp this

/-- The two ends of a link at the variables. -/
theorem prod_endCount_pow (σ : V → Cube e) (a : Cube e) (b : Lk) :
    ∏ v, chr a (σ v) ^ N.endCount v b =
      Sum.elim (fun _ => 1) (fun u => chr a (σ u)) (N.src b) * chr a (σ (N.tgt b)) := by
  simp only [endCount, pow_add, Finset.prod_mul_distrib]
  congr 1
  · rcases N.src b with c | u
    · simp
    · simp [pow_ite, Finset.prod_ite_eq]
  · simp [pow_ite]

/-- **The sum over the variable colours** forces the labels to sum to
zero at every variable. -/
theorem sum_var (η : Lk → Cube e) :
    ∑ σ : V → Cube e, ∏ b, Sum.elim (fun _ => 1) (fun u => chr (η b) (σ u)) (N.src b) *
        chr (η b) (σ (N.tgt b)) =
      if N.VarOK η then (2 : ℂ) ^ (e * Fintype.card V) else 0 := by
  have hprod : ∀ σ : V → Cube e, ∏ b, Sum.elim (fun _ => 1) (fun u => chr (η b) (σ u)) (N.src b) *
      chr (η b) (σ (N.tgt b)) = ∏ v, chr (N.varLabel η v) (σ v) := fun σ => by
    simp only [← N.prod_endCount_pow]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun v _ => prod_chr_pow _ _ _
  simp only [hprod]
  rw [← Fintype.prod_sum (κ := fun _ : V => Cube e) (fun v x => chr (N.varLabel η v) x)]
  simp only [sum_chr]
  rw [N.varOK_iff]
  by_cases h : ∀ v, N.varLabel η v = cube0
  · simp [h, pow_mul]
  · simp only [h, ↓reduceIte]
    push Not at h
    obtain ⟨v, hv⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

/-- The constraint-source ends of the links, as a product over the legs. -/
theorem prod_linkEnd (η τ : Lk → Cube e) :
    ∏ b, Sum.elim (fun _ => chr (η b) (τ b)) (fun _ => 1) (N.src b) =
      ∏ c, ∏ k, chr (η (N.leg c k)) (τ (N.leg c k)) := by
  rw [← N.linkEquiv.prod_comp, Fintype.prod_sum_type, Fintype.prod_sigma]
  have hr : ∏ r : N.RightLinks, Sum.elim (fun _ => chr (η (N.linkEquiv (.inr r)))
      (τ (N.linkEquiv (.inr r)))) (fun _ => (1 : ℂ)) (N.src (N.linkEquiv (.inr r))) = 1 := by
    refine Finset.prod_eq_one fun r _ => ?_
    obtain ⟨b, hb⟩ := r
    change Sum.elim _ _ (N.src b) = 1
    rcases hs : N.src b with c | u
    · simp [hs] at hb
    · rfl
  rw [hr, mul_one]
  refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun k _ => ?_
  change Sum.elim _ _ (N.src (N.leg c k)) = _
  rw [N.src_leg]
  rfl

/-- **The sum over the link colours** turns every constraint into its
Walsh transform at the labels of its legs. -/
theorem sum_link (Qt : Cn → Tensor e) (η : Lk → Cube e) :
    ∑ τ : Lk → Cube e, (∏ c, Qt c (List.ofFn (τ ∘ N.leg c))) *
        ∏ c, ∏ k, chr (η (N.leg c k)) (τ (N.leg c k)) =
      (2 : ℂ) ^ (e * (Finset.univ.filter fun b => (N.src b).isRight).card) *
        ∏ c, walshL (List.ofFn (η ∘ N.leg c)) (Qt c) := by
  rw [← N.colourEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [N.colourEquiv_leg]
  have hcomp : ∀ (X : (c : Cn) → Fin (N.ar c) → Cube e) (Y : N.RightLinks → Cube e) (c : Cn),
      ((N.colourEquiv (X, Y)) ∘ N.leg c) = X c := fun X Y c => by
    funext k
    exact N.colourEquiv_leg (X, Y) c k
  simp only [hcomp, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, N.card_rightLinks, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | (refine congrArg (fun t => t * _) ?_; rfl) | congr 1
  · push_cast
    rw [pow_mul]
  · simp only [walshL_ofFn, walsh]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [← Finset.prod_mul_distrib]
    rfl

/-- **Walsh duality for networks** (Lemma 27.9): with a tied edge
of Walsh eigenvalues `(1, s(b, g))` on every link `b`, the
original-coordinate value of the network is a power of two times the
network polynomial of the Walsh transforms, evaluated at `s`. -/
theorem origValue_tiedEdge (group : Fin e → G) (Qt : Cn → Tensor e) (s : Lk × G → ℂ) :
    N.origValue Qt (fun b => tiedEdge group (fun h t => if t then s (b, h) else 1)) =
      (2 : ℂ) ^ (e * (Fintype.card V + (Finset.univ.filter fun b => (N.src b).isRight).card)) *
        MvPolynomial.eval s (N.Z group (fun c α => walshL (List.ofFn α) (Qt c))) := by
  set tw : Lk → Cube e → ℂ := fun b a =>
    tiedWeight group (fun h t => if t then s (b, h) else 1) a with htw
  -- expand the tied edges in characters
  have hend : ∀ (σ : V → Cube e) (τ : Lk → Cube e) (b : Lk) (a : Cube e),
      booleanCharacter a (N.linkEnd σ τ b) * booleanCharacter a (σ (N.tgt b)) =
        Sum.elim (fun _ => chr a (τ b)) (fun _ => 1) (N.src b) *
          (Sum.elim (fun _ => 1) (fun u => chr a (σ u)) (N.src b) * chr a (σ (N.tgt b))) := by
    intro σ τ b a
    unfold linkEnd
    rcases N.src b with c | u <;> simp [chr]
  have hexp : ∀ (σ : V → Cube e) (τ : Lk → Cube e),
      (∏ c, Qt c (List.ofFn (τ ∘ N.leg c))) *
          ∏ b, tiedEdge group (fun h t => if t then s (b, h) else 1) (N.linkEnd σ τ b)
            (σ (N.tgt b)) =
        ∑ η : Lk → Cube e, (∏ b, tw b (η b)) *
          (((∏ c, Qt c (List.ofFn (τ ∘ N.leg c))) *
              ∏ c, ∏ k, chr (η (N.leg c k)) (τ (N.leg c k))) *
            ∏ b, (Sum.elim (fun _ => 1) (fun u => chr (η b) (σ u)) (N.src b) *
              chr (η b) (σ (N.tgt b)))) := by
    intro σ τ
    simp only [tiedEdge, Matrix.of_apply, hend]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [← N.prod_linkEnd η τ]
    simp only [Finset.prod_mul_distrib, htw]
    ring
  rw [origValue]
  simp only [hexp]
  rw [sum_comm3]
  have hη : ∀ η : Lk → Cube e,
      ∑ σ : V → Cube e, ∑ τ : Lk → Cube e, (∏ b, tw b (η b)) *
          (((∏ c, Qt c (List.ofFn (τ ∘ N.leg c))) *
              ∏ c, ∏ k, chr (η (N.leg c k)) (τ (N.leg c k))) *
            ∏ b, (Sum.elim (fun _ => 1) (fun u => chr (η b) (σ u)) (N.src b) *
              chr (η b) (σ (N.tgt b)))) =
        (2 : ℂ) ^ (e * (Fintype.card V + (Finset.univ.filter fun b => (N.src b).isRight).card)) *
          (N.wt (fun c α => walshL (List.ofFn α) (Qt c)) η * ∏ b, tw b (η b)) := by
    intro η
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [N.sum_var η, N.sum_link Qt η, wt]
    by_cases h : N.VarOK η
    · simp only [h, ↓reduceIte, mul_add, pow_add]
      ring
    · simp [h]
  refine (Finset.sum_congr rfl fun η _ => hη η).trans ?_
  rw [← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [Z, map_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [eval_monomial_deg]
  rfl

end Net

end SymPlGH.Hardness.Sorted.Cycles
