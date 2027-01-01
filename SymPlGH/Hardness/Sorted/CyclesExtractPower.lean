module

public import SymPlGH.Hardness.Sorted.CyclesBoolean
public import SymPlGH.Hardness.Sorted.CyclesDuality

/-!
# Lemma 27.12 in original coordinates

Lemma 27.12: the network value is a scaled power of the Boolean value. Take a network with constraint tensors
`Qt c` whose Walsh transforms are normalized and admit the factorization
of Theorem 27.6. Put on every link `b` the tied frame edge with
Walsh eigenvalues `(1, s b)` on the bits of one group `g` and `(1, 0)` on
the other groups. Replace each constraint by a Boolean tensor `Bt c`
whose Walsh transform is the one-bit signature `φ_{c,g}`, and each link
by the Boolean tied edge with eigenvalues `(1, s b)`. Then the value of
the first network is, up to the power of two of the duality, the
`m_g`-th power of the value of the Boolean network
(`Net.origValue_group_pow`).

* `Net.groupParams`: the link parameters `s b` on the group `g`, zero on
  the others.
* `Net.eval_Z_bit`: the one-bit network polynomial of the Boolean
  tensors is the polynomial `bpoly` of the group.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH.Core MvPolynomial
open scoped Classical

variable {e : ℕ} {G : Type} {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]

/-- The single group of the Boolean cube. -/
def bitGroup : Fin 1 → Unit := fun _ => ()

namespace Net

variable {N : Net Lk Cn V}

/-- The parameters `s b` on the group `g` and zero on the other groups. -/
def groupParams (g : G) (s : Lk → ℂ) : Lk × G → ℂ := fun p => if p.2 = g then s p.1 else 0

/-- Boolean labellings of the links as sets of links. -/
def bitLabels : (Lk → Cube 1) ≃ Finset Lk where
  toFun η := Finset.univ.filter fun a => η a 0 = true
  invFun T a _ := decide (a ∈ T)
  left_inv η := by
    funext a i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    by_cases h : η a 0 = true <;> simp [h]
  right_inv T := by ext a; simp

/-- The one-bit labelling of a set of links is admissible exactly when every variable has even
    degree in it. -/
theorem varOK_bitLabels_symm_iff (T : Finset Lk) :
    N.VarOK (bitLabels.symm T) ↔ N.VarEven T := by
  unfold VarOK VarEven
  have hs : ∀ v, (∑ a, N.endCount v a * (if bitLabels.symm T a 0 then 1 else 0)) =
      ∑ a ∈ T, N.endCount v a := fun v => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun a => a ∉ T) fun a ha => by
      simp [bitLabels, (Finset.mem_filter.mp ha).2], add_zero]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp [bitLabels, ha]
  constructor
  · intro h v
    rw [← hs]
    exact h v 0
  · intro h v i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [hs]
    exact h v

/-- **The one-bit network**: with Boolean tensors whose Walsh transforms
are the one-bit signatures of `g`, the network polynomial of the Boolean
cube evaluates to the polynomial `bpoly` of the group. -/
theorem eval_Z_bit {group : Fin e → G} {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (F₁ : ∀ c, (oneNet (N.ar c)).Factorization group (fun _ => A c)) (g : Grp group)
    (Bt : Cn → Tensor 1)
    (hB : ∀ c (β : Fin (N.ar c) → Cube 1),
      walshL (List.ofFn β) (Bt c) = phi (F₁ c) g (Finset.univ.filter fun k => β k 0 = true))
    (s : Lk → ℂ) :
    eval (fun p : Lk × Unit => s p.1) (N.Z bitGroup (fun c β => walshL (List.ofFn β) (Bt c))) =
      eval (groupParams g.1 s) (bpoly F₁ g) := by
  rw [Z, map_sum, bpoly, map_sum]
  refine Fintype.sum_equiv bitLabels _ _ fun η => ?_
  rw [eval_monomial_deg, eval_monomial_eS]
  have hprod : (∏ b, ∏ i : Fin 1, (if η b i then s b else 1)) =
      ∏ a ∈ bitLabels η, groupParams g.1 s (a, g.1) := by
    simp only [Fin.prod_univ_one, groupParams, ite_true]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    rfl
  rw [hprod]
  congr 1
  have hη : η = bitLabels.symm (bitLabels η) := (bitLabels.symm_apply_apply η).symm
  unfold wt
  conv_lhs => rw [hη]
  rw [varOK_bitLabels_symm_iff]
  split_ifs with hv
  · unfold Phi
    refine Finset.prod_congr rfl fun c _ => ?_
    show walshL (List.ofFn _) (Bt c) = _
    rw [hB]
    congr 1
  · rfl

/-- The links with a variable source, counted. -/
abbrev dualCount (N : Net Lk Cn V) : ℕ :=
  Fintype.card V + (Finset.univ.filter fun b => (N.src b).isRight).card

/-- **The cube network at one group** (Lemma 27.12, first half). -/
theorem origValue_group {group : Fin e → G} (Qt : Cn → Tensor e)
    {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (hQ : ∀ c α, A c α = walshL (List.ofFn α) (Qt c))
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) (F : N.Factorization group A)
    (F₁ : ∀ c, (oneNet (N.ar c)).Factorization group (fun _ => A c))
    (g : Grp group) (s : Lk → ℂ) :
    N.origValue Qt (fun b => tiedEdge group (fun h t => if t then groupParams g.1 s (b, h) else 1)) =
      (2 : ℂ) ^ (e * N.dualCount) * eval (groupParams g.1 s) (bpoly F₁ g) ^ mult group g.1 := by
  rw [origValue_tiedEdge]
  have hAeq : (fun c α => walshL (List.ofFn α) (Qt c)) = A := by
    funext c α; exact (hQ c α).symm
  rw [hAeq, F.eval_Z_group hA F₁ g (fun a h hh => by simp [groupParams, hh])]

/-- **The Boolean network** (Lemma 27.12, second half). -/
theorem origValue_bit {group : Fin e → G} {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (F₁ : ∀ c, (oneNet (N.ar c)).Factorization group (fun _ => A c)) (g : Grp group)
    (Bt : Cn → Tensor 1)
    (hB : ∀ c (β : Fin (N.ar c) → Cube 1),
      walshL (List.ofFn β) (Bt c) = phi (F₁ c) g (Finset.univ.filter fun k => β k 0 = true))
    (s : Lk → ℂ) :
    N.origValue Bt (fun b => tiedEdge bitGroup (fun _ t => if t then s b else 1)) =
      (2 : ℂ) ^ N.dualCount * eval (groupParams g.1 s) (bpoly F₁ g) := by
  have h := N.origValue_tiedEdge bitGroup Bt (fun p => s p.1)
  rw [one_mul] at h
  rw [h, eval_Z_bit F₁ g Bt hB s]

/-- **(for Lemma 27.12).** The cube network at the parameters of one group
is the `m_g`-th power of the Boolean network, up to the powers of two of
the duality. -/
theorem origValue_group_pow {group : Fin e → G} (Qt : Cn → Tensor e)
    {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (hQ : ∀ c α, A c α = walshL (List.ofFn α) (Qt c))
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) (F : N.Factorization group A)
    (F₁ : ∀ c, (oneNet (N.ar c)).Factorization group (fun _ => A c))
    (g : Grp group) (Bt : Cn → Tensor 1)
    (hB : ∀ c (β : Fin (N.ar c) → Cube 1),
      walshL (List.ofFn β) (Bt c) = phi (F₁ c) g (Finset.univ.filter fun k => β k 0 = true))
    (s : Lk → ℂ) :
    (2 : ℂ) ^ (mult group g.1 * N.dualCount) *
        N.origValue Qt (fun b => tiedEdge group (fun h t => if t then groupParams g.1 s (b, h) else 1)) =
      (2 : ℂ) ^ (e * N.dualCount) *
        N.origValue Bt (fun b => tiedEdge bitGroup (fun _ t => if t then s b else 1)) ^ mult group g.1 := by
  rw [origValue_group Qt hQ hA F F₁ g s, origValue_bit F₁ g Bt hB s, mul_pow, ← pow_mul]
  ring

end Net

end SymPlGH.Hardness.Sorted.Cycles
