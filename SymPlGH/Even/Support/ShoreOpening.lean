module

public import SymPlGH.Even.Support.Assoc

/-!
# The opening of the currents of one shore and the bound on opened words

See Theorem 42.2: the left atom action `λ_X(a)x=P_a x` gives the decomposition
`F(X)=⊕_{i=1}^r X_i`, and the right action `ρ_X(x⊗e_a)=xP_a` gives the same projections after passage.
Every opened word of bank currents is a summand of a finite sum of opened words of length at most `r`, by induction
on length: above `r` each factor splits into its copies, and in each summand two equal indices
`i` embed the summand into a word shorter by one. The normalized unit embeds any
unopened word `w` into `F(w)`, so all current words on this shore are dominated by
`B_s = ⊕_{j=0}^r K (⊕_{M∈𝓑_s} M)^j`.

`ShoreOpening M` collects, for the currents `M b` of one shore: the frame `K` with its normalized unit, the
copy projections `theta w a i` of the factor `a` of the opened word `K w` (commuting, orthogonal in `i`,
resolving the identity), and for two factors `a < b` with the same copy `i` a native map into the opened
word of a word shorter by one, isometric on the matching copies (the transports of Section 14 moving the first
factor next to the second, then the product of Section 14).

* `ShoreOpening.dominated_step`: above `r` an opened word is dominated by the opened words shorter by one
  (pigeonhole on the copy tuples);
* `ShoreOpening.dominated_opened`: every opened word is dominated by the opened words of length `≤ r`;
* `ShoreOpening.dominated`: every word of currents is dominated by the opened words of length `≤ r`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted Matrix NativeObject
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- **The opening of the currents of one shore** (Theorem 42.2): the frame `K` with its normalized unit,
the copy projections of the opened words and the shortening at two equal copies. -/
structure ShoreOpening {β : Type} (M : β → NativeObject R) where
  K : NativeObject R
  r : ℕ
  unit : Matrix K.X (unitObj R).X ℂ
  unit_mem : unit ∈ (unitObj R).Hom K
  unit_iso : unitᴴ * unit = 1
  theta : (w : List β) → Fin w.length → Fin r → Matrix (K.tensor (wordObj M w)).X (K.tensor (wordObj M w)).X ℂ
  theta_mem : ∀ w a i, theta w a i ∈ (K.tensor (wordObj M w)).Hom (K.tensor (wordObj M w))
  theta_herm : ∀ w a i, (theta w a i)ᴴ = theta w a i
  theta_mul : ∀ w a i j, theta w a i * theta w a j = if i = j then theta w a i else 0
  theta_comm : ∀ w a b i j, theta w a i * theta w b j = theta w b j * theta w a i
  theta_sum : ∀ w a, ∑ i, theta w a i = 1
  shorten : ∀ (w : List β) (a b : Fin w.length), a < b → ∀ i, ∃ (w' : List β)
    (V : Matrix (K.tensor (wordObj M w')).X (K.tensor (wordObj M w)).X ℂ), w'.length + 1 = w.length ∧
    V ∈ (K.tensor (wordObj M w)).Hom (K.tensor (wordObj M w')) ∧
    Vᴴ * V * (theta w a i * theta w b i) = theta w a i * theta w b i

namespace ShoreOpening

variable {β : Type} {M : β → NativeObject R} (O : ShoreOpening M)

/-- **Above `r` an opened word is dominated by the opened words shorter by one** (Theorem 42.2: above `r`
each factor splits into its copies, and each summand has two equal indices `i`). -/
theorem dominated_step (w : List β) (hw : O.r < w.length) :
    Dominated (O.K.tensor (wordObj M w)) (fun v : {v : List β // v.length + 1 = w.length} => O.K.tensor (wordObj M v.1)) := by
  classical
  set Y := O.K.tensor (wordObj M w) with hY
  set k := w.length with hk
  let S : Set (Matrix Y.X Y.X ℂ) := Set.range (fun p : Fin k × Fin O.r => O.theta w p.1 p.2)
  have hcomm : S.Pairwise Commute := by
    rintro _ ⟨⟨a, i⟩, rfl⟩ _ ⟨⟨b, j⟩, rfl⟩ _
    exact O.theta_comm w a b i j
  have : IsMulCommutative (Algebra.adjoin ℂ S) := Algebra.isMulCommutative_adjoin ℂ hcomm
  let _ : CommRing (Algebra.adjoin ℂ S) :=
    { (inferInstance : Ring (Algebra.adjoin ℂ S)) with mul_comm := mul_comm' }
  let θ : Fin k → Fin O.r → Algebra.adjoin ℂ S :=
    fun a i => ⟨O.theta w a i, Algebra.subset_adjoin ⟨(a, i), rfl⟩⟩
  have hθval : ∀ a i, (θ a i : Matrix Y.X Y.X ℂ) = O.theta w a i := fun _ _ => rfl
  have hval_mul : ∀ x y : Algebra.adjoin ℂ S, ((x * y : Algebra.adjoin ℂ S) : Matrix Y.X Y.X ℂ) =
      (x : Matrix Y.X Y.X ℂ) * (y : Matrix Y.X Y.X ℂ) := fun _ _ => rfl
  have hval_one : ((1 : Algebra.adjoin ℂ S) : Matrix Y.X Y.X ℂ) = 1 := rfl
  have hval_sum : ∀ {γ : Type} (s : Finset γ) (f : γ → Algebra.adjoin ℂ S),
      ((∑ x ∈ s, f x : Algebra.adjoin ℂ S) : Matrix Y.X Y.X ℂ) = ∑ x ∈ s, (f x : Matrix Y.X Y.X ℂ) := by
    intro γ s f
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]; rfl
  let Θ : (Fin k → Fin O.r) → Algebra.adjoin ℂ S := fun t => ∏ a, θ a (t a)
  -- the products of the copy projections resolve the identity
  have hsumθ : ∀ a, ∑ i, θ a i = 1 := by
    intro a
    apply Subtype.ext
    rw [hval_sum, hval_one]
    exact O.theta_sum w a
  have hsumΘ : ∑ t, Θ t = 1 := by
    simp only [Θ]
    rw [← Fintype.prod_sum]
    simp only [hsumθ, Finset.prod_const_one]
  -- each is a projection
  have hidemθ : ∀ a i, θ a i * θ a i = θ a i := by
    intro a i
    apply Subtype.ext
    rw [hval_mul, hθval, O.theta_mul]
    simp
  have hidemΘ : ∀ t, Θ t * Θ t = Θ t := by
    intro t
    simp only [Θ]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => hidemθ a (t a)
  have hhermΘ : ∀ t, ((Θ t : Algebra.adjoin ℂ S) : Matrix Y.X Y.X ℂ)ᴴ = (Θ t : Matrix Y.X Y.X ℂ) := by
    intro t
    refine Finset.prod_induction (fun a => θ a (t a))
      (fun x : Algebra.adjoin ℂ S => ((x : Matrix Y.X Y.X ℂ))ᴴ = (x : Matrix Y.X Y.X ℂ)) ?_ ?_ ?_
    · intro x y hx hy
      rw [hval_mul, conjTranspose_mul, hx, hy, ← hval_mul, mul_comm, hval_mul]
    · rw [hval_one, conjTranspose_one]
    · intro a _
      rw [hθval]
      exact O.theta_herm w a (t a)
  have hmemΘ : ∀ t, ((Θ t : Algebra.adjoin ℂ S) : Matrix Y.X Y.X ℂ) ∈ Y.Hom Y := by
    intro t
    have hle : Algebra.adjoin ℂ S ≤ Y.endAlgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨⟨a, i⟩, rfl⟩
      exact O.theta_mem w a i
    exact hle (Θ t).2
  -- every tuple of copies has two equal entries
  have hpig : ∀ t : Fin k → Fin O.r, ∃ a b : Fin k, a < b ∧ t a = t b := by
    intro t
    have hni : ¬ Function.Injective t := by
      intro hinj
      have := Fintype.card_le_of_injective t hinj
      simp only [Fintype.card_fin] at this
      omega
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨a, b, hab, hne⟩ := hni
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, hab⟩
    · exact ⟨b, a, h, hab.symm⟩
  choose pa pb hpab heq using hpig
  have hshort := fun t => O.shorten w (pa t) (pb t) (hpab t) (t (pa t))
  choose w' V hlen hV h_vv using hshort
  -- the product of a tuple splits off its two equal factors
  have hsplit : ∀ t, ∃ rest : Algebra.adjoin ℂ S, Θ t = θ (pa t) (t (pa t)) * θ (pb t) (t (pb t)) * rest := by
    intro t
    refine ⟨∏ a ∈ (Finset.univ.erase (pa t)).erase (pb t), θ a (t a), ?_⟩
    have hb : pb t ∈ Finset.univ.erase (pa t) := Finset.mem_erase.mpr ⟨(hpab t).ne', Finset.mem_univ _⟩
    simp only [Θ]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (pa t)),
      ← Finset.mul_prod_erase _ _ hb, mul_assoc]
  have hVΘ : ∀ t, (V t)ᴴ * V t * (Θ t : Matrix Y.X Y.X ℂ) = Θ t := by
    intro t
    obtain ⟨rest, hrest⟩ := hsplit t
    rw [hrest, hval_mul, hval_mul, hθval, hθval, ← heq t, ← Matrix.mul_assoc, h_vv t]
  refine ⟨Fin k → Fin O.r, inferInstance, fun t => ⟨w' t, hlen t⟩, fun t => V t * (Θ t : Matrix Y.X Y.X ℂ),
    fun t => comp_mem (hmemΘ t) (hV t), ?_⟩
  calc ∑ t, (V t * (Θ t : Matrix Y.X Y.X ℂ))ᴴ * (V t * (Θ t : Matrix Y.X Y.X ℂ))
      = ∑ t, (Θ t : Matrix Y.X Y.X ℂ) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [conjTranspose_mul, hhermΘ t, Matrix.mul_assoc, ← Matrix.mul_assoc (V t)ᴴ, hVΘ t,
          ← hval_mul, hidemΘ t]
    _ = 1 := by
        rw [← hval_sum, hsumΘ, hval_one]

/-- **Every opened word is dominated by the opened words of length at most `r`** (Theorem 42.2,
induction on length). -/
theorem dominated_opened (w : List β) :
    Dominated (O.K.tensor (wordObj M w)) (fun v : {v : List β // v.length ≤ O.r} => O.K.tensor (wordObj M v.1)) := by
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hw : w.length ≤ O.r
    · exact Dominated.single ⟨w, hw⟩ rfl
    · refine (O.dominated_step w (by omega)).trans fun v => ?_
      exact ih v.1.length (by have := v.2; omega) v.1 rfl

/-- **Every word of currents of the shore is dominated by the opened words of length at most `r`** (Theorem
42.2: the normalized unit embeds any unopened word `w` into `F(w)`, so all current words on this shore
are dominated by `B_s`). -/
theorem dominated (w : List β) :
    Dominated (wordObj M w) (fun v : {v : List β // v.length ≤ O.r} => O.K.tensor (wordObj M v.1)) := by
  refine (Dominated.of_isometry (B := fun _ : Unit => O.K.tensor (wordObj M w)) ()
    ((O.unit ⊗ₖ (1 : Matrix (wordObj M w).X (wordObj M w).X ℂ)) * lunit (wordObj M w))
    (comp_mem (lunit_mem (wordObj M w)) (tensor_mem O.unit_mem (wordObj M w).one_mem)) ?_).trans
    fun _ => O.dominated_opened w
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (O.unit ⊗ₖ _)ᴴ, conjTranspose_kronecker,
    conjTranspose_one, ← Matrix.mul_kronecker_mul, O.unit_iso, Matrix.one_mul, Matrix.one_kronecker_one,
    Matrix.one_mul, lunit_iso]

end ShoreOpening

end SymPlGH.Even.Support
