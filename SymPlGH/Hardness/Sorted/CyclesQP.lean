module

public import SymPlGH.Hardness.Sorted.CyclesSix
public import SymPlGH.Hardness.Sorted.CyclesSeven
public import SymPlGH.Hardness.Sorted.CyclesScalar
public import SymPlGH.Hardness.Sorted.CyclesFour

/-!
# See Lemma 27.13: `Q = P`

See Lemma 27.13. Let `A` be the Walsh transform of a
normalized member and `P = prodFn F₁` its product form
`⊗_g φ_g^{⊗ m_g}`. If every `φ_g` is a matchgate Lemma 27.12, the norms
agree (the gluing of `Q` with its conjugate mirror) and `A` and `P` have
the same pairing with every tied product of realizable one-bit
signatures (the gluing of `Q` with the conjugate mirror of a frame
drawing), then `A = P` (`eq_prodFn_of_pairings`): `conj P` is a tied
product of normalized matchgates, each a limit of realizable signatures
(`matchgate_mem_closure`), so `eq_of_norm_eq_of_pairing` applies.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.Bridge MvPolynomial
open scoped ComplexConjugate symmDiff

variable {e : ℕ} {G : Type} {group : Fin e → G} {n : ℕ}

/-- The legs carrying the bit `i`. -/
def legSet (α : Fin n → Cube e) (i : Fin e) : Finset (Fin n) :=
  Finset.univ.filter fun k => α k i = true

/-- The tied product of one-bit signatures, one per group. -/
def tiedProd (group : Fin e → G) (δ : Net.Grp group → Finset (Fin n) → ℂ) :
    (Fin n → Cube e) → ℂ :=
  fun α => ∏ i, δ (grpOf group i) (legSet α i)

/-- The conjugate of a matchgate signature is a matchgate signature. -/
theorem conj_matchgate {ψ : Finset (Fin n) → ℂ} (h : CaiFuMatchgateIdentities ψ) :
    CaiFuMatchgateIdentities fun S => conj (ψ S) := by
  intro a b
  have := congrArg conj (h a b)
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_zero] at this
  exact this

/-- Every root polynomial is one on the empty set. -/
theorem phi_empty {A : (Fin n → Cube e) → ℂ} (F₁ : (oneNet n).Factorization group (fun _ => A))
    (g : Net.Grp group) : phi F₁ g ∅ = 1 := by
  rw [phi, show eS g.1 (∅ : Finset (Fin n)) = 0 by simp [eS], ← constantCoeff_eq, F₁.one]

/-- The tied product is continuous in the signatures. -/
theorem continuous_tiedProd :
    Continuous fun δ : Net.Grp group → Finset (Fin n) → ℂ => tiedProd group δ := by
  unfold tiedProd
  fun_prop

/-- **For Lemma 27.14.** -/
theorem eq_prodFn_of_pairings {A : (Fin n → Cube e) → ℂ}
    (F₁ : (oneNet n).Factorization group (fun _ => A))
    (hmg : ∀ g, CaiFuMatchgateIdentities (phi F₁ g))
    (hnorm : ∑ α, A α * conj (A α) = ∑ α, prodFn F₁ α * conj (prodFn F₁ α))
    (hpair : ∀ δ : Net.Grp group → Finset (Fin n) → ℂ, (∀ g, Realizable (δ g)) →
      ∑ α, A α * tiedProd group δ α = ∑ α, prodFn F₁ α * tiedProd group δ α) :
    A = prodFn F₁ := by
  refine eq_of_norm_eq_of_pairing hnorm (D := {d | ∃ δ : Net.Grp group → Finset (Fin n) → ℂ,
    (∀ g, Realizable (δ g)) ∧ d = tiedProd group δ}) (fun d ⟨δ, hδ, hd⟩ => hd ▸ hpair δ hδ) ?_
  have hconj : (fun α => conj (prodFn F₁ α)) =
      tiedProd group fun g S => conj (phi F₁ g S) := by
    funext α
    simp [prodFn, tiedProd, legSet, map_prod]
  rw [hconj]
  have hmem : (fun g S => conj (phi F₁ g S)) ∈
      closure (Set.pi Set.univ fun _ : Net.Grp group => {G | Realizable G}) := by
    rw [closure_pi_set]
    intro g _
    exact matchgate_mem_closure_core (conj_matchgate (hmg g)) (by simp only; rw [phi_empty]; simp)
  refine map_mem_closure continuous_tiedProd hmem fun δ hδ => ?_
  exact ⟨δ, fun g => hδ g (Set.mem_univ g), rfl⟩

/-- The Walsh transform of a tensor on `n`-tuples of labels. -/
def walshFn (n : ℕ) (Q : Tensor e) : (Fin n → Cube e) → ℂ := fun α => walshL (List.ofFn α) Q

/-- The column set of a list of labels at a bit is the set of legs whose label has that bit. -/
theorem colSet_ofFn (α : Fin n → Cube e) (i : Fin e) : colSet n (List.ofFn α) i = legSet α i := by
  ext k
  simp [colSet, legSet, List.getD_eq_getElem?_getD]

/-- Matchgate product form of a Walsh transform equal to `prodFn`. -/
theorem prodMG_of_eq_prodFn {Q : Tensor e} (F₁ : (oneNet n).Factorization group
      (fun _ => walshFn n Q))
    (hmg : ∀ g, CaiFuMatchgateIdentities (phi F₁ g))
    (heq : walshFn n Q = prodFn F₁) :
    ProdMG group n fun as => walshL as Q := by
  classical
  let ψ : G → Finset (Fin n) → ℂ := fun g =>
    if h : ∃ i, group i = g then phi F₁ ⟨g, h⟩ else fun _ => 0
  refine ⟨1, ψ, fun g => ?_, fun as has => ?_⟩
  · by_cases h : ∃ i, group i = g
    · simp only [ψ, h, ↓reduceDIte]; exact hmg _
    · simp only [ψ, h, ↓reduceDIte]
      intro a b; simp
  · obtain ⟨α, rfl⟩ : ∃ α : Fin n → Cube e, as = List.ofFn α :=
      ⟨fun k => as.get (Fin.cast has.symm k), by
        apply List.ext_get
        · simp [has]
        · intro m h1 h2; simp⟩
    have h1 := congrFun heq α
    simp only [walshFn] at h1
    show walshL (List.ofFn α) Q = _
    rw [h1, one_mul, prodFn]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hg : ∃ j, group j = group i := ⟨i, rfl⟩
    simp only [ψ, hg, ↓reduceDIte, colSet_ofFn]
    rfl


/-- **The matchgate product form at normalized members from the network identities**
(Lemma 27.14): for each normalized member, a one-constraint
factorization with matchgate signatures, the norm identity and the
pairing identities with realizable test functions. -/
theorem normalizedProductForm_of (C : PlaneClass group)
    (h : ∀ Q ∈ C.mem n,
      (∀ as : List (Cube e), as.length = n → (∀ x ∈ as, IsConst group x) →
        (walshL as Q ≠ 0 ↔ listSum as = cube0)) →
      walshL (List.replicate n cube0) Q = 1 →
      ∃ F₁ : (oneNet n).Factorization group (fun _ => walshFn n Q),
        (∀ g, CaiFuMatchgateIdentities (phi F₁ g)) ∧
        (∑ α, walshFn n Q α * conj (walshFn n Q α) =
          ∑ α, prodFn F₁ α * conj (prodFn F₁ α)) ∧
        ∀ δ : Net.Grp group → Finset (Fin n) → ℂ, (∀ g, Realizable (δ g)) →
          ∑ α, walshFn n Q α * tiedProd group δ α =
            ∑ α, prodFn F₁ α * tiedProd group δ α) :
    NormalizedProductForm C n := by
  intro Q hQ hev hone
  obtain ⟨F₁, hmg, hnorm, hpair⟩ := h Q hQ hev hone
  exact prodMG_of_eq_prodFn F₁ hmg (eq_prodFn_of_pairings F₁ hmg hnorm hpair)

end SymPlGH.Hardness.Sorted.Cycles
