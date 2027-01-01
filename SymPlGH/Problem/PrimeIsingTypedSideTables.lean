module

public import SymPlGH.Problem.TypedPendantInterpolation
public import SymPlGH.Problem.PrimeIsingPendant
public import SymPlGH.Problem.TwoSorted.TwoSortedBlock

/-!
# Typed Laurent side tables from prime pendants

The positive prime shadow is a cross interaction on the original
shores. Its two pendant tables read the corresponding amplitude
exponents on the declared shore and vanish on the opposite shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open SymPlGH.TypedPendant
open PlanarHom.Complexity
open PlanarHom.PrescribedDomains
open PlanarHom.FixedRealRootRestrictions
open PlanarHom.ProductCompatibility
open SymPlGH.Core

/-- Use the original two colour shores as the intrinsic domains. -/
abbrev crossDomains (l r : ℕ) : Fin 2 → Set (Fin (l + r)) :=
  Bipartite.domains colourSide

/-- Extend a left unary by zero on the right shore. -/
def leftShoreTable {K : Type} [Zero K] {l r : ℕ} (a : Fin l → K) :
    Fin (l + r) → K :=
  Fin.addCases a (fun _ : Fin r => 0)

/-- Extend a right unary by zero on the left shore. -/
def rightShoreTable {K : Type} [Zero K] {l r : ℕ} (b : Fin r → K) :
    Fin (l + r) → K :=
  Fin.addCases (fun _ : Fin l => 0) b

private theorem unaryTable_eq_sum_shores {K : Type} [CommSemiring K] {l r b : ℕ}
    (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) K)
    (selected : Fin b) (tag : Fin 2) (c : Fin (l + r)) :
    unaryTable M (crossDomains l r) selected tag c =
      (∑ a : Fin l, M selected c (Fin.castAdd r a) *
        indicator (crossDomains l r tag) (Fin.castAdd r a)) +
      ∑ b : Fin r, M selected c (Fin.natAdd l b) *
        indicator (crossDomains l r tag) (Fin.natAdd l b) := by
  classical
  let f (y : Fin (l + r)) := M selected c y * indicator (crossDomains l r tag) y
  change ∑ y, f y = _
  rw [Fintype.sum_equiv finSumFinEquiv.symm f (f ∘ finSumFinEquiv) (by simp),
    Fintype.sum_sum_type]
  rfl

/-- A typed leaf on the right supplies the row sum with support on the left. -/
theorem typedLeftPendant_value {K : Type} [CommSemiring K] {l r b : ℕ}
    (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) K)
    (selected : Fin b) (N : Fin l → Fin r → K)
    (hM : M selected = symmetricBlock N) :
    unaryTable M (crossDomains l r) selected 1 =
      leftShoreTable (fun a => ∑ b : Fin r, N a b) := by
  classical
  funext c
  rw [unaryTable_eq_sum_shores, hM]
  refine Fin.addCases ?_ ?_ c
  · intro a
    simp [crossDomains, Bipartite.domains, indicator, leftShoreTable]
  · intro b
    simp [crossDomains, Bipartite.domains, indicator, leftShoreTable]

/-- A typed leaf on the left supplies the column sum with support on the right. -/
theorem typedRightPendant_value {K : Type} [CommSemiring K] {l r b : ℕ}
    (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) K)
    (selected : Fin b) (N : Fin l → Fin r → K)
    (hM : M selected = symmetricBlock N) :
    unaryTable M (crossDomains l r) selected 0 =
      rightShoreTable (fun b => ∑ a : Fin l, N a b) := by
  classical
  funext c
  rw [unaryTable_eq_sum_shores, hM]
  refine Fin.addCases ?_ ?_ c
  · intro a
    simp [crossDomains, Bipartite.domains, indicator, rightShoreTable]
  · intro b
    simp [crossDomains, Bipartite.domains, indicator, rightShoreTable]

private theorem hasProductMaps_onSupport {I A K : Type} [Field K]
    (f g : A → K) (F G : I → K) (read : I → A)
    (hsupport : ∀ i, F i ≠ 0 → F i = f (read i) ∧ G i = g (read i))
    (h : HasProductMaps f g) : HasProductMaps F G := by
  have compat := (compatible_of_hasProductMaps f g h).comp read
  apply hasProductMaps_of_compatible
  intro xs ys hlen hxs hys hprod
  have agreeF (word : List I) (hn : ∀ i ∈ word, F i ≠ 0) :
      word.map F = word.map (f ∘ read) :=
    List.map_congr_left (fun i hi => (hsupport i (hn i hi)).1)
  have agreeG (word : List I) (hn : ∀ i ∈ word, F i ≠ 0) :
      word.map G = word.map (g ∘ read) :=
    List.map_congr_left (fun i hi => (hsupport i (hn i hi)).2)
  rw [agreeG xs hxs, agreeG ys hys]
  apply compat xs ys hlen
  · intro i hi
    change f (read i) ≠ 0
    rw [← (hsupport i (hxs i hi)).1]
    exact hxs i hi
  · intro i hi
    change f (read i) ≠ 0
    rw [← (hsupport i (hys i hi)).1]
    exact hys i hi
  · rwa [← agreeF xs hxs, ← agreeF ys hys]

private theorem leftShoreTable_hasProductMaps {K : Type} [Field K] {l r : ℕ}
    [Nonempty (Fin l)] (a a' : Fin l → K) (h : HasProductMaps a a') :
    HasProductMaps (leftShoreTable (r := r) a) (leftShoreTable a') := by
  let read : Fin (l + r) → Fin l := Fin.addCases id (fun _ : Fin r => Classical.choice inferInstance)
  apply hasProductMaps_onSupport a a' _ _ read _ h
  intro i
  refine Fin.addCases ?_ ?_ i <;> intro c
  · simp [leftShoreTable, read]
  · simp [leftShoreTable]

private theorem rightShoreTable_hasProductMaps {K : Type} [Field K] {l r : ℕ}
    [Nonempty (Fin r)] (a a' : Fin r → K) (h : HasProductMaps a a') :
    HasProductMaps (rightShoreTable (l := l) a) (rightShoreTable a') := by
  let read : Fin (l + r) → Fin r := Fin.addCases
    (fun _ : Fin l => Classical.choice inferInstance) id
  apply hasProductMaps_onSupport a a' _ _ read _ h
  intro i
  refine Fin.addCases ?_ ?_ i <;> intro c
  · simp [rightShoreTable]
  · simp [rightShoreTable, read]

private theorem sum_primeValues_ne_zero {I J K : Type} [Fintype I] [Nonempty I]
    [Fintype J] [Field K] [CharZero K] (v : I → J → Multiplicative ℤ) :
    (∑ i : I, (finitePrimeCharacterInField (F := K) J (v i) : Kˣ).val) ≠ 0 := by
  change (∑ i : I, ((finiteRationalPrimeCharacter J (v i) : ℚˣ).val : K)) ≠ 0
  rw [← Rat.cast_sum, Rat.cast_ne_zero]
  exact (Finset.sum_pos (fun i _ => finiteRationalPrimeCharacter_pos J (v i))
    Finset.univ_nonempty).ne'

/-- An Ising chart in prime exponents supplies both typed pendants,
with the correct zero sets and all Laurent product relations. -/
theorem typedPrimeIsingPendants_productMaps
    {J K : Type} [Fintype J] [Field K] [CharZero K]
    {l r k₁ k₂ d b : ℕ} [Nonempty (Fin l)] [Nonempty (Fin r)]
    (embedding : K →+* ℂ)
    (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) K)
    (selected : Fin b) (N : Fin l → Fin r → K) (hM : M selected = symmetricBlock N)
    (eL : Fin l ≃ Fin k₁ × PlanarHom.Boolean.Cube d)
    (eR : Fin r ≃ Fin k₂ × PlanarHom.Boolean.Cube d)
    (α : Fin k₁ → J → Multiplicative ℤ) (δ : Fin k₂ → J → Multiplicative ℤ)
    (β : Fin d → J → Multiplicative ℤ)
    (hN : let p (v : J → Multiplicative ℤ) :=
       (finitePrimeCharacterInField (F := K) J v : Kˣ).val
      ∀ x y, N x y = p (α (eL x).1) * p (δ (eR y).1) *
        ∏ j : Fin d, if (eL x).2 j = (eR y).2 j then 1 else p (β j))
    (z : J → Kˣ) :
    let A := leftShoreTable (r := r)
      (fun x => ∏ j : J, (z j : K) ^ (α (eL x).1 j).toAdd)
    let B := rightShoreTable (l := l)
      (fun y => ∏ j : J, (z j : K) ^ (δ (eR y).1 j).toAdd)
    let sL := unaryTable M (crossDomains l r) selected 1
    let sR := unaryTable M (crossDomains l r) selected 0
    (∀ c, sL c = 0 → A c = 0) ∧ HasProductMaps sL A ∧
      (∀ c, sR c = 0 → B c = 0) ∧ HasProductMaps sR B := by
  classical
  dsimp only
  rw [typedLeftPendant_value M selected N hM, typedRightPendant_value M selected N hM]
  let : Nonempty (Fin k₁) := ⟨(eL (Classical.choice inferInstance)).1⟩
  let : Nonempty (Fin k₂) := ⟨(eR (Classical.choice inferInstance)).1⟩
  obtain ⟨hL, hR⟩ := primeIsingPendant_hasProductMaps embedding N eL eR α δ β hN z
  let exponent (x : Fin l) (y : Fin r) := α (eL x).1 * δ (eR y).1 *
    ∏ j : Fin d, if (eL x).2 j = (eR y).2 j then 1 else β j
  have hval (x : Fin l) (y : Fin r) :
      N x y = (finitePrimeCharacterInField (F := K) J (exponent x y) : Kˣ).val := by
    let χ := (Units.coeHom K).comp (finitePrimeCharacterInField (F := K) J)
    rw [hN x y]
    change χ (α (eL x).1) * χ (δ (eR y).1) *
        (∏ j : Fin d, if (eL x).2 j = (eR y).2 j then 1 else χ (β j)) =
      χ (exponent x y)
    simp only [exponent, map_mul, map_prod, apply_ite, map_one]
  refine ⟨?_, leftShoreTable_hasProductMaps _ _ hL, ?_,
    rightShoreTable_hasProductMaps _ _ hR⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro c hc
      have nz := sum_primeValues_ne_zero (K := K) (exponent c)
      simp only [leftShoreTable, Fin.addCases_left, hval] at hc
      exact (nz hc).elim
    · intro c _
      simp [leftShoreTable]
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro c _
      simp [rightShoreTable]
    · intro c hc
      have nz := sum_primeValues_ne_zero (K := K) (fun x => exponent x c)
      simp only [rightShoreTable, Fin.addCases_right, hval] at hc
      exact (nz hc).elim

end SymPlGH.TwoSorted
