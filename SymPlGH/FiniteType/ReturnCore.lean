module

public import SymPlGH.FiniteType.Return

@[expose] public section

attribute [local simp] Function.swap

/-!
# A return from a witness, at the array level

Theorem 26.7, mode independent. Let `Ex` be a set of tables
over a number field `K` such that

* every table of `Ex` passes the unary tests on its rows and columns,
  for all entrywise powers (`RowColTest`, Theorem 26.1 for the tables at
  hand);
* `Ex` is closed under `t ↦ t tᵗ` and `t ↦ t ∘ t̄` up to complex scalars
  (`GramClosed`, `SchurClosed`).

Then at every cap of a comparison whose readings are realized by `Ex`
the unary tests of Lemma 26.4 pass (`s46Unaries_of_realized`), and a pump
at such a cap is an actual return of `Ex` (`actualReturn_of_pumpAt`).
If the word tensors of some length have infinitely many rays, the pump
alternative `finite_rays_or_pump` yields such a cap
(`actualReturn_of_infinite`); with an encoding by word tensors the same
follows from infinitely many rays at any boundary
(`actualReturn_of_encoding`).
-/

noncomputable section

namespace SymPlGH.FiniteType

open SymPlGH
open scoped ComplexConjugate BigOperators Matrix

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K] (ι : K →+* ℂ)
  (Ex : Set (Matrix C C K))

/-- The unary tests on rows and columns of all entrywise powers. -/
def RowColTest : Prop :=
  ∀ t ∈ Ex, ∀ k, 0 < k → HasTorsionRatios (fun x => ∑ y, t x y ^ k) ∧
    HasTorsionRatios (fun y => ∑ x, t x y ^ k)

/-- Closure under `t ↦ t tᵗ` up to a complex scalar. -/
def GramClosed : Prop :=
  ∀ t ∈ Ex, RealizedBy ι Ex (Matrix.of fun x y => ι (∑ z, t x z * t y z))

/-- Closure under `t ↦ t ∘ t̄` up to a complex scalar. -/
def SchurClosed : Prop :=
  ∀ t ∈ Ex, RealizedBy ι Ex (Matrix.of fun x y => (Complex.normSq (ι (t x y)) : ℂ))

omit [Fintype C] [DecidableEq C] in
/-- Scaling a torsion-ratio table keeps the torsion ratios. -/
theorem hasTorsionRatios_smul_map {I : Type*} {g : I → K} (hg : HasTorsionRatios g) (c : ℂ) :
    HasTorsionRatios (fun x => c * ι (g x)) := by
  intro i j hi hj
  simp only at hi hj ⊢
  have hc : c ≠ 0 := left_ne_zero_of_mul hi
  have hgi : g i ≠ 0 := fun e => hi (by rw [e, map_zero, mul_zero])
  have hgj : g j ≠ 0 := fun e => hj (by rw [e, map_zero, mul_zero])
  have e : c * ι (g i) / (c * ι (g j)) = ι (g i / g j) := by
    rw [map_div₀]
    have : ι (g j) ≠ 0 := (map_ne_zero ι).mpr hgj
    field_simp
  obtain ⟨n, hn, hp⟩ := (hg i j hgi hgj).exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [e, ← map_pow, hp, map_one]

omit [DecidableEq C] in
/-- The unary sums of a realized reading. -/
theorem realized_sums {T : Matrix C C ℂ} (hU : RowColTest Ex) (hT : RealizedBy ι Ex T) (k : ℕ)
    (hk : 0 < k) :
    HasTorsionRatios (fun x => ∑ y, T x y ^ k) ∧ HasTorsionRatios (fun y => ∑ x, T x y ^ k) := by
  obtain ⟨t, ht, c, rfl⟩ := hT
  obtain ⟨h1, h2⟩ := hU t ht k hk
  have e1 : (fun x => ∑ y, (c • t.map ι) x y ^ k) = fun x => c ^ k * ι (∑ y, t x y ^ k) := by
    funext x
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_pow, map_sum, map_pow,
      Finset.mul_sum]
  have e2 : (fun y => ∑ x, (c • t.map ι) x y ^ k) = fun y => c ^ k * ι (∑ x, t x y ^ k) := by
    funext y
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_pow, map_sum, map_pow,
      Finset.mul_sum]
  rw [e1, e2]
  exact ⟨hasTorsionRatios_smul_map ι h1 _, hasTorsionRatios_smul_map ι h2 _⟩

omit [DecidableEq C] in
/-- **The unary tests of Lemma 26.4 pass** at a cap whose readings are
realized by `Ex` (Theorem 26.7, by the unary test of Theorem 26.1). -/
theorem s46Unaries_of_realized (hU : RowColTest Ex) {m : ℕ} (X : Disk C (m + 1))
    (hB : RealizedBy ι Ex (readB X)) (hD : RealizedBy ι Ex (readD X)) : S46Unaries X where
  rowB := by simpa using (realized_sums ι Ex hU hB 1 one_pos).1
  colB := by simpa using (realized_sums ι Ex hU hB 1 one_pos).2
  sqRowB := (realized_sums ι Ex hU hB 2 two_pos).1
  powD := fun k hk _ => (realized_sums ι Ex hU hD k hk).1

omit [DecidableEq C] in
/-- Realised readings satisfy the cap condition. -/
theorem atCaps_of_readings (hU : RowColTest Ex) :
    ∀ (w : ℕ) (Y : Disk C w), ReadingsIn (RealizedBy ι Ex) w Y →
      AtCaps (fun _ Z => S46Unaries Z) w Y
  | 0, _, _ => trivial
  | m + 1, Y, ⟨h, hrest⟩ =>
    ⟨fun hY => s46Unaries_of_realized ι Ex hU Y (h hY).1 (h hY).2,
      atCaps_of_readings hU m (capLast Y) hrest⟩

omit [DecidableEq C] in
/-- A reading with some cap yields a larger disk with nonzero norm. -/
theorem someCap_extract {P : Matrix C C ℂ → Prop}
    {Q : (m : ℕ) → Disk C (m + 1) → Prop} :
    ∀ (w : ℕ) (Y : Disk C w), ReadingsIn P w Y → SomeCap Q w Y →
      ∃ (m : ℕ) (X : Disk C (m + 1)), diskNorm X ≠ 0 ∧ P (readB X) ∧ P (readD X) ∧ Q m X
  | 0, _, _, h => h.elim
  | m + 1, Y, ⟨h, hrest⟩, hs => by
    rcases hs with ⟨hY, hQ⟩ | hs
    · exact ⟨m, Y, hY, (h hY).1, (h hY).2, hQ⟩
    · exact someCap_extract m (capLast Y) hrest hs

/-- **A pump at a realized cap is an actual return** (Theorem 26.7: both
matrices are nonnegative and positive semidefinite, and the unnormalized
construction changes them only by a positive factor). -/
theorem actualReturn_of_pumpAt (hG : GramClosed ι Ex) (hS : SchurClosed ι Ex) {m : ℕ}
    (X : Disk C (m + 1)) (hB : RealizedBy ι Ex (readB X)) (hD : RealizedBy ι Ex (readD X))
    (hp : PumpAt m X) : ActualReturn ι Ex := by
  unfold PumpAt at hp
  have hBre : (readBre X).map (↑) = readB X := by
    ext x y; simp only [Matrix.map_apply, readB_eq_readBre]
  rcases hp with hp | hp
  · refine ⟨gramB X, by convert hp, ?_, Or.inl ⟨readBre X, readBre_nonneg X, by rw [hBre]; exact hB,
      rfl⟩⟩
    obtain ⟨t, ht, c, hc⟩ := hB
    have e : (gramB X).map (↑) = (c ^ 2) • Matrix.of fun x y => ι (∑ z, t x z * t y z) := by
      ext x y
      have hxy : ∀ u v, (readBre X u v : ℂ) = c * ι (t u v) := fun u v => by
        rw [← readB_eq_readBre, hc]; rfl
      simp only [gramB, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Complex.ofReal_sum, Complex.ofReal_mul, hxy, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [e]
    exact realizedBy_smul (hG t ht) _
  · refine ⟨schurD X, by convert hp, ?_, Or.inr ⟨readD X, hD, rfl⟩⟩
    obtain ⟨t, ht, c, hc⟩ := hD
    have e : (schurD X).map (↑) = ((Complex.normSq c : ℝ) : ℂ) •
        Matrix.of fun x y => (Complex.normSq (ι (t x y)) : ℂ) := by
      ext x y
      simp only [schurD, Matrix.map_apply, Matrix.of_apply, hc, Matrix.smul_apply, smul_eq_mul,
        Complex.normSq_mul, Complex.ofReal_mul]
    rw [e]
    exact realizedBy_smul (hS t ht) _

/-- **A return from infinitely many rays of word tensors** (Theorem 26.7). -/
theorem actualReturn_of_infinite [NumberField K] (hU : RowColTest Ex) (hG : GramClosed ι Ex)
    (hS : SchurClosed ι Ex) {w : ℕ} (S : Set ((Fin w → C) → K))
    (readings : ∀ F ∈ S, ∀ G ∈ S,
      ReadingsIn (RealizedBy ι Ex) w (pairDisk (fun x => ι (F x)) (fun x => ι (G x))))
    (infinite : ¬ (projectiveRay K '' S).Finite) : ActualReturn ι Ex := by
  let S' : Set ((Fin w → C) → ℂ) := (fun F x => ι (F x)) '' S
  have hR : ∀ F ∈ S', ∀ G ∈ S', ReadingsIn (RealizedBy ι Ex) w (pairDisk F G) := by
    rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG', rfl⟩
    exact readings F hF G hG'
  rcases finite_rays_or_pump ι Ex S' hR
      (fun F hF G hG' => atCaps_of_readings ι Ex hU w _ (hR F hF G hG')) with h | h
  · exact absurd ((finite_projectiveRay_map_iff ι _).mp h.1) infinite
  · obtain ⟨F, hF, G, hG', hs⟩ := h
    obtain ⟨m, X, -, hB, hD, hp⟩ := someCap_extract w _ (hR F hF G hG') hs
    exact actualReturn_of_pumpAt ι Ex hG hS X hB hD hp

omit [Fintype C] [DecidableEq C] in
/-- Finitely many rays at every word length give finitely many rays at a
boundary encoded by fixed linear images of word tensors. -/
theorem finite_of_encoding {D : Type} {Y : Type} [AddCommGroup Y] [Module K Y] (T : Set Y)
    (S : (w : ℕ) → Set ((Fin w → D) → K)) (k : ℕ) (len : Fin k → ℕ)
    (Λ : (i : Fin k) → ((Fin (len i) → D) → K) →ₗ[K] Y)
    (encode : ∀ f ∈ T, ∃ i, ∃ s ∈ S (len i), f = Λ i s)
    (finite : ∀ i, (projectiveRay K '' S (len i)).Finite) : (projectiveRay K '' T).Finite := by
  have himage : ∀ i, (projectiveRay K '' (Λ i '' S (len i))).Finite := by
    intro i
    have heq : projectiveRay K '' (Λ i '' S (len i)) =
        (fun r => r.map (Λ i)) '' (projectiveRay K '' S (len i)) := by
      rw [Set.image_image, Set.image_image]
      congr 1
      funext x
      exact (projectiveRay_map K (Λ i) x).symm
    rw [heq]
    exact (finite i).image _
  refine (Set.finite_iUnion himage).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨i, s, hs, rfl⟩ := encode f hf
  exact Set.mem_iUnion.mpr ⟨i, _, ⟨s, hs, rfl⟩, rfl⟩

/-- **A return from infinitely many rays at an encoded boundary**. -/
theorem actualReturn_of_encoding [NumberField K] (hU : RowColTest Ex) (hG : GramClosed ι Ex)
    (hS : SchurClosed ι Ex) {Y : Type} [AddCommGroup Y] [Module K Y] (T : Set Y)
    (S : (w : ℕ) → Set ((Fin w → C) → K)) (k : ℕ) (len : Fin k → ℕ)
    (Λ : (i : Fin k) → ((Fin (len i) → C) → K) →ₗ[K] Y)
    (encode : ∀ f ∈ T, ∃ i, ∃ s ∈ S (len i), f = Λ i s)
    (readings : ∀ w, ∀ F ∈ S w, ∀ G ∈ S w,
      ReadingsIn (RealizedBy ι Ex) w (pairDisk (fun x => ι (F x)) (fun x => ι (G x))))
    (infinite : ¬ (projectiveRay K '' T).Finite) : ActualReturn ι Ex := by
  by_contra hno
  apply infinite
  refine finite_of_encoding T S k len Λ encode fun i => ?_
  by_contra hi
  exact hno (actualReturn_of_infinite ι Ex hU hG hS (S (len i)) (readings _) hi)

end SymPlGH.FiniteType
