module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.LabelledCoset
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductCosetRows

/-!
# The support of the labelled integrand as affine equations

See Lemma 10.8.

A labelled spinor of a terminal form is zero or has coset-quadratic coordinates (`LabData`). The
padded vectors of its letter lists with nonzero coordinate form `labSupp k`, empty or a coset of the
subgroup `labH` (`mem_labSupp_iff_sub`). Each is cut out by fixed affine rows in the local coordinates
(`exists_labRows`, by `exists_stateRow_cosetSystem`), and the rows placed at the positions of the
blocks cut out the support of the integrand (`labSystem_solution_iff`, `readValue_ne_zero_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open SymPlGH SymPlGH.Bridge SymPlGH.Bridge.FiniteNetworkCyclicSmith
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {spinors : SpinorList L S}
  (nf : TerminalForm spinors)

/-- **The coset-quadratic data of a labelled spinor** (the third case of `TerminalForm.shape`). -/
structure LabData (k : Fin spinors.size) where
  c : L.K
  o : ℕ → ZMod nf.modulus
  J : AddSubgroup (ℕ → ZMod nf.modulus)
  q : (ℕ → ZMod nf.modulus) → L.K
  c_ne : c ≠ 0
  quad : IsRootQuadratic nf.modulus (fun j : J => q j.val)
  coeff_eq : ∀ ℓ ∈ indexLists S (spinors.sites k),
    spinors.coeff k ℓ = open Classical in
      if concatCoords nf.rank nf.coord (spinors.sites k) ℓ ∈ (fun j => o + j) '' (J : Set _) then
        c * q (concatCoords nf.rank nf.coord (spinors.sites k) ℓ - o)
      else 0

/-- A spinor on labelled sites is zero or has coset-quadratic coordinates. -/
theorem zero_or_labData {k : Fin spinors.size} (hk : ∀ f ∈ spinors.sites k, nf.paired f = false) :
    (∀ ℓ, spinors.coeff k ℓ = 0) ∨ Nonempty (LabData nf k) := by
  rcases nf.shape k with h | ⟨f, f', hs, hf, _⟩ | ⟨_, c, o, J, q, hc, hq, he⟩
  · exact Or.inl h
  · exact absurd (hk f (by rw [hs]; simp)) (by simp [hf])
  · exact Or.inr ⟨⟨c, o, J, q, hc, hq, he⟩⟩

/-- The quadratic phase of the labelled data is nonzero. -/
theorem LabData.q_ne {k : Fin spinors.size} (d : LabData nf k) (j : d.J) : d.q j.val ≠ 0 := by
  intro h
  have := d.quad.pow j
  simp only [h] at this
  rw [zero_pow (Nat.pos_iff_ne_zero.mp nf.modulus_pos)] at this
  exact zero_ne_one this

/-- **A coordinate of a coset-quadratic spinor is nonzero exactly on its coset.** -/
theorem LabData.coeff_ne_zero_iff {k : Fin spinors.size} (d : LabData nf k) {ℓ : List ℕ}
    (hℓ : ℓ ∈ Factor.validLists (spinors.sites k)) :
    spinors.coeff k ℓ ≠ 0 ↔ concatCoords nf.rank nf.coord (spinors.sites k) ℓ - d.o ∈ d.J := by
  classical
  rw [d.coeff_eq ℓ hℓ]
  split_ifs with hm
  · obtain ⟨j, hj, he⟩ := hm
    have hj' : concatCoords nf.rank nf.coord (spinors.sites k) ℓ - d.o ∈ d.J := by
      rw [← he]; simpa using hj
    exact ⟨fun _ => hj', fun _ => mul_ne_zero d.c_ne (d.q_ne nf ⟨_, hj'⟩)⟩
  · refine ⟨fun h => absurd rfl h, fun h => absurd ⟨_, h, by simp⟩ hm⟩

/-! ### The local support -/

/-- The padded vectors of the letter lists of a spinor with nonzero coordinate. -/
def labSupp (k : Fin spinors.size) : Set (Fin ((spinors.sites k).length * labWidth nf) → ZMod nf.modulus) :=
  {v | ∃ ℓ ∈ Factor.validLists (spinors.sites k), labEncode nf (spinors.sites k) ℓ = v ∧ spinors.coeff k ℓ ≠ 0}

/-- The direction subgroup of the support of a coset-quadratic spinor. -/
def labH {k : Fin spinors.size} (hk : ∀ f ∈ spinors.sites k, nf.paired f = false) (d : LabData nf k) :
    AddSubgroup (Fin ((spinors.sites k).length * labWidth nf) → ZMod nf.modulus) :=
  labW nf (spinors.sites k) hk ⊓ d.J.comap (labCompact nf (spinors.sites k))

/-- A vector lies in the labelled support exactly when it is attained and its compact coordinates
    lie in the coset `o + J`. -/
theorem mem_labSupp_iff {k : Fin spinors.size} (hk : ∀ f ∈ spinors.sites k, nf.paired f = false)
    (d : LabData nf k) (v : Fin ((spinors.sites k).length * labWidth nf) → ZMod nf.modulus) :
    v ∈ labSupp nf k ↔ v ∈ labW nf (spinors.sites k) hk ∧
      labCompact nf (spinors.sites k) v - d.o ∈ d.J := by
  constructor
  · rintro ⟨ℓ, hℓ, rfl, hne⟩
    refine ⟨(mem_labW_iff nf _ hk _).mpr ⟨ℓ, hℓ, rfl⟩, ?_⟩
    rw [labCompact_labEncode nf _ ℓ ((Factor.mem_validLists _ ℓ).mp hℓ).1]
    exact (d.coeff_ne_zero_iff nf hℓ).mp hne
  · rintro ⟨hw, hj⟩
    obtain ⟨ℓ, hℓ, rfl⟩ := (mem_labW_iff nf _ hk v).mp hw
    refine ⟨ℓ, hℓ, rfl, (d.coeff_ne_zero_iff nf hℓ).mpr ?_⟩
    rwa [labCompact_labEncode nf _ ℓ ((Factor.mem_validLists _ ℓ).mp hℓ).1] at hj

/-- **The support is a coset of the direction subgroup.** -/
theorem mem_labSupp_iff_sub {k : Fin spinors.size} (hk : ∀ f ∈ spinors.sites k, nf.paired f = false)
    (d : LabData nf k) {v₀ : Fin ((spinors.sites k).length * labWidth nf) → ZMod nf.modulus}
    (h₀ : v₀ ∈ labSupp nf k) (v : Fin ((spinors.sites k).length * labWidth nf) → ZMod nf.modulus) :
    v ∈ labSupp nf k ↔ v - v₀ ∈ labH nf hk d := by
  rw [mem_labSupp_iff nf hk d] at h₀ ⊢
  unfold labH
  rw [AddSubgroup.mem_inf, AddSubgroup.mem_comap, map_sub]
  constructor
  · rintro ⟨hw, hj⟩
    refine ⟨AddSubgroup.sub_mem _ hw h₀.1, ?_⟩
    have := AddSubgroup.sub_mem _ hj h₀.2
    rwa [sub_sub_sub_cancel_right] at this
  · rintro ⟨hw, hj⟩
    refine ⟨by simpa using AddSubgroup.add_mem _ hw h₀.1, ?_⟩
    have := AddSubgroup.add_mem _ hj h₀.2
    rwa [sub_add_sub_cancel] at this

/-! ### Local rows -/

/-- The presentation of `(ZMod M)^n` by its coordinates. -/
def piPresentation (n M : ℕ) (hM : 0 < M) : FixedAffineProductPresentation (Fin n → ZMod M) where
  factorCount := n
  order _ := M
  orderPositive _ := hM
  coordinates := AddEquiv.refl _
  commonModulus := M
  commonPositive := hM
  sourceScale _ := 1
  sourceFactor _ := (Nat.mul_one M).symm

/-- The state row of the product presentation is the list of values. -/
theorem piPresentation_stateRow (n M : ℕ) (hM : 0 < M) (v : Fin n → ZMod M) :
    (piPresentation n M hM).stateRow v = List.ofFn fun i => (v i).val := by
  simp [FixedAffineProductPresentation.stateRow, FixedAffineProductPresentation.encodedCoordinate,
    piPresentation]
  rfl

/-- The coordinate modulus is at least two. -/
theorem modulus_two_le : 2 ≤ nf.modulus := Nat.le_of_dvd nf.modulus_pos nf.modulus_even

/-- **Fixed affine rows cutting out the support of a spinor on labelled sites.** -/
theorem exists_labRows (k : Fin spinors.size) (hk : ∀ f ∈ spinors.sites k, nf.paired f = false) :
    ∃ rows : List NumericRow,
      (∀ row ∈ rows, RowValid nf.modulus ((spinors.sites k).length * labWidth nf) row) ∧
      ∀ v : Fin ((spinors.sites k).length * labWidth nf) → ZMod nf.modulus,
        SystemSolution nf.modulus ((spinors.sites k).length * labWidth nf, rows) (List.ofFn fun i => (v i).val) ↔
          v ∈ labSupp nf k := by
  classical
  by_cases hne : ∃ v₀, v₀ ∈ labSupp nf k
  · obtain ⟨v₀, h₀⟩ := hne
    have hd : Nonempty (LabData nf k) := by
      rcases zero_or_labData nf hk with hz | hd
      · obtain ⟨ℓ, _, _, hne'⟩ := h₀
        exact absurd (hz ℓ) hne'
      · exact hd
    obtain ⟨d⟩ := hd
    let C := piPresentation ((spinors.sites k).length * labWidth nf) nf.modulus nf.modulus_pos
    obtain ⟨rows, hvalid, hrows⟩ := C.exists_stateRow_cosetSystem (labH nf hk d) v₀
    refine ⟨rows, hvalid, fun v => ?_⟩
    have := hrows v
    rw [piPresentation_stateRow] at this
    exact this.trans (mem_labSupp_iff_sub nf hk d h₀ v).symm
  · refine ⟨[([], 1)], ?_, fun v => ?_⟩
    · intro row hrow
      simp only [List.mem_singleton] at hrow
      subst hrow
      exact ⟨by have := modulus_two_le nf; omega, by simp⟩
    · constructor
      · intro h
        have := h.2.2.2 ([], 1) (by simp)
        simp at this
      · intro h
        exact absurd ⟨v, h⟩ hne

end SymPlGH.Evaluation.Odd.Overlap
