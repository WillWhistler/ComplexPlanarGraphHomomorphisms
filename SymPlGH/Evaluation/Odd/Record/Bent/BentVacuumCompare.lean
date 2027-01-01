module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentVacuumPair

@[expose] public section

attribute [local simp] Function.swap

/-!
# Two passages through one carrier agree on the vacuum (Section 15)

The proof of Lemma 15.16: put R_X = (I_Y (x) c_X^v)(c_X (x) I_(Y^v)), where
c_X^v is the genuine mate, and c_X(x (x) t) = t (x) U_t x. Let r, s be two actual eligible passages of one
fine probe through an object Y that share a nonzero transparent state of Y; they agree on each full total-zero
word of the probe. Indeed the identity Y -> Y' is an actual map; bending it by the duality of Y gives an
actual state t of the eligible word Y' Y^v with passages s and the genuine mate of r. Unbending t gives s_X =
(I (x) U) r_X on X (x) Y, and since both passages send x (x) y to y (x) x, we get U = I and s_X = r_X.

In coordinates, with the strand `U` passing a carrier `K` by `r` and `s`:

* `unbend_of_flip`: **Step 4**: if the cable of a passage `A` through `X` and of an injective passage `B` through `Y`
  passes `t ⊗ t'` literally on `x`, then `A(x ⊗ t) = t ⊗ u` for one vector `u`;
* `mateCable_cup_mulVec`: the cable of the genuine mate of `r` and of `s` applied to `x ⊗ cup` is
  `∑_a e_a ⊗ s r*(e_a ⊗ x)`;
* `agree_of_flip`: **the comparison**: if the bent cable of `r` and `s` passes the density of the bent identity
  literally on the range of a projection `P`, and `r`, `s` pass a common nonzero state `y` literally, then
  `(1 ⊗ P) r = (1 ⊗ P) s`;
* `FineCodeData.vacuumAgree_of_scaled`: **two scaled member passages of a fine strand through one carrier with a
  common nonzero transparent state agree on the vacuum range** `P_0 D`; `vacuumAgree_compress`,
  `vacuumAgree_of_natural`: the compressed form, and `r (P_0 ⊗ 1) = s (P_0 ⊗ 1)` when `P_0` is natural for both.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open Matrix SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Detectors.Density (idVec)
open scoped Kronecker ComplexOrder

/-- **Step 4 (unbending)**: if the cable of `A` through `X` and of an injective `B` through `Y` passes `t ⊗ t'`
literally on `x`, with `t` and `t'` nonzero, then `A(x ⊗ t) = t ⊗ u` for one vector `u`. -/
theorem unbend_of_flip {X Y U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype U]
    [DecidableEq U] (A : Matrix (X × U) (U × X) ℂ) (B : Matrix (Y × U) (U × Y) ℂ) (hB : Bᴴ * B = 1)
    {t : X → ℂ} {t' : Y → ℂ} (ht : t ≠ 0) (ht' : t' ≠ 0) {x : U → ℂ}
    (flip : successiveCarrierPassage A B *ᵥ vtens x (vtens t t') = vtens (vtens t t') x) :
    ∃ u : U → ℂ, A *ᵥ vtens x t = vtens t u := by
  have L1 : ∀ x₁ y₁ u₁, (successiveCarrierPassage A B *ᵥ vtens x (vtens t t')) ((x₁, y₁), u₁) =
      (B *ᵥ vtens (fun h => (A *ᵥ vtens x t) (x₁, h)) t') (y₁, u₁) := by
    intro x₁ y₁ u₁
    rw [mulVec_vtens_block, mulVec_vtens_block]
    simp only [passageBlock_successiveCarrierPassage, Matrix.sum_mulVec, kronecker_mulVec_vtens,
      Finset.sum_apply, vtens, mulVec_vtens_block, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun u₀ _ => ?_
    ring
  have hB' : ∀ w : U × Y → ℂ, Bᴴ *ᵥ (B *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
  have step : ∀ x₁, B *ᵥ vtens (fun h => (A *ᵥ vtens x t) (x₁, h)) t' = t x₁ • vtens t' x := by
    intro x₁
    funext ⟨y₁, u₁⟩
    rw [← L1, flip]
    simp only [vtens, Pi.smul_apply, smul_eq_mul]
    ring
  have smul_left : ∀ (r : ℂ) (a : U → ℂ), vtens (r • a) t' = r • vtens a t' := by
    intro r a
    funext q
    simp only [vtens, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp ht
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp ht'
  refine ⟨(t x₀)⁻¹ • fun h => (A *ᵥ vtens x t) (x₀, h), ?_⟩
  funext ⟨x₁, h⟩
  have e0 : B *ᵥ vtens (fun h => (A *ᵥ vtens x t) (x₁, h)) t' =
      B *ᵥ vtens ((t x₁ * (t x₀)⁻¹) • fun h => (A *ᵥ vtens x t) (x₀, h)) t' := by
    rw [step x₁, smul_left, Matrix.mulVec_smul, step x₀, smul_smul, mul_assoc, inv_mul_cancel₀ hx₀, mul_one]
  have e1 : vtens (fun h => (A *ᵥ vtens x t) (x₁, h)) t' =
      vtens ((t x₁ * (t x₀)⁻¹) • fun h => (A *ᵥ vtens x t) (x₀, h)) t' := by
    rw [← hB' (vtens (fun h => (A *ᵥ vtens x t) (x₁, h)) t'), e0, hB']
  have e2 := congrFun e1 (h, y₀)
  simp only [vtens, Pi.smul_apply, smul_eq_mul] at e2
  have e3 := mul_right_cancel₀ hy₀ e2
  simp only [vtens, Pi.smul_apply, smul_eq_mul]
  rw [e3]
  ring

/-- **The genuine mate of `r` cabled with `s`, applied to the cup**: `∑_a e_a ⊗ s r*(e_a ⊗ x)`. -/
theorem mateCable_cup_mulVec {K U : Type} [Fintype K] [DecidableEq K] [Fintype U] [DecidableEq U]
    (r s : Matrix (K × U) (U × K) ℂ) (x : U → ℂ) (a b : K) (v : U) :
    (successiveCarrierPassage (coordMate r) s *ᵥ vtens x idVec) ((a, b), v) =
      ((s * rᴴ) *ᵥ vtens (Pi.single a 1) x) (b, v) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, successiveCarrierPassage_apply, coordMate,
    Matrix.of_apply, vtens, idVec, Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.single_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun u₀ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The comparison** (Lemma 15.16): if the bent cable of `r` and `s` passes the density of
the bent identity literally on the range of a projection `P`, and `r`, `s` pass a common nonzero state `y`
literally, then `(1 ⊗ P) r = (1 ⊗ P) s`. -/
theorem agree_of_flip {K U : Type} [Fintype K] [DecidableEq K] [Fintype U] [DecidableEq U]
    (r s : Matrix (K × U) (U × K) ℂ) (hr : rᴴ * r = 1) (hs : sᴴ * s = 1)
    (hB : (successiveCarrierPassage (coordMate s) r)ᴴ * successiveCarrierPassage (coordMate s) r = 1)
    (P : Matrix U U ℂ) (hPi : P * P = P) (hPh : Pᴴ = P)
    (flip : ∀ x, P *ᵥ x = x → successiveCarrierPassage (successiveCarrierPassage (coordMate r) s)
      (successiveCarrierPassage (coordMate s) r) *ᵥ vtens x (vtens idVec idVec) = vtens (vtens idVec idVec) x)
    {y : K → ℂ} (hy : y ≠ 0) (hry : ∀ v, r *ᵥ vtens v y = vtens y v) (hsy : ∀ v, s *ᵥ vtens v y = vtens y v) :
    ((1 : Matrix K K ℂ) ⊗ₖ P) * r = ((1 : Matrix K K ℂ) ⊗ₖ P) * s := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hy
  have hid : (idVec : K × K → ℂ) ≠ 0 := by
    intro h
    have e := congrFun h (k₀, k₀)
    simp [idVec] at e
  have hlin : ∀ z : U → ℂ, vtens y z = ∑ a, y a • vtens (Pi.single a 1) z := by
    intro z
    funext ⟨b, v⟩
    simp [vtens, Finset.sum_apply, Pi.single_apply]
  have key : ∀ x, P *ᵥ x = x → ∀ a, (s * rᴴ) *ᵥ vtens (Pi.single a 1) x = vtens (Pi.single a 1) x := by
    intro x hx
    obtain ⟨u, hu⟩ := unbend_of_flip _ _ hB hid hid (flip x hx)
    have hslice : ∀ a, (s * rᴴ) *ᵥ vtens (Pi.single a 1) x = vtens (Pi.single a 1) u := by
      intro a
      funext ⟨b, v⟩
      rw [← mateCable_cup_mulVec r s x a b v, hu]
      simp only [vtens, idVec, Pi.single_apply]
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab, Ne.symm hab]
    have hrinv : ∀ z : U → ℂ, rᴴ *ᵥ vtens y z = vtens z y := fun z => by
      rw [← hry z, Matrix.mulVec_mulVec, hr, Matrix.one_mulVec]
    have ht1 : (s * rᴴ) *ᵥ vtens y x = vtens y x := by
      rw [← Matrix.mulVec_mulVec, hrinv, hsy]
    have ht2 : (s * rᴴ) *ᵥ vtens y x = vtens y u := by
      rw [hlin x, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, hslice]
      rw [← hlin u]
    have hux : u = x := by
      have e : vtens y u = vtens y x := ht2.symm.trans ht1
      funext v
      have e' := congrFun e (k₀, v)
      simp only [vtens] at e'
      exact mul_left_cancel₀ hk₀ e'
    intro a
    rw [hslice a, hux]
  have hM : (s * rᴴ) * ((1 : Matrix K K ℂ) ⊗ₖ P) = (1 : Matrix K K ℂ) ⊗ₖ P := by
    apply Matrix.ext_of_mulVec_single
    rintro ⟨a, j⟩
    have hsingle : ((1 : Matrix K K ℂ) ⊗ₖ P) *ᵥ Pi.single (a, j) 1 =
        vtens (Pi.single a 1) (P *ᵥ Pi.single j 1) := by
      have e : (Pi.single (a, j) 1 : K × U → ℂ) = vtens (Pi.single a 1) (Pi.single j 1) := by
        funext ⟨a', j'⟩
        simp only [vtens, Pi.single_apply, Prod.mk.injEq]
        split_ifs <;> simp_all
      rw [e, kronecker_mulVec_vtens, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, hsingle, key _ (by rw [Matrix.mulVec_mulVec, hPi])]
  have h1 : rᴴ * ((1 : Matrix K K ℂ) ⊗ₖ P) = sᴴ * ((1 : Matrix K K ℂ) ⊗ₖ P) := by
    calc rᴴ * ((1 : Matrix K K ℂ) ⊗ₖ P) = (sᴴ * s) * rᴴ * ((1 : Matrix K K ℂ) ⊗ₖ P) := by
          rw [hs, Matrix.one_mul]
      _ = sᴴ * ((s * rᴴ) * ((1 : Matrix K K ℂ) ⊗ₖ P)) := by simp only [Matrix.mul_assoc]
      _ = sᴴ * ((1 : Matrix K K ℂ) ⊗ₖ P) := by rw [hM]
  have h2 := congrArg Matrix.conjTranspose h1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, hPh] at h2
  exact h2

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Detectors.Density (tens tens' idVec vecOf)
open scoped Kronecker ComplexOrder

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) (i : Bool)

/-- **Two scaled member passages of a fine strand through one carrier agree on the vacuum range** (Lemma 15.16 at
`X = P_0 D`): for passages `r`, `s` of the strand `i` through `K` with checkerboard block projections, whose matrices
are scaled members at one isometric chart of `K` with a member identity, and a nonzero state `y` of `K` that both pass
literally, `(1 ⊗ P_0) r = (1 ⊗ P_0) s`. -/
theorem vacuumAgree_of_scaled {K : Coord} (r s : Passage Coord.dagger (⟨FineProbeLabel S T i⟩ : Coord) K)
    (hr : CheckerboardBlockProjections (Coord.mat r.map)) (hs : CheckerboardBlockProjections (Coord.mat s.map))
    {n : ℕ} {w : Fin n → Bool} {c : Fin n → X.palette.PortCurrent} {Hc : Matrix (Fin n → Fin q ⊕ Fin q) K.ι ℂ}
    (iso : Hcᴴ * Hc = 1) (wire : (1 : Matrix K.ι K.ι ℂ) ∈ X.palette.currentCodeMapBank w w c c Hc Hc)
    (hMr : Coord.mat r.map ∈ X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore i) w)
      (Fin.append w (fun _ : Fin 1 => d.F.shore i)) (Fin.append 0 c) (Fin.append c 0)
      (orderedProductChart (d.F.chart i) Hc) (orderedProductChart Hc (d.F.chart i)))
    (hMs : Coord.mat s.map ∈ X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore i) w)
      (Fin.append w (fun _ : Fin 1 => d.F.shore i)) (Fin.append 0 c) (Fin.append c 0)
      (orderedProductChart (d.F.chart i) Hc) (orderedProductChart Hc (d.F.chart i)))
    {y : K.ι → ℂ} (hy : y ≠ 0) (hry : ∀ v, Coord.mat r.map *ᵥ vtens v y = vtens y v)
    (hsy : ∀ v, Coord.mat s.map *ᵥ vtens v y = vtens y v) :
    ((1 : Matrix K.ι K.ι ℂ) ⊗ₖ d.vacuumProj i) * Coord.mat r.map =
      ((1 : Matrix K.ι K.ι ℂ) ⊗ₖ d.vacuumProj i) * Coord.mat s.map := by
  have hG : (1 : Matrix K.ι K.ι ℂ) ∈ X.palette.ScaledMem w w c c Hc Hc := ResiduePalette.scaledMem_of_mem wire
  have hsm := (blockProjections_mateMap hs).unitary
  rw [mat_mateMap] at hsm
  have hB := (successiveCarrierPassage_unitary (coordMate (Coord.mat s.map)) (Coord.mat r.map) hsm.1 hsm.2
    hr.unitary.1 hr.unitary.2).1
  refine agree_of_flip (Coord.mat r.map) (Coord.mat s.map) hr.unitary.1 hs.unitary.1 hB (d.vacuumProj i)
    (d.vacuumProj_idem i).eq (d.vacuumProj_hermitian i).eq ?_ hy hry hsy
  intro x hx
  have h := d.bentCable_reads_of_scaled i r s hr hs iso iso wire wire hMr hMs hG hx
  have hv : vecOf (vecMulVec (bentState (1 : Matrix K.ι K.ι ℂ)) (star (bentState (1 : Matrix K.ι K.ι ℂ)))) =
      (vtens (idVec : K.ι × K.ι → ℂ) idVec) ∘ (bentCarrierEquiv K K).symm := by
    funext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
    simp only [vecOf, vecMulVec, Matrix.of_apply, bentState, Matrix.one_apply, Function.comp_apply, vtens, idVec,
      Pi.star_apply, apply_ite star, star_one, star_zero]
    change (if b₁ = a₁ then (1 : ℂ) else 0) * (if b₂ = a₂ then 1 else 0) =
      (if a₁ = b₁ then 1 else 0) * (if b₂ = a₂ then 1 else 0)
    simp only [eq_comm]
  rw [hv] at h
  have h' := (reindexCarrier_reads_iff (bentCarrierEquiv K K) (Coord.mat (bentCableMap r s)) x
    (vtens (idVec : K.ι × K.ι → ℂ) idVec)).mp h
  rw [bentCableMap, mat_passCableMap, mat_passCableMap, mat_passCableMap, mat_mateMap, mat_mateMap] at h'
  exact h'

/-- **The compressed form of the comparison on the vacuum range**: `(1 ⊗ P_0) r (P_0 ⊗ 1) = (1 ⊗ P_0) s (P_0 ⊗ 1)`. -/
theorem vacuumAgree_compress {K : Coord} {r s : Passage Coord.dagger (⟨FineProbeLabel S T i⟩ : Coord) K}
    (h : ((1 : Matrix K.ι K.ι ℂ) ⊗ₖ d.vacuumProj i) * Coord.mat r.map =
      ((1 : Matrix K.ι K.ι ℂ) ⊗ₖ d.vacuumProj i) * Coord.mat s.map) :
    ((1 : Matrix K.ι K.ι ℂ) ⊗ₖ d.vacuumProj i) * Coord.mat r.map * (d.vacuumProj i ⊗ₖ (1 : Matrix K.ι K.ι ℂ)) =
      ((1 : Matrix K.ι K.ι ℂ) ⊗ₖ d.vacuumProj i) * Coord.mat s.map * (d.vacuumProj i ⊗ₖ (1 : Matrix K.ι K.ι ℂ)) := by
  rw [h]

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
