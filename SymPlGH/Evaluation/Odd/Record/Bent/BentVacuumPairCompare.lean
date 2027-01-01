module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentVacuumCompare
public import SymPlGH.Evaluation.Odd.Detectors.PaddedHost

@[expose] public section

attribute [local simp] Function.swap

/-!
# Two passages through one carrier agree on the total-zero pair (Lemma 15.16 at the word `D D`)

Lemma 15.16 (two actual eligible passages `r`, `s` of one fine probe through an object `Y`, with a common nonzero
transparent state of `Y`, agree on every full total-zero word of the probe), at the word `D D` of a fine
strand with its total-zero projection `P_DD = ∑ₓ P_xᵀ ⊗ P_x`; the comparison is proved as in
`FineCodeData.vacuumAgree_of_scaled`, for the passages of `D ⊗ D` factor after factor.

* `coordMate_successive`: the genuine mate of the passage of two letters, factor after factor, is the passage factor
  after factor of the genuine mates;
* `successive_passes_literally`: the passage of two letters factor after factor passes a state literally when the
  passages of the letters do;
* `bentCableMap_tensorLeft`: **the bent passage of the passages of `D ⊗ D` is the passage of `D ⊗ D`, factor after
  factor, of the bent passage** (the genuine mate of a cabled passage, `mateMap_tensorLeft`, and the interchange of
  cables, `tensorLeftMap_passCableMap`);
* `FineCodeData.pairAgree_of_scaled`: **two scaled member passages of a fine strand through one carrier with a common
  nonzero transparent state agree on the total-zero pair**, `(1 ⊗ P_DD) (r ⊛ r) = (1 ⊗ P_DD) (s ⊛ s)` for their
  passages `r ⊛ r`, `s ⊛ s` of `D ⊗ D` (`agree_of_flip` on `D ⊗ D`, with the literal passage of the density of the
  bent identity by the cable of two letters of the bent passage, `FineCodeData.bentCable_pairReads_of_scaled`);
  `FineCodeData.pairAgree_compress`: the compressed form. The comparison on the vacuum range `P_0 D`
  (`FineCodeData.vacuumAgree_of_scaled`) is the same argument on one letter: `P_0` is a projection on `D`, `P_DD` one
  on `D ⊗ D`, and the two share `agree_of_flip`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Detectors.Density (idVec)
open scoped Kronecker

/-- **The genuine mate of the passage of two letters is the passage of the genuine mates**, factor after factor. -/
theorem coordMate_successive {Z D E : Type} [Fintype Z] (L : Matrix (Z × D) (D × Z) ℂ)
    (R : Matrix (Z × E) (E × Z) ℂ) :
    coordMate (successiveCablePassage L R) = successiveCablePassage (coordMate L) (coordMate R) := by
  ext ⟨a, u', s'⟩ ⟨⟨u, s⟩, b⟩
  simp only [coordMate, successiveCablePassage, passageBlock, Matrix.of_apply, Matrix.mul_apply, star_sum,
    star_mul']

/-- **The passage of two letters passes a state literally** when the passages of the two letters do. -/
theorem successive_passes_literally {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (L R : Matrix (C × D) (D × C) ℂ) {y : C → ℂ} (hL : ∀ v, L *ᵥ vtens v y = vtens y v)
    (hR : ∀ v, R *ᵥ vtens v y = vtens y v) (v : D × D → ℂ) :
    successiveCablePassage L R *ᵥ vtens v y = vtens y v := by
  have block : ∀ M : Matrix (C × D) (D × C) ℂ, (∀ v, M *ᵥ vtens v y = vtens y v) →
      ∀ k k', passageBlock M k k' *ᵥ y = if k = k' then y else 0 := by
    intro M hM k k'
    funext c
    have e := congrFun (hM (Pi.single k' 1)) (c, k)
    rw [mulVec_vtens_block] at e
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      vtens] at e
    rw [e]
    by_cases h : k = k'
    · subst h
      simp
    · simp [h]
  funext ⟨c, u, s⟩
  rw [successive_mulVec_vtens]
  have inner : ∀ x, ∑ x₁, v (x, x₁) * (passageBlock L u x *ᵥ (passageBlock R s x₁ *ᵥ y)) c =
      v (x, s) * (passageBlock L u x *ᵥ y) c := by
    intro x
    rw [Finset.sum_eq_single s]
    · rw [block R hR s s, ite_eq_left rfl]
    · intro b _ hb
      rw [block R hR s b, ite_eq_right (Ne.symm hb), Matrix.mulVec_zero]
      simp
    · intro h
      exact absurd (Finset.mem_univ s) h
  simp only [inner]
  rw [Finset.sum_eq_single u]
  · rw [block L hL u u, ite_eq_left rfl]
    simp [vtens, mul_comm]
  · intro b _ hb
    rw [block L hL u b, ite_eq_right (Ne.symm hb)]
    simp
  · intro h
    exact absurd (Finset.mem_univ u) h

/-- **The bent passage of the passages of `D ⊗ D` is the passage of `D ⊗ D`, factor after factor, of the bent
passage** (the genuine mate of a cabled passage and the interchange of cables). -/
theorem bentCableMap_tensorLeft {Xo K : Coord} (r s : Passage Coord.dagger Xo K) :
    bentCableMap (r.tensorLeft r) (s.tensorLeft s) = tensorLeftMap (bentCableMap r s) (bentCableMap r s) := by
  have hr := mateMap_tensorLeft (coordCup K) (coordCap K) (coord_zig K) r r (r.tensorLeft r) rfl
  have hs := mateMap_tensorLeft (coordCup K) (coordCap K) (coord_zig K) s s (s.tensorLeft s) rfl
  change passCableMap (passCableMap (mateMap (coordCup K) (coordCap K) (r.tensorLeft r)) (tensorLeftMap s.map s.map))
      (passCableMap (mateMap (coordCup K) (coordCap K) (s.tensorLeft s)) (tensorLeftMap r.map r.map)) = _
  rw [hr, hs]
  exact (congrArg₂ passCableMap (tensorLeftMap_passCableMap _ _ _ _).symm
    (tensorLeftMap_passCableMap _ _ _ _).symm).trans (tensorLeftMap_passCableMap _ _ _ _).symm

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Detectors.Density (idVec vecOf)
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) (i : Bool)

/-- **Two scaled member passages of a fine strand through one carrier agree on the total-zero pair** (Lemma 15.16 at
the word `D D`): for passages `r`, `s` of the strand `i` through `K` with checkerboard block projections, whose
matrices are scaled members at one isometric chart of `K` with a member identity, and a nonzero state `y` of `K` that
both pass literally, their passages of `D ⊗ D` factor after factor agree on the range of `P_DD`:
`(1 ⊗ P_DD) (r ⊛ r) = (1 ⊗ P_DD) (s ⊛ s)`. -/
theorem pairAgree_of_scaled {K : Coord} (r s : Passage Coord.dagger (⟨FineProbeLabel S T i⟩ : Coord) K)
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
    ((1 : Matrix K.ι K.ι ℂ) ⊗ₖ d.totalZeroPair i) * successiveCablePassage (Coord.mat r.map) (Coord.mat r.map) =
      ((1 : Matrix K.ι K.ι ℂ) ⊗ₖ d.totalZeroPair i) * successiveCablePassage (Coord.mat s.map) (Coord.mat s.map) := by
  have hG : (1 : Matrix K.ι K.ι ℂ) ∈ X.palette.ScaledMem w w c c Hc Hc := ResiduePalette.scaledMem_of_mem wire
  have hru := hr.unitary
  have hsu := hs.unitary
  have hsm := (blockProjections_mateMap hs).unitary
  rw [mat_mateMap] at hsm
  have hRR := successiveCablePassage_unitary (Coord.mat r.map) (Coord.mat r.map) hru.1 hru.2 hru.1 hru.2
  have hSS := successiveCablePassage_unitary (Coord.mat s.map) (Coord.mat s.map) hsu.1 hsu.2 hsu.1 hsu.2
  have hSSm : (coordMate (successiveCablePassage (Coord.mat s.map) (Coord.mat s.map)))ᴴ *
        coordMate (successiveCablePassage (Coord.mat s.map) (Coord.mat s.map)) = 1 ∧
      coordMate (successiveCablePassage (Coord.mat s.map) (Coord.mat s.map)) *
        (coordMate (successiveCablePassage (Coord.mat s.map) (Coord.mat s.map)))ᴴ = 1 := by
    rw [coordMate_successive]
    exact successiveCablePassage_unitary _ _ hsm.1 hsm.2 hsm.1 hsm.2
  have hB := (successiveCarrierPassage_unitary (coordMate (successiveCablePassage (Coord.mat s.map)
    (Coord.mat s.map))) (successiveCablePassage (Coord.mat r.map) (Coord.mat r.map)) hSSm.1 hSSm.2 hRR.1 hRR.2).1
  refine agree_of_flip _ _ hRR.1 hSS.1 hB (d.totalZeroPair i) (d.totalZeroPair_idem i).eq
    (d.totalZeroPair_hermitian i).eq ?_ hy (successive_passes_literally _ _ hry hry)
    (successive_passes_literally _ _ hsy hsy)
  intro x hx
  have h := d.bentCable_pairReads_of_scaled i r s hr hs iso iso wire wire hMr hMs hG hx
  have hv : vecOf (vecMulVec (bentState (1 : Matrix K.ι K.ι ℂ)) (star (bentState (1 : Matrix K.ι K.ι ℂ)))) =
      (vtens (idVec : K.ι × K.ι → ℂ) idVec) ∘ (bentCarrierEquiv K K).symm := by
    funext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
    simp only [vecOf, vecMulVec, Matrix.of_apply, bentState, Matrix.one_apply, Function.comp_apply, vtens, idVec,
      Pi.star_apply, apply_ite star, star_one, star_zero]
    change (if b₁ = a₁ then (1 : ℂ) else 0) * (if b₂ = a₂ then 1 else 0) =
      (if a₁ = b₁ then 1 else 0) * (if b₂ = a₂ then 1 else 0)
    simp only [eq_comm]
  rw [hv, bentCableMat, ← reindexCarrier_successive] at h
  have h' := (reindexCarrier_reads_iff (bentCarrierEquiv K K)
    (successiveCablePassage (Coord.mat (bentCableMap r s)) (Coord.mat (bentCableMap r s))) x
    (vtens (idVec : K.ι × K.ι → ℂ) idVec)).mp h
  have hmat : Coord.mat (bentCableMap (r.tensorLeft r) (s.tensorLeft s)) =
      successiveCarrierPassage
        (successiveCarrierPassage (coordMate (successiveCablePassage (Coord.mat r.map) (Coord.mat r.map)))
          (successiveCablePassage (Coord.mat s.map) (Coord.mat s.map)))
        (successiveCarrierPassage (coordMate (successiveCablePassage (Coord.mat s.map) (Coord.mat s.map)))
          (successiveCablePassage (Coord.mat r.map) (Coord.mat r.map))) := by
    have er : Coord.mat (r.tensorLeft r).map = successiveCablePassage (Coord.mat r.map) (Coord.mat r.map) :=
      mat_tensorLeftMap r.map r.map
    have es : Coord.mat (s.tensorLeft s).map = successiveCablePassage (Coord.mat s.map) (Coord.mat s.map) :=
      mat_tensorLeftMap s.map s.map
    rw [bentCableMap, mat_passCableMap, mat_passCableMap, mat_passCableMap, mat_mateMap, mat_mateMap, er, es]
  rw [← hmat, bentCableMap_tensorLeft, mat_tensorLeftMap]
  exact h'

/-- **The compressed form of the comparison on the total-zero pair**:
`(1 ⊗ P_DD) (r ⊛ r) (P_DD ⊗ 1) = (1 ⊗ P_DD) (s ⊛ s) (P_DD ⊗ 1)`. -/
theorem pairAgree_compress {K : Coord} {r s : Passage Coord.dagger (⟨FineProbeLabel S T i⟩ : Coord) K}
    (h : ((1 : Matrix K.ι K.ι ℂ) ⊗ₖ d.totalZeroPair i) * successiveCablePassage (Coord.mat r.map) (Coord.mat r.map) =
      ((1 : Matrix K.ι K.ι ℂ) ⊗ₖ d.totalZeroPair i) * successiveCablePassage (Coord.mat s.map) (Coord.mat s.map)) :
    ((1 : Matrix K.ι K.ι ℂ) ⊗ₖ d.totalZeroPair i) * successiveCablePassage (Coord.mat r.map) (Coord.mat r.map) *
        (d.totalZeroPair i ⊗ₖ (1 : Matrix K.ι K.ι ℂ)) =
      ((1 : Matrix K.ι K.ι ℂ) ⊗ₖ d.totalZeroPair i) * successiveCablePassage (Coord.mat s.map) (Coord.mat s.map) *
        (d.totalZeroPair i ⊗ₖ (1 : Matrix K.ι K.ι ℂ)) := by
  rw [h]

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
