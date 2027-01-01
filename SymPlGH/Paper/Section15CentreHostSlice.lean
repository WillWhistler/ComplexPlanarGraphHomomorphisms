module

public import SymPlGH.Paper.Section15NativeCentre
public import SymPlGH.Paper.Section15CentreCountKraus

/-!
# Lemma 15.69, the first count: the centre of the host acting on `V`

The centre of the vacuum of a fine cut, on its own coordinates `Fin (zDim c)` (the isometry `zEmb` onto the range of
the centre projection of the host, Lemma 15.63), acts on the wire `V` through the matrices of the coordinates of the
host: the coordinate `e_ψ ⊗ e_φ` of `F_R ⊗ F_L` acts by `Q_ψ P_φ`, the fine class of columns `ψ` by its projection
`Q_ψ` and the fine class of rows `φ` by `P_φ` (Lemma 15.61). With a scale `s`, the vector `z` of the centre acts by
`ς_z = s Σ_w zEmb(w, z) Q_{w.1} P_{w.2}` (`hostCentreSlice`); at the scale of (CA3) this is the action of the centre
through its own product.

* `hostCoordSlice`: the matrix `Q_ψ P_φ` of a coordinate of the host on `V`;
* `hostCentreSlice`: the slices of the centre of the host;
* `hostCentreSlice_channel`: their map `K ↦ Σ_z ς_z K ς_z^*` is `|s|² Σ_{w, w'} Z(w, w') ŵ K ŵ'^*`, with `Z` the
  centre projection of the host: it depends only on the range of `zEmb`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} {d : FineCodeData X CR CL}

/-- **The matrix of a coordinate of the host on `V`**: `e_ψ ⊗ e_φ` acts by `Q_ψ P_φ`. -/
def hostCoordSlice (CR : MaskedHadamardClassNumbering H S) (CL : MaskedHadamardClassNumbering Hᵀ T)
    (w : FineProbeLabel S T true × FineProbeLabel S T false) : Matrix (Fin q) (Fin q) ℂ :=
  fineColumnCorner CL w.1 * fineRowCorner CR w.2

/-- **The slices of the centre of the host on `V`** at the scale `s`: the vector `z` of the centre on its own
coordinates acts by `ς_z = s Σ_w zEmb(w, z) Q_{w.1} P_{w.2}`. -/
def hostCentreSlice (c : FineCut d) (s : ℂ) (z : Fin (Section15.FineCut.zDim c)) : Matrix (Fin q) (Fin q) ℂ :=
  s • ∑ w, Section15.FineCut.zEmb c w z • hostCoordSlice CR CL w

/-- **The map of the slices of the centre of the host** depends only on the centre projection of the host:
`Σ_z ς_z K ς_z^* = |s|² Σ_{w, w'} (zEmb zEmb^*)(w, w') ŵ K ŵ'^*`. -/
theorem hostCentreSlice_channel (c : FineCut d) (s : ℂ) (K : Matrix (Fin q) (Fin q) ℂ) :
    ∑ z, hostCentreSlice c s z * K * (hostCentreSlice c s z)ᴴ =
      (s * star s) • ∑ w, ∑ w', (Section15.FineCut.zEmb c * (Section15.FineCut.zEmb c)ᴴ) w w' •
        (hostCoordSlice CR CL w * K * (hostCoordSlice CR CL w')ᴴ) := by
  have e : ∀ z, hostCentreSlice c s z * K * (hostCentreSlice c s z)ᴴ =
      (s * star s) • ((∑ w, Section15.FineCut.zEmb c w z • hostCoordSlice CR CL w) * K *
        (∑ w, Section15.FineCut.zEmb c w z • hostCoordSlice CR CL w)ᴴ) := by
    intro z
    simp only [hostCentreSlice, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring
  simp only [e, ← Finset.smul_sum]
  rw [sandwich_sum_of_coords]

end SymPlGH.Paper.Section15Steps
