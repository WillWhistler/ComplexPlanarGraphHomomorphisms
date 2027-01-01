module

public import SymPlGH.Paper.AllGraphs.Hardness

@[expose] public section

noncomputable section

/-!
# The theorem of Bulatov and Grohe for matrices with real values under an embedding

Let `j` be an embedding of an exact presented field `K` into the complex
numbers. The elements of `K` that `j` sends to real numbers form a subfield, a
finite extension of the rational numbers, and so an exact presentation with an
injective real realization. A matrix over `K` whose entries `j` sends to
nonnegative real numbers, symmetric, with a positive diagonal entry at `r` and
a nonzero `2 × 2` minor on `{r, s}` with a positive entry at `(r, s)`, is
therefore hard on all graphs by the theorem of Bulatov and Grohe, read in the
subfield and carried to `K` by the inclusion.
-/

namespace SymPlGH.Paper.AllGraphs

open SymPlGH.Statement SymPlGH.Problem.GraphMatrix

section RealPart

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The elements of `K` that the complex embedding `j` sends to real numbers. -/
def realPart (j : K →+* ℂ) : IntermediateField ℚ K where
  carrier := {z | (j z).im = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_mul, Complex.mul_im] at *
    rw [ha, hb]; ring
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add, Complex.add_im] at *
    rw [ha, hb]; ring
  zero_mem' := by simp
  algebraMap_mem' := by
    intro q
    simp only [Set.mem_ofPred_eq, eq_ratCast, map_ratCast, Complex.ratCast_im]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, map_inv₀, Complex.inv_im] at *
    rw [ha]; simp

theorem mem_realPart {j : K →+* ℂ} {z : K} : z ∈ realPart j ↔ (j z).im = 0 := Iff.rfl

/-- The real realization of the subfield `realPart j`: the real part of the
complex image. -/
noncomputable def realPartRealize (j : K →+* ℂ) : realPart j →+* ℝ where
  toFun z := (j z).re
  map_one' := by simp
  map_mul' a b := by
    have hb : (j b).im = 0 := b.2
    simp only [IntermediateField.coe_mul, map_mul, Complex.mul_re, hb, mul_zero, sub_zero]
  map_zero' := by simp
  map_add' a b := by simp

theorem realPartRealize_apply (j : K →+* ℂ) (z : realPart j) :
    realPartRealize j z = (j z).re := rfl

theorem realPartRealize_injective (j : K →+* ℂ) : Function.Injective (realPartRealize j) := by
  intro a b hab
  have ha : (j a).im = 0 := a.2
  have hb : (j b).im = 0 := b.2
  apply Subtype.ext
  apply j.injective
  apply Complex.ext
  · exact hab
  · rw [ha, hb]

end RealPart

/-- The subfield `realPart j` of an exact presented field, as an exact
presentation with no palette. -/
noncomputable def realPartPresentation {d : ℕ} (P : Presentation d) (j : P.K →+* ℂ) (n : ℕ) :
    Presentation n :=
  haveI : FiniteDimensional ℚ P.K := LinearEquiv.finiteDimensional P.coordinates.symm
  { K := realPart j
    field := inferInstance
    algebra := (realPart j).algebra'
    dimension := Module.finrank ℚ (realPart j)
    coordinates := (Module.finBasis ℚ (realPart j)).equivFun
    intoQbar := P.intoQbar.comp (SubringClass.subtype (realPart j))
    palette := { left := [], right := [] } }

/-- **Bulatov and Grohe for a matrix with nonnegative real values under an
embedding.** Let `j` embed an exact presented field in the complex numbers, and
let `G` be a matrix over it whose entries `j` sends to real numbers `F(a,b) ≥ 0`
with `F` symmetric, `F(r,r) > 0`, `F(r,s) > 0` and `F(r,s) F(s,r) < F(r,r) F(s,s)`.
Then the problem of `G` on all graphs is hard under adaptive exact reductions. -/
theorem graphMatrixStructuredTuringHard_of_real_minor {d n : ℕ} (P : Presentation d)
    (G : Fin n → Fin n → P.K) (j : P.K →+* ℂ) (F : Fin n → Fin n → ℝ)
    (hG : ∀ a b, j (G a b) = F a b) (hsymm : ∀ a b, F a b = F b a)
    (hnonneg : ∀ a b, 0 ≤ F a b) (r s : Fin n) (hrr : 0 < F r r) (hrs : 0 < F r s)
    (hminor : F r s * F s r < F r r * F s s) :
    GraphMatrixStructuredTuringHard (P.graphDomain n) G := by
  let Q := realPartPresentation P j n
  let G' : Fin n → Fin n → realPart j := fun a b =>
    ⟨G a b, mem_realPart.mpr (by rw [hG]; exact Complex.ofReal_im _)⟩
  have hre : ∀ a b, realPartRealize j (G' a b) = F a b := fun a b => by
    rw [realPartRealize_apply]
    change (j (G a b)).re = F a b
    rw [hG]; exact Complex.ofReal_re _
  have hinj := realPartRealize_injective j
  have hsymm' : ∀ a b, G' a b = G' b a := fun a b => hinj (by rw [hre, hre, hsymm])
  have hne : ∀ a b, 0 < F a b → G' a b ≠ 0 := fun a b h h0 => by
    have := hre a b
    rw [h0, map_zero] at this
    linarith
  have hmem : s ∈ symmetricSupportComponent G' r := Relation.ReflTransGen.single (hne r s hrs)
  have hroot := symmetricSupportComponent_root G' r
  have hminor' : G' r r * G' s s - G' r s * G' s r ≠ 0 := by
    intro h0
    have := congrArg (realPartRealize j) h0
    rw [map_sub, map_mul, map_mul, hre, hre, hre, hre, map_zero] at this
    linarith
  have hbad := symmetricSupport_nonbipartite_rankTwo_of_diagonal_minor G' r r s r s
    (hne r r hrr) hroot hmem hroot hmem hminor'
  have hQ : GraphMatrixStructuredTuringHard (Q.graphDomain n) G' :=
    bgRealizedAdaptiveHardSource_core Q G' (realPartRealize j) hinj hsymm'
      (fun a b => le_of_le_of_eq (hnonneg a b) (hre a b).symm) r hbad
  exact graphMatrixStructuredTuringHard_of_embeddedSource (Q.graphDomain n) (P.graphDomain n)
    (realPart j).val G' hQ

end SymPlGH.Paper.AllGraphs
