module

public import SymPlGH.Evaluation.Odd.Fine.RefChainNaturalWire

/-!
# The naturality of a realized map from generators of the target reference (Lemma 15.16)

Lemma 15.16 (the structural maps lift to the transported objects naturally for the passages),
Lemmas 15.17 and 13.19.

The elements of the target reference for which a realized map is natural form a subalgebra
(`RefChain.naturalSubalgebra`), and an element is in it as soon as the naturality holds on the range of the column
chain (`RefChain.mem_naturalSubalgebra_of_wire`). For passages tied by the chain to passages of the old reference
(`cY (K ⊗ 1) = (1 ⊗ K) cY'`), the image `K a` of an element of the old reference acts on the range of the chain as the
old element acts (`RefChain.openedRight_chain`, by `R'_(K a) K = K R_a`); so a map of the openings over the old
reference that is natural for the old passages realizes to a map natural for the images of the old reference
(`RefChain.mem_naturalSubalgebra_old`), and it is natural for all of the target reference as soon as it is natural on
the range of the chain for a set of elements generating the target reference together with these images
(`RefChain.natural_of_generators`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

namespace RefChain

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {k' : ℕ} {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ}
  (C : RefChain R m' η')
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {cY : Matrix (Y × Fin k') (Fin k' × Y) ℂ} {cZ : Matrix (Z × Fin k') (Fin k' × Z) ℂ}
  (cYu : cYᴴ * cY = 1) (cYu' : cY * cYᴴ = 1)
  (passY : ∀ y' v x y'' y, ∑ t, cY (y', v) (t, y) * m' t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, cY (y₁, s) (y'', y) * cY (y', t) (x, y₁) * m' v (t, s))
  (cZu : cZᴴ * cZ = 1) (cZu' : cZ * cZᴴ = 1)
  (passZ : ∀ y' v x y'' y, ∑ t, cZ (y', v) (t, y) * m' t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, cZ (y₁, s) (y'', y) * cZ (y', t) (x, y₁) * m' v (t, s))
  (f : Matrix (Fin k × Z) (Fin k × Y) ℂ)

/-- **The elements of the target reference for which the realized map is natural.** -/
def naturalSubalgebra : Subalgebra ℂ (regularAlg m' C.laws) where
  carrier := {t | C.realizeMat f * openedRight m' η' cY (t : Matrix (Fin k') (Fin k') ℂ) =
    openedRight m' η' cZ (t : Matrix (Fin k') (Fin k') ℂ) * C.realizeMat f}
  mul_mem' {a b} ha hb := by
    change C.realizeMat f * openedRight m' η' cY ((a : Matrix (Fin k') (Fin k') ℂ) * b) =
      openedRight m' η' cZ ((a : Matrix (Fin k') (Fin k') ℂ) * b) * C.realizeMat f
    change C.realizeMat f * openedRight m' η' cY (a : Matrix (Fin k') (Fin k') ℂ) =
      openedRight m' η' cZ (a : Matrix (Fin k') (Fin k') ℂ) * C.realizeMat f at ha
    change C.realizeMat f * openedRight m' η' cY (b : Matrix (Fin k') (Fin k') ℂ) =
      openedRight m' η' cZ (b : Matrix (Fin k') (Fin k') ℂ) * C.realizeMat f at hb
    rw [openedRight_mul C.laws cYu' a.2, openedRight_mul C.laws cZu' a.2, ← Matrix.mul_assoc, hb,
      Matrix.mul_assoc, ha, ← Matrix.mul_assoc]
  add_mem' {a b} ha hb := by
    change C.realizeMat f * openedRight m' η' cY ((a : Matrix (Fin k') (Fin k') ℂ) + b) =
      openedRight m' η' cZ ((a : Matrix (Fin k') (Fin k') ℂ) + b) * C.realizeMat f
    change C.realizeMat f * openedRight m' η' cY (a : Matrix (Fin k') (Fin k') ℂ) =
      openedRight m' η' cZ (a : Matrix (Fin k') (Fin k') ℂ) * C.realizeMat f at ha
    change C.realizeMat f * openedRight m' η' cY (b : Matrix (Fin k') (Fin k') ℂ) =
      openedRight m' η' cZ (b : Matrix (Fin k') (Fin k') ℂ) * C.realizeMat f at hb
    rw [openedRight_add, openedRight_add, Matrix.mul_add, Matrix.add_mul, ha, hb]
  algebraMap_mem' c := by
    change C.realizeMat f * openedRight m' η' cY (algebraMap ℂ (Matrix (Fin k') (Fin k') ℂ) c) =
      openedRight m' η' cZ (algebraMap ℂ (Matrix (Fin k') (Fin k') ℂ) c) * C.realizeMat f
    rw [Algebra.algebraMap_eq_smul_one, openedRight_smul, openedRight_smul, openedRight_one C.laws cYu,
      openedRight_one C.laws cZu, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

include cYu cYu' passY cZu cZu' passZ in
/-- **An element is in the natural subalgebra as soon as the naturality holds on the range of the chain.** -/
theorem mem_naturalSubalgebra_of_wire {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : LeftLin (F.compMulOf sort R.ι) f)
    (t : regularAlg m' C.laws)
    (h : C.realizeMat f * openedRight m' η' cY (t : Matrix (Fin k') (Fin k') ℂ) * (C.K ⊗ₖ (1 : Matrix Y Y ℂ)) =
      openedRight m' η' cZ (t : Matrix (Fin k') (Fin k') ℂ) * (C.K ⊗ₖ (1 : Matrix Z Z ℂ)) * f) :
    t ∈ C.naturalSubalgebra cYu cYu' cZu cZu' f := by
  have hA : LeftLin m' (C.realizeMat f * openedRight m' η' cY (t : Matrix (Fin k') (Fin k') ℂ) -
      openedRight m' η' cZ (t : Matrix (Fin k') (Fin k') ℂ) * C.realizeMat f) :=
    leftLin_sub (leftLin_mul (leftLin_openedRight C.laws cYu cYu' passY _) (C.leftLin_realizeMat f))
      (leftLin_mul (C.leftLin_realizeMat f) (leftLin_openedRight C.laws cZu cZu' passZ _))
  have h0 : (C.realizeMat f * openedRight m' η' cY (t : Matrix (Fin k') (Fin k') ℂ) -
      openedRight m' η' cZ (t : Matrix (Fin k') (Fin k') ℂ) * C.realizeMat f) * (C.K ⊗ₖ (1 : Matrix Y Y ℂ)) = 0 := by
    rw [Matrix.sub_mul, h, Matrix.mul_assoc (openedRight m' η' cZ _) (C.realizeMat f), C.realizeMat_wire hf,
      ← Matrix.mul_assoc, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_leftLin_wire C.laws C.K C.unit hA h0)

/-- **The image of an element of the old reference in the target reference**: the left multiplication by `K a` for
the column `a = s η` of the element. -/
def oldImage (s : regularAlg (F.compMulOf sort R.ι) R.specialDaggerFrobenius) : regularAlg m' C.laws :=
  ⟨frobeniusLeftAction m' (C.K * ((s : Matrix (Fin k) (Fin k) ℂ) * R.unitCol)),
    frobeniusLeftAction_intertwines _ _ C.laws.assoc⟩

include cYu in
/-- **The image of an old element acts on the range of the chain as the old element**, for passages tied by the
chain. -/
theorem openedRight_chain {cY' : Matrix (Y × Fin k) (Fin k × Y) ℂ} (cY'u' : cY' * cY'ᴴ = 1)
    (tie : cY * (C.K ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ C.K) * cY')
    (s : regularAlg (F.compMulOf sort R.ι) R.specialDaggerFrobenius) :
    openedRight m' η' cY ((C.oldImage s : regularAlg m' C.laws) : Matrix (Fin k') (Fin k') ℂ) *
        (C.K ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (C.K ⊗ₖ (1 : Matrix Y Y ℂ)) *
        openedRight (F.compMulOf sort R.ι) R.unitCol cY' (s : Matrix (Fin k) (Fin k) ℂ) := by
  have hη : frobeniusLeftAction m' (C.K * ((s : Matrix (Fin k) (Fin k) ℂ) * R.unitCol)) * η' =
      C.K * ((s : Matrix (Fin k) (Fin k) ℂ) * R.unitCol) := by
    rw [frobeniusLeftAction_at_unit m' _ η' 1 C.laws.rightUnit, Matrix.one_mul]
  have hadj : cYᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ C.K) = (C.K ⊗ₖ (1 : Matrix Y Y ℂ)) * cY'ᴴ := by
    calc cYᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ C.K) = cYᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ C.K) * cY') * cY'ᴴ := by
          simp only [Matrix.mul_assoc, cY'u', Matrix.mul_one]
      _ = (C.K ⊗ₖ (1 : Matrix Y Y ℂ)) * cY'ᴴ := by
          rw [← tie, ← Matrix.mul_assoc, cYu, Matrix.one_mul]
  have hR : ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight m' (C.K * ((s : Matrix (Fin k) (Fin k) ℂ) * R.unitCol))) *
      ((1 : Matrix Y Y ℂ) ⊗ₖ C.K) = ((1 : Matrix Y Y ℂ) ⊗ₖ C.K) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight (F.compMulOf sort R.ι) ((s : Matrix (Fin k) (Fin k) ℂ) * R.unitCol)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      frobRight_col C.K C.mul]
  unfold openedRight
  change cYᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight m' (frobeniusLeftAction m'
      (C.K * ((s : Matrix (Fin k) (Fin k) ℂ) * R.unitCol)) * η')) * cY * (C.K ⊗ₖ (1 : Matrix Y Y ℂ)) = _
  rw [hη, Matrix.mul_assoc, tie, ← Matrix.mul_assoc, Matrix.mul_assoc cYᴴ, hR, ← Matrix.mul_assoc, hadj]
  simp only [Matrix.mul_assoc]

include cYu cYu' passY cZu cZu' passZ in
/-- **A map natural for the old passages realizes to a map natural for the images of the old reference.** -/
theorem mem_naturalSubalgebra_old {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : LeftLin (F.compMulOf sort R.ι) f)
    {cY' : Matrix (Y × Fin k) (Fin k × Y) ℂ} {cZ' : Matrix (Z × Fin k) (Fin k × Z) ℂ} (cY'u' : cY' * cY'ᴴ = 1)
    (cZ'u' : cZ' * cZ'ᴴ = 1) (tieY : cY * (C.K ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ C.K) * cY')
    (tieZ : cZ * (C.K ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ C.K) * cZ')
    (s : regularAlg (F.compMulOf sort R.ι) R.specialDaggerFrobenius)
    (hs : f * openedRight (F.compMulOf sort R.ι) R.unitCol cY' (s : Matrix (Fin k) (Fin k) ℂ) =
      openedRight (F.compMulOf sort R.ι) R.unitCol cZ' (s : Matrix (Fin k) (Fin k) ℂ) * f) :
    C.oldImage s ∈ C.naturalSubalgebra cYu cYu' cZu cZu' f := by
  refine C.mem_naturalSubalgebra_of_wire cYu cYu' passY cZu cZu' passZ hf _ ?_
  rw [Matrix.mul_assoc, C.openedRight_chain cYu cY'u' tieY, ← Matrix.mul_assoc, C.realizeMat_wire hf,
    C.openedRight_chain cZu cZ'u' tieZ, Matrix.mul_assoc, Matrix.mul_assoc, hs]

include cYu cYu' passY cZu cZu' passZ in
/-- **The naturality of a realized map from generators** (Lemma 15.16): a map of the openings over the old reference
natural for passages tied by the chain to the passages of the target reference realizes to a natural map as soon as
the naturality holds on the range of the chain for a set of elements generating the target reference together with
the images of the old reference. -/
theorem natural_of_generators {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : LeftLin (F.compMulOf sort R.ι) f)
    {cY' : Matrix (Y × Fin k) (Fin k × Y) ℂ} {cZ' : Matrix (Z × Fin k) (Fin k × Z) ℂ} (cY'u' : cY' * cY'ᴴ = 1)
    (cZ'u' : cZ' * cZ'ᴴ = 1) (tieY : cY * (C.K ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ C.K) * cY')
    (tieZ : cZ * (C.K ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ C.K) * cZ')
    (hold : ∀ s : regularAlg (F.compMulOf sort R.ι) R.specialDaggerFrobenius,
      f * openedRight (F.compMulOf sort R.ι) R.unitCol cY' (s : Matrix (Fin k) (Fin k) ℂ) =
        openedRight (F.compMulOf sort R.ι) R.unitCol cZ' (s : Matrix (Fin k) (Fin k) ℂ) * f)
    (S : Set (regularAlg m' C.laws)) (hgen : Algebra.adjoin ℂ (Set.range C.oldImage ∪ S) = ⊤)
    (hS : ∀ t ∈ S, C.realizeMat f * openedRight m' η' cY (t : Matrix (Fin k') (Fin k') ℂ) *
        (C.K ⊗ₖ (1 : Matrix Y Y ℂ)) =
      openedRight m' η' cZ (t : Matrix (Fin k') (Fin k') ℂ) * (C.K ⊗ₖ (1 : Matrix Z Z ℂ)) * f) :
    C.Natural cY cZ f := by
  intro t
  have hle : Algebra.adjoin ℂ (Set.range C.oldImage ∪ S) ≤ C.naturalSubalgebra cYu cYu' cZu cZu' f := by
    apply Algebra.adjoin_le
    rintro x (⟨s, rfl⟩ | hx)
    · exact C.mem_naturalSubalgebra_old cYu cYu' passY cZu cZu' passZ hf cY'u' cZ'u' tieY tieZ s (hold s)
    · exact C.mem_naturalSubalgebra_of_wire cYu cYu' passY cZu cZu' passZ hf x (hS x hx)
  exact hle (hgen ▸ Algebra.mem_top)

end RefChain

end SymPlGH.Evaluation.Odd.Fine
