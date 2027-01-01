module

public import SymPlGH.Evaluation.Odd.Overlap.Collection

/-!
# Admitting the zero tensor

Section 12: the zero tensor, and the zero table of each signature, are admitted throughout.

`ActualCollection.withZero C`: the members of `C` together with the zero tensors; the closure
properties hold because every operation sends a zero argument to zero, and the rays gain only the
zero ray.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace ActualCollection

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- The site Kronecker product with zero on the left is zero. -/
theorem siteKron_zero_left {X Y X' Y' : List (Fin S.types)} (g : SiteTensor L S X' Y') :
    siteKron (0 : SiteTensor L S X Y) g = 0 := by
  ext y x; simp [siteKron]

/-- The site Kronecker product with zero on the right is zero. -/
theorem siteKron_zero_right {X Y X' Y' : List (Fin S.types)} (f : SiteTensor L S X Y) :
    siteKron f (0 : SiteTensor L S X' Y') = 0 := by
  ext y x; simp [siteKron]

/-- Composing with zero gives zero. -/
theorem siteTensor_mul_zero {X Y Z : List (Fin S.types)} (g : SiteTensor L S Y Z) :
    g * (0 : SiteTensor L S X Y) = 0 := by
  ext z x
  change ∑ y, g z y * (0 : SiteTensor L S X Y) y x = 0
  simp

/-- Zero composed with anything is zero. -/
theorem siteTensor_zero_mul {X Y Z : List (Fin S.types)} (f : SiteTensor L S X Y) :
    (0 : SiteTensor L S Y Z) * f = 0 := by
  ext z x
  change ∑ y, (0 : SiteTensor L S Y Z) z y * f y x = 0
  simp

/-- **The collection with the zero tensors admitted.** -/
def withZero (C : ActualCollection L S conj) : ActualCollection L S conj where
  actual X Y := C.actual X Y ∪ {0}
  conj_embedding := C.conj_embedding
  id_mem X := Or.inl (C.id_mem X)
  comp_mem f g hf hg := by
    rcases hf with hf | hf
    · rcases hg with hg | hg
      · exact Or.inl (C.comp_mem f g hf hg)
      · right; rw [Set.mem_singleton_iff.mp hg, siteTensor_zero_mul]; rfl
    · right; rw [Set.mem_singleton_iff.mp hf, siteTensor_mul_zero]; rfl
  tensor_mem f g hf hg := by
    rcases hf with hf | hf
    · rcases hg with hg | hg
      · exact Or.inl (C.tensor_mem f g hf hg)
      · right; rw [Set.mem_singleton_iff.mp hg, siteKron_zero_right]; rfl
    · right; rw [Set.mem_singleton_iff.mp hf, siteKron_zero_left]; rfl
  adj_mem f hf := by
    rcases hf with hf | hf
    · exact Or.inl (C.adj_mem f hf)
    · right; rw [Set.mem_singleton_iff.mp hf]; ext; simp [siteAdj]
  smul_mem c f hc hf := by
    rcases hf with hf | hf
    · exact Or.inl (C.smul_mem c f hc hf)
    · right; rw [Set.mem_singleton_iff.mp hf, smul_zero]; rfl
  swap_mem t t' := Or.inl (C.swap_mem t t')
  mul_mem t := Or.inl (C.mul_mem t)
  unit_mem t := Or.inl (C.unit_mem t)
  trace_mem t := Or.inl (C.trace_mem t)
  even f hf := by
    rcases hf with hf | hf
    · exact C.even f hf
    · rw [Set.mem_singleton_iff.mp hf]
      ext y x
      change ∑ w, (0 : SiteTensor L S _ _) y w * (parityOp _ : SiteTensor L S _ _) w x =
        ∑ w, (parityOp _ : SiteTensor L S _ _) y w * (0 : SiteTensor L S _ _) w x
      simp
  finite X Y := by
    rw [Set.image_union]
    exact (C.finite X Y).union (Set.toFinite _)

end ActualCollection

end SymPlGH.Evaluation.Odd.Overlap
