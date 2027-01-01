module

public import SymPlGH.Evaluation.Odd.Fine.FlatCornerClosures
public import SymPlGH.Evaluation.Odd.Chains.BimRange
public import SymPlGH.Evaluation.Odd.Structure.RangeFrobeniusPull
public import SymPlGH.Evaluation.Odd.Chains.ReadWords

@[expose] public section

attribute [local simp] Function.swap

/-!
# Equal closures of a standard range Frobenius cup on the corner of a central projection (Lemma 15.17)

Lemma 15.17 (the squared norm of the whole unit is the dimension and the form is
standard; both traces of a morphism are endomorphisms of the unit, scalars on the component, so they agree).

For a range Frobenius algebra `B` on a bimodule `M` over the reference whose flat unit has squared norm the trace of
the flat projection (`RangeFlatStandard`), pulled back to the range bimodule of its projection (`BimCat.rangeObj`) it
is a special dagger Frobenius algebra with a standard flat unit, and its cup closures are those of `B`:

* `rangeClosures_eq_of_flatStandard`: **for a nonzero central projection `o` acting equally on both sides of `M`, if
  the two closures of an arrow `g` on the cup of `B`, cut by `o`, are `c • o` and `c' • o`, then `c = c'`**
  (`cornerClosures_eq_of_flatStandard` on the range);
* `wordsFlatRange`: a range Frobenius algebra of words read in the bimodules, as a range Frobenius algebra of
  bimodules; `wordsCutClosures_of_flatStandard`: **for such an algebra with a standard flat unit and a
  self-adjoint idempotent closed arrow `o` acting equally on both sides, closures that are multiples of `o` after the
  cut have equal cuts.**
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Decision.Spaces.Pair (lact ract lact_natural ract_natural)
open SymPlGH.Evaluation.Odd.Structure SymPlGH.ComplexDagger SymPlGH.CompactOpening

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

set_option hygiene false in
local notation "adjB" => (bimMonoidalDagger (F := F)).adjoint

/-- **The flat unit of a range Frobenius algebra on a bimodule is standard**: the image of `1_K` has squared norm
the trace of the flat projection. -/
def RangeFlatStandard {M : BimCat F} (B : RangeFrobenius (bimMonoidalDagger (F := F)) M) : Prop :=
  ((mat B.unit * refOne F)ᴴ * (mat B.unit * refOne F)) () () = (mat B.e).trace

/-- The closures of the cup of a range Frobenius algebra are those of its pull-back to an isometry onto its
range, at the compressed arrow. -/
theorem rangePull_closures {M R : BimCat F} (B : RangeFrobenius (bimMonoidalDagger (F := F)) M) (ι : R ⟶ M)
    (hιe : adjB ι ≫ ι = B.e) (g : M ⟶ M) :
    ((B.unit ≫ adjB ι) ≫ adjB ((ι ⊗ₘ ι) ≫ B.mul ≫ adjB ι)) ≫ (R ◁ (ι ≫ g ≫ adjB ι)) ≫
        adjB ((B.unit ≫ adjB ι) ≫ adjB ((ι ⊗ₘ ι) ≫ B.mul ≫ adjB ι)) =
      (B.unit ≫ adjB B.mul) ≫ (M ◁ g) ≫ adjB (B.unit ≫ adjB B.mul) ∧
    ((B.unit ≫ adjB ι) ≫ adjB ((ι ⊗ₘ ι) ≫ B.mul ≫ adjB ι)) ≫ ((ι ≫ g ≫ adjB ι) ▷ R) ≫
        adjB ((B.unit ≫ adjB ι) ≫ adjB ((ι ⊗ₘ ι) ≫ B.mul ≫ adjB ι)) =
      (B.unit ≫ adjB B.mul) ≫ (g ▷ M) ≫ adjB (B.unit ≫ adjB B.mul) := by
  have hm' : B.e ≫ adjB B.mul ≫ (B.e ⊗ₘ B.e) = adjB B.mul := by
    have h := congrArg adjB B.mul_supp
    rw [(bimMonoidalDagger (F := F)).adjoint_comp, (bimMonoidalDagger (F := F)).adjoint_comp,
      DaggerKaroubi.adjoint_tensor (bimMonoidalDagger (F := F)), B.e_adj] at h
    simpa only [Category.assoc] using h
  have hce : (B.unit ≫ adjB B.mul) ≫ (B.e ⊗ₘ B.e) = B.unit ≫ adjB B.mul := by
    calc (B.unit ≫ adjB B.mul) ≫ (B.e ⊗ₘ B.e) = B.unit ≫ (B.e ≫ adjB B.mul ≫ (B.e ⊗ₘ B.e)) := by
          rw [← Category.assoc B.unit B.e, B.unit_supp, Category.assoc]
      _ = B.unit ≫ adjB B.mul := by rw [hm']
  have hce' : (B.e ⊗ₘ B.e) ≫ adjB (B.unit ≫ adjB B.mul) = adjB (B.unit ≫ adjB B.mul) := by
    have h := congrArg adjB hce
    rw [(bimMonoidalDagger (F := F)).adjoint_comp, DaggerKaroubi.adjoint_tensor (bimMonoidalDagger (F := F)),
      B.e_adj] at h
    exact h
  have hcup : (B.unit ≫ adjB ι) ≫ adjB ((ι ⊗ₘ ι) ≫ B.mul ≫ adjB ι) =
      (B.unit ≫ adjB B.mul) ≫ (adjB ι ⊗ₘ adjB ι) := by
    simp only [(bimMonoidalDagger (F := F)).adjoint_comp, DaggerKaroubi.adjoint_tensor (bimMonoidalDagger (F := F)),
      (bimMonoidalDagger (F := F)).adjoint_adjoint, Category.assoc]
    rw [reassoc_of% hιe, reassoc_of% B.unit_supp]
  have hcap : adjB ((B.unit ≫ adjB B.mul) ≫ (adjB ι ⊗ₘ adjB ι)) = (ι ⊗ₘ ι) ≫ adjB (B.unit ≫ adjB B.mul) := by
    rw [(bimMonoidalDagger (F := F)).adjoint_comp, DaggerKaroubi.adjoint_tensor (bimMonoidalDagger (F := F)),
      (bimMonoidalDagger (F := F)).adjoint_adjoint]
  rw [hcup, hcap]
  set cupB := B.unit ≫ adjB B.mul with hcupB
  set capB := adjB cupB with hcapB
  have key : ∀ h₁ h₂ : M ⟶ M, cupB ≫ (h₁ ⊗ₘ h₂) ≫ capB =
      cupB ≫ ((B.e ≫ h₁ ≫ B.e) ⊗ₘ (B.e ≫ h₂ ≫ B.e)) ≫ capB := by
    intro h₁ h₂
    calc cupB ≫ (h₁ ⊗ₘ h₂) ≫ capB = (cupB ≫ (B.e ⊗ₘ B.e)) ≫ (h₁ ⊗ₘ h₂) ≫ ((B.e ⊗ₘ B.e) ≫ capB) := by
          rw [hce, hce']
      _ = _ := by simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  constructor
  · rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom]
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp]
    simp only [reassoc_of% hιe, hιe]
    rw [key B.e, key (𝟙 M) g]
    simp only [Category.assoc, Category.id_comp, reassoc_of% B.e_idem, B.e_idem]
  · rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id]
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp]
    simp only [reassoc_of% hιe, hιe]
    rw [key _ B.e, key g (𝟙 M)]
    simp only [Category.assoc, Category.id_comp, reassoc_of% B.e_idem, B.e_idem]

/-- **The two closures of a standard range cup cut by a central projection agree when they are multiples of it**
(Lemma 15.17 proof). -/
theorem rangeClosures_eq_of_flatStandard {M : BimCat F} (B : RangeFrobenius (bimMonoidalDagger (F := F)) M)
    (hstd : RangeFlatStandard B) {o : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)} (hidem : o ≫ o = o)
    (hsa : (bimMonoidalDagger (F := F)).adjoint o = o) (ho : o ≠ 0) (hV : lact o M = ract o M) (g : M ⟶ M)
    {c c' : ℂ}
    (hc : o ≫ (B.unit ≫ (bimMonoidalDagger (F := F)).adjoint B.mul) ≫ (M ◁ g) ≫
      (bimMonoidalDagger (F := F)).adjoint (B.unit ≫ (bimMonoidalDagger (F := F)).adjoint B.mul) = c • o)
    (hc' : o ≫ (B.unit ≫ (bimMonoidalDagger (F := F)).adjoint B.mul) ≫ (g ▷ M) ≫
      (bimMonoidalDagger (F := F)).adjoint (B.unit ≫ (bimMonoidalDagger (F := F)).adjoint B.mul) = c' • o) :
    c = c' := by
  set ι := rangeι B.e B.e_idem B.e_adj with hιdef
  have hιι : ι ≫ adj ι = 𝟙 _ := rangeι_iso B.e B.e_idem B.e_adj
  have hιe : adj ι ≫ ι = B.e := rangeι_range B.e B.e_idem B.e_adj
  have h1 : B.e ≫ (bimMonoidalDagger (F := F)).adjoint ι ≫ ι = B.e := by
    change B.e ≫ adj ι ≫ ι = B.e
    rw [hιe, B.e_idem]
  have h2 : (bimMonoidalDagger (F := F)).adjoint ι ≫ ι ≫ B.e = B.e := by
    change adj ι ≫ ι ≫ B.e = B.e
    rw [← Category.assoc, hιe, B.e_idem]
  set P := B.pull ι h1 h2 with hPdef
  have hPe : P.e = 𝟙 _ := by
    change ι ≫ B.e ≫ adj ι = _
    calc ι ≫ B.e ≫ adj ι = ι ≫ (adj ι ≫ ι) ≫ adj ι := by rw [hιe]
      _ = 𝟙 _ := by simp only [Category.assoc]; rw [reassoc_of% hιι, hιι]
  have hR : lact o (BimCat.rangeObj B.e B.e_idem B.e_adj) = ract o (BimCat.rangeObj B.e B.e_idem B.e_adj) := by
    have hl : lact o (BimCat.rangeObj B.e B.e_idem B.e_adj) = ι ≫ lact o M ≫ adj ι := by
      rw [← reassoc_of% (lact_natural o ι), hιι, Category.comp_id]
    have hr : ract o (BimCat.rangeObj B.e B.e_idem B.e_adj) = ι ≫ ract o M ≫ adj ι := by
      rw [← reassoc_of% (ract_natural o ι), hιι, Category.comp_id]
    rw [hl, hr, hV]
  have hstdP : FlatStandard P.unit := by
    unfold FlatStandard
    change ((mat (B.unit ≫ adj ι) * refOne F)ᴴ * (mat (B.unit ≫ adj ι) * refOne F)) () () = _
    have hvv : mat ι * (mat ι)ᴴ = mat B.e := by
      have e := congrArg mat hιe
      simpa only [mat_comp, mat_adj] using e
    have hvi : (mat ι)ᴴ * mat ι = 1 := by
      have e := congrArg mat hιι
      simpa only [mat_comp, mat_adj, mat_id] using e
    have heu : mat B.e * mat B.unit = mat B.unit := by
      have e := congrArg mat B.unit_supp
      simpa only [mat_comp] using e
    rw [mat_comp, mat_adj, Matrix.mul_assoc, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (mat ι), hvv, ← Matrix.mul_assoc (mat B.e), heu]
    rw [hstd, ← hvv, Matrix.trace_mul_comm, hvi, Matrix.trace_one]
  obtain ⟨eL, eR⟩ := rangePull_closures B ι hιe g
  have hcP : o ≫ (P.unit ≫ (bimMonoidalDagger (F := F)).adjoint P.mul) ≫
      ((BimCat.rangeObj B.e B.e_idem B.e_adj) ◁ (ι ≫ g ≫ adj ι)) ≫
      (bimMonoidalDagger (F := F)).adjoint (P.unit ≫ (bimMonoidalDagger (F := F)).adjoint P.mul) = c • o := by
    rw [← hc]
    exact congrArg (o ≫ ·) eL
  have hcP' : o ≫ (P.unit ≫ (bimMonoidalDagger (F := F)).adjoint P.mul) ≫
      ((ι ≫ g ≫ adj ι) ▷ (BimCat.rangeObj B.e B.e_idem B.e_adj)) ≫
      (bimMonoidalDagger (F := F)).adjoint (P.unit ≫ (bimMonoidalDagger (F := F)).adjoint P.mul) = c' • o := by
    rw [← hc']
    exact congrArg (o ≫ ·) eR
  exact cornerClosures_eq_of_flatStandard P.mul P.unit P.mul_assoc (P.unit_mul.trans hPe) (P.mul_unit.trans hPe)
    (P.special.trans hPe) P.frobenius hstdP hidem hsa ho hR (ι ≫ g ≫ adj ι) hcP hcP'

section Words

variable {L : Type} {read : L → BimCat F}

/-- **A range Frobenius algebra of words read in the bimodules**, as a range Frobenius algebra of bimodules. -/
def wordsFlatRange {H : ReadWords.Words read}
    (B : RangeFrobenius (ReadWords.dagger read (bimMonoidalDagger (F := F))) H) :
    RangeFrobenius (bimMonoidalDagger (F := F)) (SymPlGH.Decision.Spaces.Words.real read H) where
  e := B.e.hom
  e_idem := by have h := congrArg InducedCategory.Hom.hom B.e_idem; exact h
  e_adj := by have h := congrArg InducedCategory.Hom.hom B.e_adj; exact h
  mul := B.mul.hom
  mul_supp := by have h := congrArg InducedCategory.Hom.hom B.mul_supp; exact h
  unit := B.unit.hom
  unit_supp := by have h := congrArg InducedCategory.Hom.hom B.unit_supp; exact h
  mul_assoc := by have h := congrArg InducedCategory.Hom.hom B.mul_assoc; exact h
  unit_mul := by have h := congrArg InducedCategory.Hom.hom B.unit_mul; exact h
  mul_unit := by have h := congrArg InducedCategory.Hom.hom B.mul_unit; exact h
  special := by have h := congrArg InducedCategory.Hom.hom B.special; exact h
  frobenius := by have h := congrArg InducedCategory.Hom.hom B.frobenius; exact h

/-- **Cut closures of a standard range cup of words agree** (Section 15): for a self-adjoint
idempotent closed arrow `o` of the words acting equally on both sides of the range, if the two closures of `g`, cut by
`o`, are `c • o` and `c' • o`, then the two cut closures agree. -/
theorem wordsCutClosures_of_flatStandard {H : ReadWords.Words read}
    (B : RangeFrobenius (ReadWords.dagger read (bimMonoidalDagger (F := F))) H)
    (hstd : RangeFlatStandard (wordsFlatRange B))
    {o : 𝟙_ (ReadWords.Words read) ⟶ 𝟙_ (ReadWords.Words read)} (hidem : o ≫ o = o)
    (hsa : (ReadWords.dagger read (bimMonoidalDagger (F := F))).adjoint o = o) (hV : lact o H = ract o H)
    (g : H ⟶ H) {c c' : ℂ}
    (hc : o ≫ (B.unit ≫ (ReadWords.dagger read (bimMonoidalDagger (F := F))).adjoint B.mul) ≫ (H ◁ g) ≫
      (ReadWords.dagger read (bimMonoidalDagger (F := F))).adjoint
        (B.unit ≫ (ReadWords.dagger read (bimMonoidalDagger (F := F))).adjoint B.mul) = c • o)
    (hc' : o ≫ (B.unit ≫ (ReadWords.dagger read (bimMonoidalDagger (F := F))).adjoint B.mul) ≫ (g ▷ H) ≫
      (ReadWords.dagger read (bimMonoidalDagger (F := F))).adjoint
        (B.unit ≫ (ReadWords.dagger read (bimMonoidalDagger (F := F))).adjoint B.mul) = c' • o) :
    o ≫ (B.unit ≫ (ReadWords.dagger read (bimMonoidalDagger (F := F))).adjoint B.mul) ≫ (H ◁ g) ≫
      (ReadWords.dagger read (bimMonoidalDagger (F := F))).adjoint
        (B.unit ≫ (ReadWords.dagger read (bimMonoidalDagger (F := F))).adjoint B.mul) =
    o ≫ (B.unit ≫ (ReadWords.dagger read (bimMonoidalDagger (F := F))).adjoint B.mul) ≫ (g ▷ H) ≫
      (ReadWords.dagger read (bimMonoidalDagger (F := F))).adjoint
        (B.unit ≫ (ReadWords.dagger read (bimMonoidalDagger (F := F))).adjoint B.mul) := by
  by_cases ho : o = 0
  · subst ho
    rw [Limits.zero_comp, Limits.zero_comp]
  have ho' : o.hom ≠ 0 := fun h0 => ho (InducedCategory.hom_ext h0)
  have hi0 : o.hom ≫ o.hom = o.hom := congrArg InducedCategory.Hom.hom hidem
  have hs0 : (bimMonoidalDagger (F := F)).adjoint o.hom = o.hom := congrArg InducedCategory.Hom.hom hsa
  have hV0 : lact o.hom (SymPlGH.Decision.Spaces.Words.real read H) =
      ract o.hom (SymPlGH.Decision.Spaces.Words.real read H) := congrArg InducedCategory.Hom.hom hV
  have hc0 := congrArg InducedCategory.Hom.hom hc
  have hc1 := congrArg InducedCategory.Hom.hom hc'
  have hcc : c = c' :=
    rangeClosures_eq_of_flatStandard (wordsFlatRange B) hstd hi0 hs0 ho' hV0 g.hom hc0 hc1
  rw [hc, hc', hcc]

end Words

end SymPlGH.Evaluation.Odd.Fine
