module

public import SymPlGH.Evaluation.Odd.Chains.BalancedIso
public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal
public import SymPlGH.Core.CarrierPassageTensorBlocks

@[expose] public section

attribute [local simp] Function.swap

/-!
# Passages of probes transported to the bimodules of the balanced product

A family of probes (indexed by `Ix`, the probe `i` with basis `U i`) passes coordinates `W` by matrices
`W × U i → U i × W` (`ProbeFamily`). A matrix between two such coordinates is natural for the probes when it
intertwines every block of every passage (`SHom`); natural maps compose, tensor (for the successive passages through
a Kronecker product) and, for families with self-adjoint blocks, have natural adjoints.

A bimodule `M` over the reference is charted for the probes by a unitary isomorphism `M ≅ O` onto a bimodule `O` with
a family of passages through its coordinates (`ProbeChart`), and a map of bimodules is natural for the probes when
its matrix, read through the charts, is (`SNat`). A chart of the balanced product of two charted bimodules is given
by a join (`ProbeJoin`): a balanced coisometry `T` from the Kronecker coordinates of the two targets onto a third
bimodule, natural for the probes in both directions, whose isomorphism has the matrix `T E`, `E` the balanced
coordinates.

* `SNat.id`, `SNat.comp`, `SNat.adjoint`, `SNat.congr`: identities, composites, adjoints and equal maps;
* `ProbeJoin.chart`: the chart of `M ⊗ N` from charts of `M` and `N` and a join;
* `SNat.tensorHom`, `SNat.whiskerLeft`, `SNat.whiskerRight`: **the balanced product of natural maps is natural**,
  read through the joins: the balanced coordinates are cancelled by the balanced coisometries, leaving
  `T' (f ⊗ g) Tᴴ`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

section Probes

variable {Ix : Type} (U : Ix → Type) [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]

/-- **The passages of a family of probes through coordinates `W`.** -/
abbrev ProbeFamily (W : Type) := ∀ i, Matrix (W × U i) (U i × W) ℂ

variable {U}

/-- The successive passages of the probes through a Kronecker product of coordinates. -/
def ProbeFamily.tensor {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (A : ProbeFamily U X) (B : ProbeFamily U Y) : ProbeFamily U (X × Y) :=
  fun i => successiveCarrierPassage (A i) (B i)

/-- **A matrix natural for the passages of the probes**: it intertwines every block of every passage. -/
def SHom {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (A : ProbeFamily U X) (B : ProbeFamily U Y) (M : Matrix Y X ℂ) : Prop :=
  ∀ i a b, passageBlock (B i) a b * M = M * passageBlock (A i) a b

/-- The blocks of every passage are self-adjoint. -/
def ProbeFamily.Herm {X : Type} [Fintype X] [DecidableEq X] (A : ProbeFamily U X) : Prop :=
  ∀ i a b, (passageBlock (A i) a b)ᴴ = passageBlock (A i) a b

namespace SHom

variable {X Y Z W₁ W₂ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
  {A : ProbeFamily U X} {B : ProbeFamily U Y} {C : ProbeFamily U Z}

theorem id (A : ProbeFamily U X) : SHom A A 1 := fun _ _ _ => by rw [Matrix.mul_one, Matrix.one_mul]

theorem comp {M : Matrix Y X ℂ} {N : Matrix Z Y ℂ} (h₁ : SHom A B M) (h₂ : SHom B C N) : SHom A C (N * M) :=
  fun i a b => by rw [← Matrix.mul_assoc, h₂, Matrix.mul_assoc, h₁, Matrix.mul_assoc]

theorem smul {M : Matrix Y X ℂ} (c : ℂ) (h : SHom A B M) : SHom A B (c • M) := fun i a b => by
  rw [Matrix.mul_smul, h, Matrix.smul_mul]

theorem add {M N : Matrix Y X ℂ} (h₁ : SHom A B M) (h₂ : SHom A B N) : SHom A B (M + N) := fun i a b => by
  rw [Matrix.mul_add, Matrix.add_mul, h₁, h₂]

/-- **The adjoint of a natural map is natural**, for families with self-adjoint blocks. -/
theorem adjoint {M : Matrix Y X ℂ} (h : SHom A B M) (hA : A.Herm) (hB : B.Herm) : SHom B A Mᴴ := fun i a b => by
  have e := congrArg conjTranspose (h i a b)
  rw [conjTranspose_mul, conjTranspose_mul, hA, hB] at e
  exact e.symm

/-- **The Kronecker product of natural maps is natural** for the successive passages. -/
theorem kron {A' : ProbeFamily U W₁} {B' : ProbeFamily U W₂} {M : Matrix W₁ X ℂ} {N : Matrix W₂ Y ℂ}
    (h₁ : SHom A A' M) (h₂ : SHom B B' N) : SHom (A.tensor B) (A'.tensor B') (M ⊗ₖ N) := fun i a b => by
  simp only [ProbeFamily.tensor, passageBlock_successiveCarrierPassage]
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, h₁, h₂]

end SHom

/-- **The successive passages of families with self-adjoint blocks have self-adjoint blocks.** -/
theorem ProbeFamily.herm_tensor {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : ProbeFamily U X} {B : ProbeFamily U Y} (hA : A.Herm) (hB : B.Herm) : (A.tensor B).Herm := by
  intro i a b
  simp only [ProbeFamily.tensor, passageBlock_successiveCarrierPassage, conjTranspose_sum,
    conjTranspose_kronecker]
  exact Finset.sum_congr rfl fun h _ => by rw [hA, hB]

end Probes

section Charts

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {Ix : Type} {U : Ix → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]

variable (U) in
/-- **A chart of a bimodule for the probes**: a unitary isomorphism onto a bimodule with passages of the probes
through its coordinates. -/
structure ProbeChart (M : BimCat F) where
  O : BimCat F
  iso : M ≅ O
  unitary : BimCat.mat iso.inv = (BimCat.mat iso.hom)ᴴ
  fam : ProbeFamily U O.bim.ι

/-- **A map of bimodules natural for the probes**, read through the charts. -/
def SNat {M N : BimCat F} (A : ProbeChart U M) (B : ProbeChart U N) (f : M ⟶ N) : Prop :=
  SHom A.fam B.fam (BimCat.mat (A.iso.inv ≫ f ≫ B.iso.hom))

namespace SNat

variable {M N P : BimCat F} {A : ProbeChart U M} {B : ProbeChart U N} {C : ProbeChart U P}

theorem congr {f g : M ⟶ N} (e : f = g) (h : SNat A B f) : SNat A B g := e ▸ h

theorem id (A : ProbeChart U M) : SNat A A (𝟙 M) := by
  unfold SNat
  rw [Category.id_comp, Iso.inv_hom_id, BimCat.mat_id]
  exact SHom.id A.fam

theorem comp {f : M ⟶ N} {g : N ⟶ P} (hf : SNat A B f) (hg : SNat B C g) : SNat A C (f ≫ g) := by
  unfold SNat at *
  have e : A.iso.inv ≫ (f ≫ g) ≫ C.iso.hom = (A.iso.inv ≫ f ≫ B.iso.hom) ≫ (B.iso.inv ≫ g ≫ C.iso.hom) := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [e, BimCat.mat_comp]
  exact hf.comp hg

/-- **The adjoint of a natural map is natural**, for charts with self-adjoint blocks. -/
theorem adjoint {f : M ⟶ N} (hf : SNat A B f) (hA : A.fam.Herm) (hB : B.fam.Herm) :
    SNat B A (BimCat.adj f) := by
  unfold SNat at *
  have h := hf.adjoint hA hB
  have e : BimCat.mat (B.iso.inv ≫ BimCat.adj f ≫ A.iso.hom) = (BimCat.mat (A.iso.inv ≫ f ≫ B.iso.hom))ᴴ := by
    simp only [BimCat.mat_comp, BimCat.mat_adj, conjTranspose_mul, A.unitary, B.unitary,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e]
  exact h

end SNat

variable (U) in
/-- **A join of two charts**: a balanced coisometry `T` from the Kronecker coordinates of the two targets onto a
bimodule `O`, natural for the probes in both directions, with the isomorphism of the balanced product onto `O`
of matrix `T E`. -/
structure ProbeJoin {M N : BimCat F} (A : ProbeChart U M) (B : ProbeChart U N) where
  O : BimCat F
  iso : A.O ⊗ B.O ≅ O
  T : Matrix O.bim.ι (A.O.bim.ι × B.O.bim.ι) ℂ
  mat_hom : BimCat.mat iso.hom = T * (BimCat.bc A.O B.O).E
  unitary : BimCat.mat iso.inv = (BimCat.mat iso.hom)ᴴ
  bal : T * ((BimCat.bc A.O B.O).E * (BimCat.bc A.O B.O).Eᴴ) = T
  fam : ProbeFamily U O.bim.ι
  T_hom : SHom (A.fam.tensor B.fam) fam T
  T_hom' : SHom fam (A.fam.tensor B.fam) Tᴴ

theorem tmat_adj {M M' N N' : BimCat F} (f : Matrix M'.bim.ι M.bim.ι ℂ) (g : Matrix N'.bim.ι N.bim.ι ℂ) :
    BimCat.tmat (M := M') (M' := M) (N := N') (N' := N) fᴴ gᴴ = (BimCat.tmat f g)ᴴ := by
  unfold BimCat.tmat
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

namespace ProbeJoin

variable {M N : BimCat F} {A : ProbeChart U M} {B : ProbeChart U N} (J : ProbeJoin U A B)

/-- **The chart of the balanced product** from the charts of the factors and a join. -/
def chart : ProbeChart U (M ⊗ N) where
  O := J.O
  iso := tensorIso A.iso B.iso ≪≫ J.iso
  unitary := by
    simp only [Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom, BimCat.mat_comp,
      BimCat.mat_tensorHom', A.unitary, B.unitary, J.unitary, tmat_adj]
    exact (conjTranspose_mul _ _).symm
  fam := J.fam

theorem chart_iso : J.chart.iso = tensorIso A.iso B.iso ≪≫ J.iso := rfl

end ProbeJoin

namespace SNat

variable {M N M' N' : BimCat F} {A : ProbeChart U M} {B : ProbeChart U N} {A' : ProbeChart U M'}
  {B' : ProbeChart U N'}

/-- **The balanced product of natural maps is natural**, read through joins of the charts. -/
theorem tensorHom (J : ProbeJoin U A B) (J' : ProbeJoin U A' B') {f : M ⟶ M'} {g : N ⟶ N'}
    (hf : SNat A A' f) (hg : SNat B B' g) : SNat J.chart J'.chart (f ⊗ₘ g) := by
  unfold SNat at *
  have e : J.chart.iso.inv ≫ (f ⊗ₘ g) ≫ J'.chart.iso.hom =
      J.iso.inv ≫ ((A.iso.inv ≫ f ≫ A'.iso.hom) ⊗ₘ (B.iso.inv ≫ g ≫ B'.iso.hom)) ≫ J'.iso.hom := by
    change (J.iso.inv ≫ (A.iso.inv ⊗ₘ B.iso.inv)) ≫ (f ⊗ₘ g) ≫ ((A'.iso.hom ⊗ₘ B'.iso.hom) ≫ J'.iso.hom) = _
    rw [Category.assoc, ← Category.assoc (A.iso.inv ⊗ₘ B.iso.inv), tensorHom_comp_tensorHom,
      ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom]
    simp only [Category.assoc]
  rw [e, BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_tensorHom', BimCat.tmat, J.unitary, J.mat_hom,
    J'.mat_hom]
  set X := BimCat.mat (A.iso.inv ≫ f ≫ A'.iso.hom) ⊗ₖ BimCat.mat (B.iso.inv ≫ g ≫ B'.iso.hom)
  have hl : J'.T * (BimCat.bc A'.O B'.O).E * ((BimCat.bc A'.O B'.O).Eᴴ * X * (BimCat.bc A.O B.O).E) *
      (J.T * (BimCat.bc A.O B.O).E)ᴴ = J'.T * (X * J.Tᴴ) := by
    have hr : (BimCat.bc A.O B.O).E * (J.T * (BimCat.bc A.O B.O).E)ᴴ = J.Tᴴ := by
      have := congrArg conjTranspose J.bal
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this
      rw [conjTranspose_mul, ← Matrix.mul_assoc]
      exact this
    calc J'.T * (BimCat.bc A'.O B'.O).E * ((BimCat.bc A'.O B'.O).Eᴴ * X * (BimCat.bc A.O B.O).E) *
          (J.T * (BimCat.bc A.O B.O).E)ᴴ
        = (J'.T * ((BimCat.bc A'.O B'.O).E * (BimCat.bc A'.O B'.O).Eᴴ)) * X *
            ((BimCat.bc A.O B.O).E * (J.T * (BimCat.bc A.O B.O).E)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [J'.bal, hr, Matrix.mul_assoc]
  have h2 := (J.T_hom'.comp (SHom.kron hf hg)).comp J'.T_hom
  intro i a b
  have h3 := h2 i a b
  rw [← hl] at h3
  exact h3

theorem whiskerRight (J : ProbeJoin U A B) (J' : ProbeJoin U A' B) {f : M ⟶ M'} (hf : SNat A A' f) :
    SNat J.chart J'.chart (f ▷ N) :=
  congr (tensorHom_id f N) (tensorHom J J' hf (id B))

theorem whiskerLeft (J : ProbeJoin U A B) (J' : ProbeJoin U A B') {g : N ⟶ N'} (hg : SNat B B' g) :
    SNat J.chart J'.chart (M ◁ g) :=
  congr (id_tensorHom M g) (tensorHom J J' (id A) hg)

end SNat

end Charts

end SymPlGH.Paper.Section15
