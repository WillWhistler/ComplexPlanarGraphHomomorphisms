module

public import SymPlGH.Evaluation.Frames.GradedDiagonal

/-!
# Monoidal graded banks and their diagonal members

See Lemma 13.19 (units and adjoints of the frame are actual), Lemma 13.19 (the opened category,
its unit the reference `K`), (Lemma 15.17).

A *monoidal graded bank* is a graded charted bank (`GradedBank`) with the further laws used by the frame
theorems: the tensor of charts and the reassociation commute with relabelling, there is a unit word with an
isometric chart on the diagonal family with one coordinate at each point (the multiplicity spaces of the
unit bimodule `K`), and the unit can be removed on either side of a word.

On diagonal families (the codes, `dIdx`) membership is read pointwise (`DMem`): series, parallel and
relabelling are the pointwise operations (`DMem.series`, `DMem.parallel`, `DMem.relabel`). A diagonal
chart next to an arbitrary one is read on `lmix`/`rmix` (`lprod`, `rprod`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix
open scoped Kronecker

variable {G : Type} [Fintype G] [DecidableEq G]

/-- The diagonal family with one coordinate at each point: the multiplicity spaces of the unit. -/
abbrev unitIdx (G : Type) [Fintype G] [DecidableEq G] : GIdx G := dIdx (fun _ : G => Unit)

/-- **The left unitor** of bigraded families: `(𝟙 ⊗ I)_{αγ} = Σ_β [α = β] × I_{βγ} ≃ I_{αγ}`. -/
def lunitEquiv (I : GIdx G) : GEquiv (fprod (unitIdx G) I) I := fun a _ =>
  { toFun := fun q => q.2.1.2 ▸ q.2.2
    invFun := fun i => ⟨a, ⟨(), rfl⟩, i⟩
    left_inv := by
      rintro ⟨b, ⟨⟨⟩, rfl⟩, i⟩
      rfl
    right_inv := fun _ => rfl }

/-- **The right unitor** of bigraded families: `(I ⊗ 𝟙)_{αγ} = Σ_β I_{αβ} × [β = γ] ≃ I_{αγ}`. -/
def runitEquiv (I : GIdx G) : GEquiv (fprod I (unitIdx G)) I := fun _ c =>
  { toFun := fun q => q.2.2.2 ▸ q.2.1
    invFun := fun i => ⟨c, i, ⟨(), rfl⟩⟩
    left_inv := by
      rintro ⟨b, i, ⟨⟨⟩, rfl⟩⟩
      rfl
    right_inv := fun _ => rfl }

/-- **A monoidal graded bank** (Section 13): a graded charted bank whose tensor of charts and
reassociation commute with relabelling, with a unit word charted on the unit family and unitors on both
sides. -/
structure MonoidalBank.{u} (G : Type) [Fintype G] [DecidableEq G] extends GradedBank.{u} G where
  prod_relabel : ∀ {u v : Wd} {I I' J J' : GIdx G} (A : Chart u I) (C : Chart v J) (e : GEquiv I' I)
    (f : GEquiv J' J), prod (relabel A e) (relabel C f) = relabel (prod A C) (fprodMap e f)
  assocW_relabel : ∀ {u v w : Wd} {I I' : GIdx G} (X : Chart (tensor (tensor u v) w) I) (e : GEquiv I' I),
    assocW (relabel X e) = relabel (assocW X) e
  /-- The unit word. -/
  one : Wd
  /-- Its chart on the unit family. -/
  unitChart : Chart one (unitIdx G)
  iso_unit : iso unitChart
  /-- Removing the unit on the left of a word. -/
  lunitW : ∀ {w : Wd} {I : GIdx G}, Chart (tensor one w) I → Chart w I
  /-- Removing the unit on the right of a word. -/
  runitW : ∀ {w : Wd} {I : GIdx G}, Chart (tensor w one) I → Chart w I
  lunitW_in : ∀ {w x : Wd} {I J : GIdx G} (X : Chart (tensor one w) I) (Y : Chart x J) (M : GMat I J),
    M ∈ Mem X Y ↔ M ∈ Mem (lunitW X) Y
  lunitW_out : ∀ {w x : Wd} {I J : GIdx G} (Y : Chart x I) (X : Chart (tensor one w) J) (M : GMat I J),
    M ∈ Mem Y X ↔ M ∈ Mem Y (lunitW X)
  runitW_in : ∀ {w x : Wd} {I J : GIdx G} (X : Chart (tensor w one) I) (Y : Chart x J) (M : GMat I J),
    M ∈ Mem X Y ↔ M ∈ Mem (runitW X) Y
  runitW_out : ∀ {w x : Wd} {I J : GIdx G} (Y : Chart x I) (X : Chart (tensor w one) J) (M : GMat I J),
    M ∈ Mem Y X ↔ M ∈ Mem Y (runitW X)
  lunitW_prod : ∀ {w : Wd} {I : GIdx G} (A : Chart w I), lunitW (prod unitChart A) = relabel A (lunitEquiv I)
  runitW_prod : ∀ {w : Wd} {I : GIdx G} (A : Chart w I), runitW (prod A unitChart) = relabel A (runitEquiv I)
  lunitW_relabel : ∀ {w : Wd} {I I' : GIdx G} (X : Chart (tensor one w) I) (e : GEquiv I' I),
    lunitW (relabel X e) = relabel (lunitW X) e
  runitW_relabel : ∀ {w : Wd} {I I' : GIdx G} (X : Chart (tensor w one) I) (e : GEquiv I' I),
    runitW (relabel X e) = relabel (runitW X) e

namespace MonoidalBank

variable (B : MonoidalBank G)

/-! ## Relabelling as an equivalence of memberships -/

/-- Composing the inverse of a graded equivalence with it gives the identity. -/
theorem gtrans_gsymm_self {I I' : GIdx G} (e : GEquiv I' I) : gtrans (gsymm e) e = grefl I := by
  funext a b; ext x; simp [gtrans, gsymm, grefl]

/-- Relabelling the source and target of a membership is reversible. -/
theorem relabel_mem_iff {u v : B.Wd} {I J I' J' : GIdx G} (A : B.Chart u I) (C : B.Chart v J)
    (eI : GEquiv I' I) (eJ : GEquiv J' J) (M : GMat I J) :
    gsub M eJ eI ∈ B.Mem (B.relabel A eI) (B.relabel C eJ) ↔ M ∈ B.Mem A C := by
  refine ⟨fun h => ?_, B.relabel_mem eI eJ⟩
  have k := B.relabel_mem (gsymm eI) (gsymm eJ) h
  rw [B.relabel_relabel, B.relabel_relabel, gtrans_gsymm_self, gtrans_gsymm_self, B.relabel_refl,
    B.relabel_refl, gsub_gsub, gtrans_gsymm_self, gtrans_gsymm_self, gsub_refl] at k
  exact k

/-- Relabelling only the source. -/
theorem relabel_in_iff {u v : B.Wd} {I J I' : GIdx G} (A : B.Chart u I) (C : B.Chart v J)
    (eI : GEquiv I' I) (M : GMat I J) :
    gsub M (grefl J) eI ∈ B.Mem (B.relabel A eI) C ↔ M ∈ B.Mem A C := by
  have h := B.relabel_mem_iff A C eI (grefl J) M
  rwa [B.relabel_refl] at h

/-- Relabelling only the target. -/
theorem relabel_out_iff {u v : B.Wd} {I J J' : GIdx G} (A : B.Chart u I) (C : B.Chart v J)
    (eJ : GEquiv J' J) (M : GMat I J) :
    gsub M eJ (grefl I) ∈ B.Mem A (B.relabel C eJ) ↔ M ∈ B.Mem A C := by
  have h := B.relabel_mem_iff A C (grefl I) eJ M
  rwa [B.relabel_refl] at h

/-! ## Diagonal charts and pointwise membership -/

section Diag

variable {X Y Z X' Y' Z' : G → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] [∀ a, Fintype (Z a)] [∀ a, DecidableEq (Z a)] [∀ a, Fintype (X' a)]
  [∀ a, DecidableEq (X' a)] [∀ a, Fintype (Y' a)] [∀ a, DecidableEq (Y' a)] [∀ a, Fintype (Z' a)]
  [∀ a, DecidableEq (Z' a)]

/-- **The tensor of two diagonal charts**, read on the pointwise product. -/
def dprod {u v : B.Wd} (A : B.Chart u (dIdx X)) (C : B.Chart v (dIdx Y)) :
    B.Chart (B.tensor u v) (dIdx fun a => X a × Y a) :=
  B.relabel (B.prod A C) (dProdEquiv X Y)

/-- **Relabelling a diagonal chart** along pointwise equivalences. -/
def drel {w : B.Wd} (A : B.Chart w (dIdx X)) (e : ∀ a, X' a ≃ X a) : B.Chart w (dIdx X') :=
  B.relabel A (dEquiv e)

/-- **Pointwise membership** between diagonal charts. -/
def DMem {u v : B.Wd} (A : B.Chart u (dIdx X)) (C : B.Chart v (dIdx Y)) : Set (∀ a, Matrix (Y a) (X a) ℂ) :=
  {M | dMat M ∈ B.Mem A C}

/-- The product of two isometric diagonal charts is isometric. -/
theorem iso_dprod {u v : B.Wd} {A : B.Chart u (dIdx X)} {C : B.Chart v (dIdx Y)} (hA : B.iso A)
    (hC : B.iso C) : B.iso (B.dprod A C) :=
  B.iso_relabel _ (B.iso_prod hA hC)

/-- Relabelling an isometric diagonal chart gives an isometric chart. -/
theorem iso_drel {w : B.Wd} {A : B.Chart w (dIdx X)} (e : ∀ a, X' a ≃ X a) (hA : B.iso A) :
    B.iso (B.drel A e) :=
  B.iso_relabel _ hA

/-- Diagonal members compose in series. -/
theorem DMem.series {u v w : B.Wd} {A : B.Chart u (dIdx X)} {C : B.Chart v (dIdx Y)}
    {D : B.Chart w (dIdx Z)} {M : ∀ a, Matrix (Y a) (X a) ℂ} {N : ∀ a, Matrix (Z a) (Y a) ℂ}
    (hC : B.iso C) (hM : M ∈ B.DMem A C) (hN : N ∈ B.DMem C D) :
    (fun a => N a * M a) ∈ B.DMem A D := by
  have k := B.series hC hM hN
  rwa [gmul_dMat] at k

/-- Diagonal members tensor in parallel. -/
theorem DMem.parallel {u v u' v' : B.Wd} {A : B.Chart u (dIdx X)} {C : B.Chart v (dIdx Y)}
    {A' : B.Chart u' (dIdx X')} {C' : B.Chart v' (dIdx Y')} {M : ∀ a, Matrix (Y a) (X a) ℂ}
    {N : ∀ a, Matrix (Y' a) (X' a) ℂ} (hM : M ∈ B.DMem A C) (hN : N ∈ B.DMem A' C') :
    (fun a => M a ⊗ₖ N a) ∈ B.DMem (B.dprod A A') (B.dprod C C') := by
  have k := B.relabel_mem (dProdEquiv X X') (dProdEquiv Y Y') (B.parallel hM hN)
  rwa [gkron_dMat] at k

/-- Diagonal members are closed under relabelling. -/
theorem DMem.relabel {u v : B.Wd} {A : B.Chart u (dIdx X)} {C : B.Chart v (dIdx Y)}
    {M : ∀ a, Matrix (Y a) (X a) ℂ} (eX : ∀ a, X' a ≃ X a) (eY : ∀ a, Y' a ≃ Y a) (hM : M ∈ B.DMem A C) :
    (fun a => (M a).submatrix (eY a) (eX a)) ∈ B.DMem (B.drel A eX) (B.drel C eY) := by
  have k := B.relabel_mem (dEquiv eX) (dEquiv eY) hM
  rwa [gsub_dMat] at k

/-- A diagonal family is a member for relabelled charts iff the relabelled family is a member for
    the original charts. -/
theorem DMem.relabel_iff {u v : B.Wd} (A : B.Chart u (dIdx X)) (C : B.Chart v (dIdx Y))
    (M : ∀ a, Matrix (Y a) (X a) ℂ) (eX : ∀ a, X' a ≃ X a) (eY : ∀ a, Y' a ≃ Y a) :
    (fun a => (M a).submatrix (eY a) (eX a)) ∈ B.DMem (B.drel A eX) (B.drel C eY) ↔ M ∈ B.DMem A C := by
  change dMat (fun a => (M a).submatrix (eY a) (eX a)) ∈ B.Mem (B.drel A eX) (B.drel C eY) ↔ dMat M ∈ B.Mem A C
  rw [← gsub_dMat]
  exact B.relabel_mem_iff A C _ _ _

/-- Relabelling a diagonal chart twice is relabelling along the composite. -/
theorem drel_drel {w : B.Wd} {X'' : G → Type} [∀ a, Fintype (X'' a)] [∀ a, DecidableEq (X'' a)]
    (A : B.Chart w (dIdx X)) (e : ∀ a, X' a ≃ X a) (f : ∀ a, X'' a ≃ X' a) :
    B.drel (B.drel A e) f = B.drel A (fun a => (f a).trans (e a)) := by
  unfold drel
  rw [B.relabel_relabel, dEquiv_trans]

/-- Relabelling a diagonal chart along identities leaves it unchanged. -/
theorem drel_refl {w : B.Wd} (A : B.Chart w (dIdx X)) : B.drel (X' := X) A (fun a => Equiv.refl (X a)) = A := by
  unfold drel
  rw [dEquiv_refl, B.relabel_refl]

/-- The tensor of relabelled diagonal charts is the relabelled tensor. -/
theorem dprod_drel {u v : B.Wd} (A : B.Chart u (dIdx X)) (C : B.Chart v (dIdx Y)) (e : ∀ a, X' a ≃ X a)
    (f : ∀ a, Y' a ≃ Y a) :
    B.dprod (B.drel A e) (B.drel C f) = B.drel (B.dprod A C) (fun a => (e a).prodCongr (f a)) := by
  unfold dprod drel
  rw [B.prod_relabel, B.relabel_relabel, B.relabel_relabel]
  congr 1
  funext a b
  ext ⟨⟨x, y⟩, h⟩
  · rfl
  · rfl

/-- The reassociation of three diagonal charts. -/
theorem assocW_dprod {u v w : B.Wd} (A : B.Chart u (dIdx X)) (C : B.Chart v (dIdx Y))
    (D : B.Chart w (dIdx Z)) :
    B.assocW (B.dprod (B.dprod A C) D) =
      B.drel (B.dprod A (B.dprod C D)) (fun a => Equiv.prodAssoc (X a) (Y a) (Z a)) := by
  have hD : D = B.relabel D (grefl _) := (B.relabel_refl D).symm
  unfold dprod drel
  conv_lhs => rw [hD, B.prod_relabel, B.relabel_relabel, B.assocW_relabel, B.assocW_prod, B.relabel_relabel]
  conv_rhs => rw [← B.relabel_refl A, B.prod_relabel, B.relabel_relabel, B.relabel_relabel]
  congr 1
  funext a b
  ext ⟨⟨⟨x, y⟩, z⟩, h⟩
  all_goals rfl

/-! ## Unitors and reassociation on diagonal charts -/

/-- The left unitor applied to the product with the unit chart is a relabelling. -/
theorem lunitW_dprod {w : B.Wd} (A : B.Chart w (dIdx X)) :
    B.lunitW (B.dprod B.unitChart A) = B.drel A (fun a => Equiv.punitProd (X a)) := by
  unfold dprod drel
  rw [B.lunitW_relabel, B.lunitW_prod, B.relabel_relabel]
  congr 1

/-- The right unitor applied to the product with the unit chart is a relabelling. -/
theorem runitW_dprod {w : B.Wd} (A : B.Chart w (dIdx X)) :
    B.runitW (B.dprod A B.unitChart) = B.drel A (fun a => Equiv.prodPUnit (X a)) := by
  unfold dprod drel
  rw [B.runitW_relabel, B.runitW_prod, B.relabel_relabel]
  congr 1
  funext a b
  ext ⟨⟨x, u⟩, h⟩
  subst h
  rfl

/-- Relabelling only the source of a pointwise membership. -/
theorem DMem.relabel_in_iff {u v : B.Wd} (A : B.Chart u (dIdx X)) (C : B.Chart v (dIdx Y))
    (M : ∀ a, Matrix (Y a) (X a) ℂ) (eX : ∀ a, X' a ≃ X a) :
    (fun a => (M a).submatrix id (eX a)) ∈ B.DMem (B.drel A eX) C ↔ M ∈ B.DMem A C := by
  have k := DMem.relabel_iff B A C M eX (fun a => Equiv.refl (Y a))
  rw [drel_refl] at k
  exact k

/-- Relabelling only the target of a pointwise membership. -/
theorem DMem.relabel_out_iff {u v : B.Wd} (A : B.Chart u (dIdx X)) (C : B.Chart v (dIdx Y))
    (M : ∀ a, Matrix (Y a) (X a) ℂ) (eY : ∀ a, Y' a ≃ Y a) :
    (fun a => (M a).submatrix (eY a) id) ∈ B.DMem A (B.drel C eY) ↔ M ∈ B.DMem A C := by
  have k := DMem.relabel_iff B A C M (fun a => Equiv.refl (X a)) eY
  rw [drel_refl] at k
  exact k

/-- **The left unit on the source** of a pointwise membership. -/
theorem DMem.lunit_in {u v : B.Wd} (A : B.Chart u (dIdx X)) (C : B.Chart v (dIdx Y))
    (M : ∀ a, Matrix (Y a) (Unit × X a) ℂ) :
    M ∈ B.DMem (B.dprod B.unitChart A) C ↔
      (fun a => (M a).submatrix id (Equiv.punitProd (X a)).symm) ∈ B.DMem A C := by
  rw [← DMem.relabel_in_iff B A C _ (X' := fun a => Unit × X a) (fun a => Equiv.punitProd (X a)), ← lunitW_dprod]
  simp only [DMem, Set.mem_ofPred_eq]
  rw [B.lunitW_in]
  simp only [Matrix.submatrix_submatrix, Function.comp_id, Equiv.symm_comp_self, Matrix.submatrix_id_id]

/-- **The right unit on the source** of a pointwise membership. -/
theorem DMem.runit_in {u v : B.Wd} (A : B.Chart u (dIdx X)) (C : B.Chart v (dIdx Y))
    (M : ∀ a, Matrix (Y a) (X a × Unit) ℂ) :
    M ∈ B.DMem (B.dprod A B.unitChart) C ↔
      (fun a => (M a).submatrix id (Equiv.prodPUnit (X a)).symm) ∈ B.DMem A C := by
  rw [← DMem.relabel_in_iff B A C _ (X' := fun a => X a × Unit) (fun a => Equiv.prodPUnit (X a)), ← runitW_dprod]
  simp only [DMem, Set.mem_ofPred_eq]
  rw [B.runitW_in]
  simp only [Matrix.submatrix_submatrix, Function.comp_id, Equiv.symm_comp_self, Matrix.submatrix_id_id]

/-- **Reassociation of the source** of a pointwise membership. -/
theorem DMem.assoc_in {u v w x : B.Wd} (A : B.Chart u (dIdx X)) (C : B.Chart v (dIdx Y))
    (D : B.Chart w (dIdx Z)) (E : B.Chart x (dIdx X')) (M : ∀ a, Matrix (X' a) ((X a × Y a) × Z a) ℂ) :
    M ∈ B.DMem (B.dprod (B.dprod A C) D) E ↔
      (fun a => (M a).submatrix id (Equiv.prodAssoc (X a) (Y a) (Z a)).symm) ∈ B.DMem (B.dprod A (B.dprod C D)) E := by
  rw [← DMem.relabel_in_iff B _ E _ (X' := fun a => (X a × Y a) × Z a) (fun a => Equiv.prodAssoc (X a) (Y a) (Z a)), ← assocW_dprod]
  simp only [DMem, Set.mem_ofPred_eq]
  rw [B.assocW_in]
  simp only [Matrix.submatrix_submatrix, Function.comp_id, Equiv.symm_comp_self, Matrix.submatrix_id_id]

/-- **Reassociation of the target** of a pointwise membership. -/
theorem DMem.assoc_out {u v w x : B.Wd} (E : B.Chart x (dIdx X')) (A : B.Chart u (dIdx X))
    (C : B.Chart v (dIdx Y)) (D : B.Chart w (dIdx Z)) (M : ∀ a, Matrix ((X a × Y a) × Z a) (X' a) ℂ) :
    M ∈ B.DMem E (B.dprod (B.dprod A C) D) ↔
      (fun a => (M a).submatrix (Equiv.prodAssoc (X a) (Y a) (Z a)).symm id) ∈ B.DMem E (B.dprod A (B.dprod C D)) := by
  rw [← DMem.relabel_out_iff B E _ _ (Y' := fun a => (X a × Y a) × Z a) (fun a => Equiv.prodAssoc (X a) (Y a) (Z a)), ← assocW_dprod]
  simp only [DMem, Set.mem_ofPred_eq]
  rw [B.assocW_out]
  simp only [Matrix.submatrix_submatrix, Function.comp_id, Equiv.symm_comp_self, Matrix.submatrix_id_id]

/-- Reassociation of the source, from the right-bracketed form. -/
theorem DMem.assoc_in' {u v w x : B.Wd} {A : B.Chart u (dIdx X)} {C : B.Chart v (dIdx Y)}
    {D : B.Chart w (dIdx Z)} {E : B.Chart x (dIdx X')} {M : ∀ a, Matrix (X' a) (X a × (Y a × Z a)) ℂ}
    (h : M ∈ B.DMem (B.dprod A (B.dprod C D)) E) :
    (fun a => (M a).submatrix id (Equiv.prodAssoc (X a) (Y a) (Z a))) ∈ B.DMem (B.dprod (B.dprod A C) D) E := by
  rw [DMem.assoc_in]
  refine Set.mem_of_eq_of_mem ?_ h
  funext a
  ext y x
  simp

/-- Reassociation of the target, from the right-bracketed form. -/
theorem DMem.assoc_out' {u v w x : B.Wd} {E : B.Chart x (dIdx X')} {A : B.Chart u (dIdx X)}
    {C : B.Chart v (dIdx Y)} {D : B.Chart w (dIdx Z)} {M : ∀ a, Matrix (X a × (Y a × Z a)) (X' a) ℂ}
    (h : M ∈ B.DMem E (B.dprod A (B.dprod C D))) :
    (fun a => (M a).submatrix (Equiv.prodAssoc (X a) (Y a) (Z a)) id) ∈ B.DMem E (B.dprod (B.dprod A C) D) := by
  rw [DMem.assoc_out]
  refine Set.mem_of_eq_of_mem ?_ h
  funext a
  ext y x
  simp

/-- The product of a relabelled chart with another chart is the relabelled product. -/
theorem dprod_drel_left {u v : B.Wd} (A : B.Chart u (dIdx X)) (C : B.Chart v (dIdx Y)) (e : ∀ a, X' a ≃ X a) :
    B.dprod (B.drel A e) C = B.drel (B.dprod A C) (fun a => (e a).prodCongr (Equiv.refl (Y a))) := by
  conv_lhs => rw [← drel_refl B C, dprod_drel]

/-- The product of a chart with a relabelled chart is the relabelled product. -/
theorem dprod_drel_right {u v : B.Wd} (A : B.Chart u (dIdx X)) (C : B.Chart v (dIdx Y)) (e : ∀ a, Y' a ≃ Y a) :
    B.dprod A (B.drel C e) = B.drel (B.dprod A C) (fun a => (Equiv.refl (X a)).prodCongr (e a)) := by
  conv_lhs => rw [← drel_refl B A, dprod_drel]

end Diag

/-! ## A diagonal chart next to an arbitrary one -/

section Mixed

variable {X Y X' : G → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] [∀ a, Fintype (X' a)] [∀ a, DecidableEq (X' a)]

/-- An arbitrary chart followed by a diagonal chart, read on `rmix`. -/
def rprod {u v : B.Wd} {J : GIdx G} (H : B.Chart u J) (A : B.Chart v (dIdx X)) :
    B.Chart (B.tensor u v) (rmix J X) :=
  B.relabel (B.prod H A) (dRightEquiv J X)

end Mixed

end MonoidalBank

end SymPlGH.Evaluation.Frames
