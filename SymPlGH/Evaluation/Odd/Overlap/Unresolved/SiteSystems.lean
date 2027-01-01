module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotSystems
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.AssemblyDesign
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SiteFrames
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.ComplexReading

/-!
# The matrix-unit systems of a site

See Section 15.

Every factor of a site factorization has an algebraic spanning set (the images of the matrix units
under its actual projection), hence a matrix-unit system (`site_factor_systems`). The systems of the
unlabelled factors, padded by the trivial system, form a pairwise supercommuting list of valid
systems (`siteList`), and the labelled factors and the odd generators of the queer factors
supercommute with all of them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open Algebra.Super (sgn IsHom)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- A factor is spanned by the images of the matrix units under its actual projection, which have
algebraic entries. -/
theorem factor_algSpan {conj : L.K →+* L.K} {C : ActualCollection L S conj} {t : Fin S.types}
    (F : SiteFactorization C t) (i : Fin F.m) :
    ∃ s : Finset (SiteMat S t), Submodule.span ℂ (s : Set (SiteMat S t)) =
      Subalgebra.toSubmodule (F.factor i).carrier ∧ ∀ x ∈ s, ∀ a b, IsAlgebraic ℚ (x a b) := by
  classical
  obtain ⟨Q, hQ, idem, -, hin, hfix⟩ := F.proj i
  have qalg : ∀ y x, IsAlgebraic ℚ (Q y x) := by
    by_cases h0 : Q = 0
    · intro y x; rw [h0]; exact isAlgebraic_zero
    · exact CActual.algebraic_of_idem C hQ idem h0
  refine ⟨Finset.univ.image fun ab : Fin (S.spin t) × Fin (S.spin t) =>
    actOn Q (Matrix.single ab.1 ab.2 1), le_antisymm ?_ ?_, ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨ab, -, rfl⟩ := Finset.mem_image.mp hx
    exact hin _
  · intro x hx
    have hx' : actOn Q x = x := hfix x hx
    have hsum : x = ∑ a, ∑ b, x a b • Matrix.single a b (1 : ℂ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single x]
      simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    have hact : actOn Q x = ∑ a, ∑ b, x a b • actOn Q (Matrix.single a b 1) := by
      conv_lhs => rw [hsum]
      change actLin Q (∑ a, ∑ b, x a b • Matrix.single a b (1 : ℂ)) = _
      simp only [map_sum, map_smul]
      rfl
    rw [← hx', hact]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩)
  · intro x hx a b
    obtain ⟨ab, -, rfl⟩ := Finset.mem_image.mp hx
    simp only [actOn, of_apply]
    refine alg_sumT _ _ fun y _ => (qalg _ _).mul ?_
    rw [Matrix.single_apply]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero

/-- A site with a factor has a nonzero spin space. -/
theorem site_nonempty {conj : L.K →+* L.K} {C : ActualCollection L S conj} {t : Fin S.types}
    (F : SiteFactorization C t) (i : Fin F.m) : Nonempty (Fin (S.spin t)) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hn := F.nontrivial i
  have : Subsingleton (SiteMat S t) := ⟨fun a b => by ext u; exact isEmptyElim u⟩
  rw [Module.finrank_zero_of_subsingleton] at hn
  omega

/-- **Every factor of a site has a matrix-unit system.** -/
theorem site_factor_systems {conj : L.K →+* L.K} {C : ActualCollection L S conj} {t : Fin S.types}
    (F : SiteFactorization C t) : Nonempty (∀ i, FactorSystem (F.factor i)) :=
  ⟨fun i => by
    haveI := site_nonempty F i
    exact Classical.choice (exists_factorSystem _ (F.simple i) (factor_algSpan F i))⟩

/-! ## The trivial system -/

variable {N : Type} [Fintype N] [DecidableEq N]

/-- The trivial system: one index, the unit. -/
def trivSys (N : Type) [DecidableEq N] : SlotSys N :=
  ⟨1, fun _ => 0, fun a b => if a = 0 ∧ b = 0 then 1 else 0⟩

/-- The trivial slot system is valid. -/
theorem trivSys_valid (par : N → ZMod 2) : (trivSys N).Valid par where
  pos := Nat.one_pos
  zero a b h := by
    change (if a = 0 ∧ b = 0 then (1 : Matrix N N ℂ) else 0) = 0
    split_ifs with h'
    · exfalso; change 1 ≤ a ∨ 1 ≤ b at h; omega
    · rfl
  mul a b c c' hb := by
    change b < 1 at hb
    obtain rfl : b = 0 := by omega
    change (if a = 0 ∧ 0 = 0 then (1 : Matrix N N ℂ) else 0) *
      (if c = 0 ∧ c' = 0 then (1 : Matrix N N ℂ) else 0) =
      if 0 = c then (if a = 0 ∧ c' = 0 then (1 : Matrix N N ℂ) else 0) else 0
    by_cases ha : a = 0 <;> by_cases hc : c = 0 <;> by_cases hc' : c' = 0 <;>
      simp [ha, hc, hc', @eq_comm _ 0 c]
  sum := by
    change ∑ a ∈ Finset.range 1, (if a = 0 ∧ a = 0 then (1 : Matrix N N ℂ) else 0) = 1
    simp
  herm a b := by
    change (if a = 0 ∧ b = 0 then (1 : Matrix N N ℂ) else 0)ᴴ =
      if b = 0 ∧ a = 0 then (1 : Matrix N N ℂ) else 0
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
  hom a b := by
    change IsHom par (0 + 0) (if a = 0 ∧ b = 0 then (1 : Matrix N N ℂ) else 0)
    rw [add_zero]
    split_ifs
    · exact Algebra.Super.isHom_one
    · exact Algebra.Super.isHom_zero _
  alg a b i j := by
    change IsAlgebraic ℚ ((if a = 0 ∧ b = 0 then (1 : Matrix N N ℂ) else 0) i j)
    split_ifs
    · exact alg_one_apply i j
    · exact isAlgebraic_zero

/-- Every matrix unit of the trivial slot system is a scalar multiple of the identity. -/
theorem trivSys_e (a b : ℕ) :
    ∃ z : ℂ, (trivSys N).e a b = z • (1 : Matrix N N ℂ) := by
  refine ⟨if a = 0 ∧ b = 0 then 1 else 0, ?_⟩
  change (if a = 0 ∧ b = 0 then (1 : Matrix N N ℂ) else 0) = _
  split_ifs <;> simp

/-- Every matrix supercommutes with the trivial slot system. -/
theorem scWith_triv (X : Matrix N N ℂ) (p : ZMod 2) : SCWith X p (trivSys N) := by
  intro a b
  obtain ⟨z, hz⟩ := trivSys_e (N := N) a b
  change X * (trivSys N).e a b = Algebra.Super.sgn (p * (0 + 0)) • ((trivSys N).e a b * X)
  rw [hz, add_zero, mul_zero, Algebra.Super.sgn_zero, one_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- The trivial slot system supercommutes with every slot system. -/
theorem sysSC_triv_left (s : SlotSys N) : SysSC (trivSys N) s := by
  intro a b c c'
  obtain ⟨z, hz⟩ := trivSys_e (N := N) a b
  change (trivSys N).e a b * s.e c c' = Algebra.Super.sgn ((0 + 0) * (s.q c + s.q c')) • (s.e c c' * (trivSys N).e a b)
  rw [hz, add_zero, zero_mul, Algebra.Super.sgn_zero, one_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- Every slot system supercommutes with the trivial one. -/
theorem sysSC_triv_right (s : SlotSys N) : SysSC s (trivSys N) :=
  sysSC_symm (sysSC_triv_left s)

/-! ## The systems of a site -/

/-- The odd generator of a queer factor system lies in the factor. -/
theorem FactorSystem.odd_mem {par : N → ZMod 2} {A : Algebra.Super.GradedStarSub par}
    (F : FactorSystem A) (hq : F.queer = true) : F.odd ∈ A.carrier := by
  have h1 : sysCombo F.sys (fun b c => if b = c then 1 else 0) = 1 := by
    unfold sysCombo
    rw [← F.valid.sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · intro h; exact absurd hb h
  have h : F.odd ∈ (A.carrier : Set (Matrix N N ℂ)) := by
    rw [F.span_queer hq]
    exact ⟨fun _ _ => 0, fun b c => if b = c then 1 else 0, by rw [h1]; simp [sysCombo]⟩
  exact h

variable {conj : L.K →+* L.K} {C : ActualCollection L S conj} {t : Fin S.types}

/-- The slot systems of distinct factors of a site factorization supercommute. -/
theorem sysSC_of_factors (F : SiteFactorization C t) (fs : ∀ i, FactorSystem (F.factor i))
    {i j : Fin F.m} (hij : i ≠ j) : SysSC (fs i).sys (fs j).sys := by
  intro a b c c'
  exact (Algebra.Super.supercommutes_hom_iff ((fs i).valid.hom a b) ((fs j).valid.hom c c')).mp
    (F.supercommute i j hij _ ((fs i).mem a b) _ ((fs j).mem c c'))

/-- A homogeneous element of one factor supercommutes with the slot system of any other factor. -/
theorem scWith_of_factor (F : SiteFactorization C t) (fs : ∀ i, FactorSystem (F.factor i))
    {i j : Fin F.m} (hij : i ≠ j) {X : SiteMat S t} {p : ZMod 2}
    (hX : X ∈ (F.factor i).carrier) (hp : IsHom (sitePar S t) p X) : SCWith X p (fs j).sys := by
  intro a b
  exact (Algebra.Super.supercommutes_hom_iff hp ((fs j).valid.hom a b)).mp
    (F.supercommute i j hij X hX _ ((fs j).mem a b))

/-- The system at slot `l`: the system of the unlabelled factor `l`, else the trivial system. -/
def slotSys (F : SiteFactorization C t) (fs : ∀ i, FactorSystem (F.factor i)) (l : ℕ) :
    SlotSys (Fin (S.spin t)) := by
  classical
  exact if h : ∃ hl : l < F.m, Unlab F ⟨l, hl⟩ then (fs ⟨l, h.1⟩).sys else trivSys _

/-- The list of the slot systems of a site, of length `U`. -/
def siteList (F : SiteFactorization C t) (fs : ∀ i, FactorSystem (F.factor i)) (U : ℕ) :
    List (SlotSys (Fin (S.spin t))) :=
  List.ofFn fun l : Fin U => slotSys F fs l

/-- Every slot system of a site factorization is valid. -/
theorem slotSys_valid (F : SiteFactorization C t) (fs : ∀ i, FactorSystem (F.factor i)) (l : ℕ) :
    (slotSys F fs l).Valid (sitePar S t) := by
  unfold slotSys
  split_ifs
  · exact (fs _).valid
  · exact trivSys_valid _

/-- Every system in the site list is valid. -/
theorem siteList_valid (F : SiteFactorization C t) (fs : ∀ i, FactorSystem (F.factor i)) (U : ℕ) :
    ∀ s ∈ siteList F fs U, s.Valid (sitePar S t) := by
  intro s hs
  obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hs
  exact slotSys_valid F fs l

/-- The systems of the site list pairwise supercommute. -/
theorem siteList_pairwise (F : SiteFactorization C t) (fs : ∀ i, FactorSystem (F.factor i))
    (U : ℕ) : (siteList F fs U).Pairwise SysSC := by
  unfold siteList
  rw [List.pairwise_ofFn]
  intro l l' hll'
  unfold slotSys
  split_ifs with h1 h2
  · refine sysSC_of_factors F fs fun e => ?_
    have := congrArg Fin.val e
    simp only at this
    exact absurd this (Fin.val_ne_of_ne (ne_of_lt hll'))
  · exact sysSC_triv_right _
  · exact sysSC_triv_left _
  · exact sysSC_triv_left _

/-- The site list at a slot below `U` is the slot system. -/
theorem siteList_getElem? (F : SiteFactorization C t) (fs : ∀ i, FactorSystem (F.factor i))
    {U l : ℕ} (hl : l < U) : (siteList F fs U)[l]? = some (slotSys F fs l) := by
  simp [siteList, hl]

/-- An operator supercommuting with the systems of the unlabelled factors supercommutes with the
whole list. -/
theorem scWith_siteList (F : SiteFactorization C t) (fs : ∀ i, FactorSystem (F.factor i))
    (U : ℕ) {X : SiteMat S t} {p : ZMod 2}
    (hall : ∀ j : Fin F.m, Unlab F j → SCWith X p (fs j).sys) :
    ∀ s ∈ siteList F fs U, SCWith X p s := by
  intro s hs
  obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hs
  unfold slotSys
  split_ifs with h
  · exact hall _ h.2
  · exact scWith_triv _ _

/-- The homogeneous parts of an element of a labelled factor supercommute with the list. -/
theorem scWith_labelled (F : SiteFactorization C t) (fs : ∀ i, FactorSystem (F.factor i))
    (U : ℕ) {i : Fin F.m} (hi : ¬ Unlab F i) {X : SiteMat S t} {p : ZMod 2}
    (hX : X ∈ (F.factor i).carrier) (hp : IsHom (sitePar S t) p X) :
    ∀ s ∈ siteList F fs U, SCWith X p s :=
  scWith_siteList F fs U fun j hj => scWith_of_factor F fs (fun e => hi (by rw [e]; exact hj)) hX hp

/-- The odd generator of a queer unlabelled factor supercommutes with the list. -/
theorem scWith_odd (F : SiteFactorization C t) (fs : ∀ i, FactorSystem (F.factor i))
    (U : ℕ) {i : Fin F.m} (hq : (fs i).queer = true) :
    ∀ s ∈ siteList F fs U, SCWith (fs i).odd 1 s := by
  refine scWith_siteList F fs U fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    intro a b
    rw [(fs i).even hq a, (fs i).even hq b, add_zero, mul_zero, Algebra.Super.sgn_zero, one_smul]
    exact (fs i).odd_comm hq a b
  · exact scWith_of_factor F fs hij ((fs i).odd_mem hq) ((fs i).odd_hom hq)

end Structure

end SymPlGH.Evaluation.Odd.Overlap
