module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotRead
public import SymPlGH.Algebra.Super.Split
public import SymPlGH.Algebra.Super.FactorAlgebra
public import SymPlGH.Evaluation.Odd.Overlap.Labelled.ProductBasis

/-!
# The group basis of the labelled slot of a site

Theorem 15.22.

For a site split `Z` and a site `t` of positive spin, conjugation by `W` carries the algebra of the
labelled factors into the operators of the labelled slot (`exists_slotRead`); the labelled group of
the site gives operators `Ut h` of the labelled slot with `W^* u_h W = R(Ut h)` (`slotU`), `R` the
graded embedding of the labelled slot. The odd generators `c_i` of the queer factors are operators of
the labelled slot (`oddC`). The products `Ut h · ∏ c_i^{b_i}` are homogeneous unitaries, with algebraic
entries, multiplying projectively and trace-orthogonal (`slotBasis`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)
open ShiftClock (gradPow AlgMat algNum)
open Algebra.Super (IsHom evenPart oddPart gradingOp)

variable {S : SiteAlphabet} {L : ExactFieldPresentation} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {F : ∀ t, SiteFactorization C t}

/-! ### Conjugation by the identification -/

section Cnj

variable (Z : SiteSplit C F) (t : Fin S.types)

/-- Conjugation by the site identification is multiplicative. -/
theorem cnjBy_mul (x y : SiteMat S t) :
    cnjBy (Z.W t) (x * y) = cnjBy (Z.W t) x * cnjBy (Z.W t) y := by
  unfold cnjBy
  rw [show (Z.W t)ᴴ * (x * y) * Z.W t = (Z.W t)ᴴ * x * (Z.W t * (Z.W t)ᴴ) * y * Z.W t by
    rw [(Z.unitary t).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]]
  simp only [Matrix.mul_assoc]

/-- Conjugation by the site identification fixes the identity. -/
theorem cnjBy_one : cnjBy (Z.W t) 1 = 1 := by
  unfold cnjBy; rw [Matrix.mul_one, (Z.unitary t).1]

/-- Conjugation by the site identification is additive. -/
theorem cnjBy_add (x y : SiteMat S t) :
    cnjBy (Z.W t) (x + y) = cnjBy (Z.W t) x + cnjBy (Z.W t) y := by
  unfold cnjBy; rw [Matrix.mul_add, Matrix.add_mul]

/-- Conjugation by the site identification is homogeneous. -/
theorem cnjBy_smul (c : ℂ) (x : SiteMat S t) : cnjBy (Z.W t) (c • x) = c • cnjBy (Z.W t) x := by
  unfold cnjBy; rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Conjugation by the site identification commutes with adjoints. -/
theorem cnjBy_conjTranspose (x : SiteMat S t) : (cnjBy (Z.W t) x)ᴴ = cnjBy (Z.W t) xᴴ := by
  unfold cnjBy; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- Conjugation by the site identification is injective. -/
theorem cnjBy_injective {x y : SiteMat S t} (h : cnjBy (Z.W t) x = cnjBy (Z.W t) y) : x = y := by
  have e : ∀ z : SiteMat S t, Z.W t * cnjBy (Z.W t) z * (Z.W t)ᴴ = z := by
    intro z; unfold cnjBy
    rw [show Z.W t * ((Z.W t)ᴴ * z * Z.W t) * (Z.W t)ᴴ =
        (Z.W t * (Z.W t)ᴴ) * z * (Z.W t * (Z.W t)ᴴ) by simp only [Matrix.mul_assoc],
      (Z.unitary t).2, Matrix.one_mul, Matrix.mul_one]
  rw [← e x, h, e y]

/-- Compression by `W` preserves the trace. -/
theorem trace_cnjBy (x : SiteMat S t) : trace (cnjBy (Z.W t) x) = trace x := by
  unfold cnjBy
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, (Z.unitary t).2, Matrix.mul_one]

/-- The conjugation as an algebra map. -/
def cnjAlg : SiteMat S t →ₐ[ℂ] Matrix (SpinIdx Z.S' (fac Z t)) (SpinIdx Z.S' (fac Z t)) ℂ where
  toFun := cnjBy (Z.W t)
  map_one' := cnjBy_one Z t
  map_mul' := cnjBy_mul Z t
  map_zero' := by unfold cnjBy; simp
  map_add' := cnjBy_add Z t
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, cnjBy_smul, cnjBy_one]

/-- The compression algebra map is compression by `W`. -/
theorem cnjAlg_apply (x : SiteMat S t) : cnjAlg Z t x = cnjBy (Z.W t) x := rfl

/-- The adjoint of `W` intertwines the site grading with the word grading. -/
theorem W_grading : (Z.W t)ᴴ * gradingOp (sitePar S t) = PairWord.wgr (fac Z t) * (Z.W t)ᴴ := by
  ext y a
  simp only [Matrix.mul_apply, conjTranspose_apply, gradingOp, PairWord.wgr, PairWord.wpar, diagonal_apply,
    mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, sitePar]
  by_cases h : Z.W t a y = 0
  · simp [h]
  · rw [Z.even t a y h]; ring

/-- Conjugation by the site identification intertwines the gradings. -/
theorem cnjBy_grading (x : SiteMat S t) :
    PairWord.wgr (fac Z t) * cnjBy (Z.W t) x * PairWord.wgr (fac Z t) =
      cnjBy (Z.W t) (gradingOp (sitePar S t) * x * gradingOp (sitePar S t)) := by
  have h1 := W_grading Z t
  have h2 : gradingOp (sitePar S t) * Z.W t = Z.W t * PairWord.wgr (fac Z t) := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Algebra.Super.gradingOp_herm, PairWord.wgr, Algebra.Super.gradingOp_herm] at this
  unfold cnjBy
  rw [show (Z.W t)ᴴ * (gradingOp (sitePar S t) * x * gradingOp (sitePar S t)) * Z.W t =
      ((Z.W t)ᴴ * gradingOp (sitePar S t)) * x * (gradingOp (sitePar S t) * Z.W t) by
    simp only [Matrix.mul_assoc], h1, h2]
  simp only [Matrix.mul_assoc]

/-- Compression by `W` preserves algebraic entries. -/
theorem algMat_cnjBy {x : SiteMat S t} (hx : AlgMat x) : AlgMat (cnjBy (Z.W t) x) := by
  intro a b
  unfold cnjBy
  simp only [Matrix.mul_apply, conjTranspose_apply]
  refine sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem ?_ (hx l k)) ?_
  · exact ShiftClock.star_mem_algNum (ShiftClock.mem_algNum.mpr (Z.algebraic t l a))
  · exact ShiftClock.mem_algNum.mpr (Z.algebraic t k b)

/-- A site of positive spin has a nonempty factor word. -/
theorem nonempty_spinIdx (hn : 0 < S.spin t) : Nonempty (SpinIdx Z.S' (fac Z t)) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := congrFun (congrFun (Z.unitary t).2 ⟨0, hn⟩) ⟨0, hn⟩
  rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, one_apply_eq] at this
  exact zero_ne_one this

end Cnj

/-! ### The labelled slot -/

section Labelled

variable (Z : SiteSplit C F) (t : Fin S.types)

/-- The labelled slot of the site as a position of its slot word. -/
def rpos : Fin (fac Z t).length := ⟨Z.rslot, by simp [fac]⟩

/-- The factor word at the rest position is the rest factor type. -/
theorem rtype : (fac Z t)[rpos Z t] = Z.factor t Z.rslot := by
  simp [rpos, fac]

/-- The graded embedding of an operator of the labelled slot. -/
def Rr (X : SiteMat Z.S' (Z.factor t Z.rslot)) :
    Matrix (SpinIdx Z.S' (fac Z t)) (SpinIdx Z.S' (fac Z t)) ℂ :=
  Erg (fac Z t) (rpos Z t) (Z.factor t Z.rslot) X

/-- The rest embedding is multiplicative. -/
theorem Rr_mul (X Y : SiteMat Z.S' (Z.factor t Z.rslot)) : Rr Z t (X * Y) = Rr Z t X * Rr Z t Y :=
  Erg_mul (rtype Z t) X Y

/-- The rest embedding is additive. -/
theorem Rr_add (X Y : SiteMat Z.S' (Z.factor t Z.rslot)) : Rr Z t (X + Y) = Rr Z t X + Rr Z t Y :=
  Erg_add (rtype Z t) X Y

/-- The rest embedding commutes with scalar multiplication. -/
theorem Rr_smul (c : ℂ) (X : SiteMat Z.S' (Z.factor t Z.rslot)) : Rr Z t (c • X) = c • Rr Z t X :=
  Erg_smul (rtype Z t) c X

/-- The rest embedding fixes the identity. -/
theorem Rr_one : Rr Z t 1 = 1 := Erg_one (rtype Z t)

/-- The rest embedding commutes with adjoints. -/
theorem Rr_conjTranspose (X : SiteMat Z.S' (Z.factor t Z.rslot)) : (Rr Z t X)ᴴ = Rr Z t Xᴴ :=
  Erg_conjTranspose (rtype Z t) X

/-- The rest embedding intertwines conjugation by the gradings. -/
theorem Rr_grading (X : SiteMat Z.S' (Z.factor t Z.rslot)) :
    PairWord.wgr (fac Z t) * Rr Z t X * PairWord.wgr (fac Z t) =
      Rr Z t (gradingOp (sitePar Z.S' (Z.factor t Z.rslot)) * X *
        gradingOp (sitePar Z.S' (Z.factor t Z.rslot))) :=
  Erg_grading (rtype Z t) X

/-- The slot embedding at the rest slot is the rest embedding of the site matrix. -/
theorem slotEmbed_rslot (y : ℕ → ℕ → ℂ) :
    slotEmbed (fac Z t) Z.rslot (Z.factor t Z.rslot) y = Rr Z t (sm _ y) :=
  slotEmbed_eq_Erg (w := fac Z t) (p := rpos Z t) (rtype Z t) y

/-- The operators of the labelled slot, embedded, as a subalgebra. -/
def rSub : Subalgebra ℂ (Matrix (SpinIdx Z.S' (fac Z t)) (SpinIdx Z.S' (fac Z t)) ℂ) where
  carrier := {M | ∃ X, M = Rr Z t X}
  mul_mem' := by
    rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    exact ⟨X * Y, (Rr_mul Z t X Y).symm⟩
  add_mem' := by
    rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    exact ⟨X + Y, (Rr_add Z t X Y).symm⟩
  algebraMap_mem' c := ⟨c • 1, by
    rw [Algebra.algebraMap_eq_smul_one, Rr_smul, Rr_one]⟩

/-- **The algebra of the labelled factors goes into the labelled slot.** -/
theorem exists_slotRead {x : SiteMat S t}
    (hx : x ∈ Algebra.adjoin ℂ (⋃ i ∈ {i | HasLineCode C t ((F t).factor i)},
      (((F t).factor i).carrier : Set (SiteMat S t)))) :
    ∃ X, cnjBy (Z.W t) x = Rr Z t X := by
  have hle : Algebra.adjoin ℂ (cnjAlg Z t '' ⋃ i ∈ {i | HasLineCode C t ((F t).factor i)},
      (((F t).factor i).carrier : Set (SiteMat S t))) ≤ rSub Z t := by
    apply Algebra.adjoin_le
    rintro _ ⟨y, hy, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hy
    obtain ⟨i, hi, hyi⟩ := hy
    obtain ⟨z, hz⟩ := Z.labelled_slot t i (fun h => h hi) y hyi
    exact ⟨sm _ z, by rw [cnjAlg_apply, hz, slotEmbed_rslot]⟩
  rw [Algebra.adjoin_image] at hle
  exact hle (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩)

variable (G : LabelledGroup (F t))

/-- The labelled group element read on the labelled slot. -/
def slotU (h : G.D) : SiteMat Z.S' (Z.factor t Z.rslot) :=
  (exists_slotRead Z t (G.mem h)).choose

/-- The conjugated group basis element is the rest embedding of the slot unitary. -/
theorem slotU_spec (h : G.D) : cnjBy (Z.W t) (G.u h) = Rr Z t (slotU Z t G h) :=
  (exists_slotRead Z t (G.mem h)).choose_spec

variable (hn : 0 < S.spin t)
include hn

/-- The rest embedding is injective. -/
theorem Rr_injective {X Y : SiteMat Z.S' (Z.factor t Z.rslot)} (h : Rr Z t X = Rr Z t Y) : X = Y := by
  have := nonempty_spinIdx Z t hn
  exact Erg_injective (rtype Z t) h

/-- The slot unitaries are unitary. -/
theorem slotU_unitary (h : G.D) : (slotU Z t G h)ᴴ * slotU Z t G h = 1 := by
  apply Rr_injective Z t hn
  rw [Rr_mul, ← Rr_conjTranspose, ← slotU_spec, cnjBy_conjTranspose,
    ← cnjBy_mul, G.basis.unitary, cnjBy_one, Rr_one]

/-- The slot unitary at zero is the identity. -/
theorem slotU_zero : slotU Z t G 0 = 1 := by
  apply Rr_injective Z t hn
  rw [← slotU_spec, G.basis.unit, cnjBy_one, Rr_one]

/-- The slot unitaries satisfy a projective group law. -/
theorem slotU_law (g h : G.D) : ∃ c : ℂ, slotU Z t G g * slotU Z t G h = c • slotU Z t G (g + h) := by
  obtain ⟨c, hc⟩ := G.basis.law g h
  refine ⟨c, Rr_injective Z t hn ?_⟩
  rw [Rr_mul, Rr_smul, ← slotU_spec, ← slotU_spec, ← slotU_spec, ← cnjBy_mul, hc, cnjBy_smul]

/-- The slot unitaries are homogeneous of their degree. -/
theorem slotU_isHom (h : G.D) :
    IsHom (sitePar Z.S' (Z.factor t Z.rslot)) (G.deg h) (slotU Z t G h) := by
  apply isHom_of_conj
  apply Rr_injective Z t hn
  rw [← Rr_grading, ← slotU_spec, Rr_smul, ← slotU_spec, cnjBy_grading, Algebra.Super.IsHom.conj (fun a b hab => G.basis.homogeneous h a b hab),
    cnjBy_smul]

/-- The nonidentity slot unitaries are traceless. -/
theorem slotU_trace {h : G.D} (hh : h ≠ 0) : trace (slotU Z t G h) = 0 := by
  have := nonempty_spinIdx Z t hn
  have h1 := ntr_Erg (w := fac Z t) (p := rpos Z t) (rtype Z t) (slotU Z t G h)
  rw [show Erg (fac Z t) (rpos Z t) (Z.factor t Z.rslot) (slotU Z t G h) = Rr Z t (slotU Z t G h)
    from rfl, ← slotU_spec] at h1
  unfold Algebra.Super.ntr at h1
  rw [trace_cnjBy] at h1
  have h0 : trace (G.u h) = 0 := by
    have := G.basis.orth 0 h (Ne.symm hh)
    rwa [G.basis.unit, conjTranspose_one, Matrix.one_mul] at this
  rw [h0, zero_div] at h1
  rcases div_eq_zero_iff.mp h1.symm with h2 | h2
  · exact h2
  · rw [trace]
    apply Finset.sum_eq_zero
    intro i _
    have : Fintype.card (Fin (Z.S'.spin (Z.factor t Z.rslot))) = 0 := by exact_mod_cast h2
    rw [Fintype.card_fin] at this
    exact absurd i.isLt (by omega)

/-- The slot unitaries have algebraic entries. -/
theorem slotU_alg (h : G.D) : AlgMat (slotU Z t G h) := by
  have := nonempty_spinIdx Z t hn
  apply algMat_of_Erg (w := fac Z t) (p := rpos Z t) (rtype Z t)
  change AlgMat (Rr Z t (slotU Z t G h))
  rw [← slotU_spec]
  exact algMat_cnjBy Z t (ShiftClock.algMat_of_isAlgebraic (G.basis.algebraic h))

omit hn in
/-- The slot embedding at a slot is the embedding `Erg` of the site matrix. -/
theorem slotEmbed_slot (i : Fin (F t).m) (y : ℕ → ℕ → ℂ) :
    slotEmbed (fac Z t) (Z.slot t i) (Z.factor t (Z.slot t i)) y =
      Erg (fac Z t) ⟨Z.slot t i, by simp [fac]⟩ (Z.factor t (Z.slot t i)) (sm _ y) :=
  slotEmbed_eq_Erg (w := fac Z t) (p := ⟨Z.slot t i, by simp [fac]⟩) (by simp [fac]) y

/-! ### The odd generators of the queer factors -/

/-- The odd generator of a queer factor, as an operator of the labelled slot. -/
def oddC (i : Fin (F t).m) : SiteMat Z.S' (Z.factor t Z.rslot) := sm _ (Z.odd t i)

omit hn in
/-- The rest embedding of the odd Clifford generator is the slot embedding of the odd generator. -/
theorem Rr_oddC (i : Fin (F t).m) :
    Rr Z t (oddC Z t i) = slotEmbed (fac Z t) Z.rslot (Z.factor t Z.rslot) (Z.odd t i) :=
  (slotEmbed_rslot Z t _).symm

variable {i : Fin (F t).m} (hq : Unlab (F t) i ∧ Z.queer t i = true)

include hq in
/-- The odd Clifford generators square to one. -/
theorem oddC_sq : oddC Z t i * oddC Z t i = 1 := by
  apply Rr_injective Z t hn
  rw [Rr_mul, Rr_oddC, Rr_one]
  exact (Z.odd_unitary t i hq.1 hq.2).1

include hq in
/-- The odd Clifford generators are self-adjoint. -/
theorem oddC_herm : (oddC Z t i)ᴴ = oddC Z t i := by
  apply Rr_injective Z t hn
  rw [← Rr_conjTranspose, Rr_oddC]
  exact (Z.odd_unitary t i hq.1 hq.2).2

omit hn in
/-- The odd Clifford generators are odd. -/
theorem oddC_isHom (i : Fin (F t).m) : IsHom (sitePar Z.S' (Z.factor t Z.rslot)) 1 (oddC Z t i) :=
  fun a b hab => Z.odd_odd t i a b hab

omit hn in
/-- The odd Clifford generators have algebraic entries. -/
theorem oddC_alg (i : Fin (F t).m) : AlgMat (oddC Z t i) :=
  fun a b => ShiftClock.mem_algNum.mpr (Z.odd_algebraic t i a b)

/-- Distinct odd Clifford generators anticommute. -/
theorem oddC_anticomm {i' : Fin (F t).m} (hq' : Unlab (F t) i' ∧ Z.queer t i' = true) (hii : i ≠ i')
    (hq : Unlab (F t) i ∧ Z.queer t i = true) :
    oddC Z t i * oddC Z t i' = -(oddC Z t i' * oddC Z t i) := by
  apply Rr_injective Z t hn
  rw [Rr_mul, show -(oddC Z t i' * oddC Z t i) = (-1 : ℂ) • (oddC Z t i' * oddC Z t i) by simp,
    Rr_smul, Rr_mul, Rr_oddC, Rr_oddC]
  rw [Z.odd_anticomm t i i' hii hq.1 hq'.1 hq.2 hq'.2]
  simp

/-- The graded commutant of a factor as a subalgebra. -/
def gCSub (A : Algebra.Super.GradedStarSub (sitePar S t)) : Subalgebra ℂ (SiteMat S t) where
  carrier := Algebra.Super.gradedCommutant (sitePar S t) A.carrier
  mul_mem' := Algebra.Super.gC_mul
  add_mem' := Algebra.Super.gC_add
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Algebra.Super.gC_smul Algebra.Super.gC_one c

include hq in
/-- **The odd generator of a queer factor supercommutes with the labelled group.** -/
theorem oddC_slotU (h : G.D) :
    oddC Z t i * slotU Z t G h = Algebra.Super.sgn (G.deg h) • (slotU Z t G h * oddC Z t i) := by
  -- the site element carried to the odd generator
  have hmem : Rr Z t (oddC Z t i) ∈ cnjBy (Z.W t) '' ((F t).factor i).carrier := by
    rw [Z.queer_slot t i hq.1 hq.2]
    refine ⟨0, natMat (1 : SiteMat Z.S' (Z.factor t (Z.slot t i))), ?_⟩
    rw [slotEmbed_slot, slotEmbed_slot, Rr_oddC, sm_natMat,
      Erg_one (w := fac Z t) (p := ⟨Z.slot t i, by simp [fac]⟩) (by simp [fac]), Matrix.one_mul,
      show sm (Z.factor t (Z.slot t i)) (0 : ℕ → ℕ → ℂ) = (0 : ℂ) • 1 by ext a b; simp [sm],
      Erg_smul (w := fac Z t) (p := ⟨Z.slot t i, by simp [fac]⟩) (by simp [fac]), zero_smul,
      zero_add]
  obtain ⟨xc, hxc, hxcR⟩ := hmem
  -- it is odd
  have hxodd : IsHom (sitePar S t) 1 xc := by
    apply isHom_of_conj
    apply cnjBy_injective Z t
    rw [← cnjBy_grading, hxcR, Rr_grading, (oddC_isHom Z t i).conj, Rr_smul, cnjBy_smul, hxcR]
  -- the labelled group element supercommutes with the factor
  have hgC : G.u h ∈ gCSub t ((F t).factor i) := by
    refine (Algebra.adjoin_le ?_) (G.mem h)
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    have hji : j ≠ i := fun e => hq.1 (e ▸ hj)
    exact fun y hy => (F t).supercommute j i hji x hxj y hy
  have hc := Algebra.Super.gC_comm (fun a b hab => G.basis.homogeneous h a b hab) hgC hxodd hxc
  rw [mul_one] at hc
  have h1 := congrArg (cnjBy (Z.W t)) hc
  rw [cnjBy_mul, cnjBy_smul, cnjBy_mul, slotU_spec, hxcR, ← Rr_mul, ← Rr_mul, ← Rr_smul] at h1
  have h2 := Rr_injective Z t hn h1
  rw [h2, smul_smul, Algebra.Super.sgn_mul_self, one_smul]

end Labelled

/-! ### The group basis of the labelled slot -/

section Basis

variable (Z : SiteSplit C F) (t : Fin S.types) (G : LabelledGroup (F t))

/-- The queer unlabelled factors of the site. -/
def QF : Type := {i : Fin (F t).m // Unlab (F t) i ∧ Z.queer t i = true}

noncomputable instance : Fintype (QF Z t) := by classical exact Subtype.fintype _
noncomputable instance : DecidableEq (QF Z t) := Classical.decEq _

/-- The power `c_i^e`. -/
def cpow (e : ZMod 2) (i : QF Z t) : SiteMat Z.S' (Z.factor t Z.rslot) :=
  if e = 1 then oddC Z t i.1 else 1

/-- The ordered monomial `∏ c_i^{b_i}`. -/
def cmono (b : QF Z t → ZMod 2) : SiteMat Z.S' (Z.factor t Z.rslot) :=
  (List.ofFn fun k : Fin (Fintype.card (QF Z t)) =>
    cpow Z t (b ((Fintype.equivFin (QF Z t)).symm k)) ((Fintype.equivFin (QF Z t)).symm k)).prod

/-- **The group basis of the labelled slot**: `Ut h · ∏ c_i^{b_i}`. -/
def slotBasisU (g : G.D × (QF Z t → ZMod 2)) : SiteMat Z.S' (Z.factor t Z.rslot) :=
  slotU Z t G g.1 * cmono Z t g.2

/-- Its parity. -/
def slotBasisDeg (g : G.D × (QF Z t → ZMod 2)) : ZMod 2 := G.deg g.1 + ∑ i, g.2 i

end Basis

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
