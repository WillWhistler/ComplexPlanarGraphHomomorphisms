module

public import SymPlGH.Evaluation.Odd.Fine.FineExchange
public import SymPlGH.Evaluation.Odd.Fine.OpenedPassNatural
public import SymPlGH.Evaluation.Odd.Fine.LetterProduct
public import SymPlGH.Evaluation.Frames.CarrierHomOpened

/-!
# The opened fine strand is natural for the opened exchanges (Lemmas 15.16 and 15.17)

See Section 15.

The product and unit of the opened fine strand are the openings of the COPY product and of the
unit of ones, read through the tensor comparison (`codeMul_eq`). The physical exchange of two fine
strands is natural for the COPY product of the strand it passes (`exch_copyNatural`, from the
`copyRight` law of the exchange). With the squares of opened passages of carriers (`tensorOpened_throughMul`, `tensorOpened_throughUnit`), the
product and unit of the opened strand are natural for the passages of every strand (`mul_nat`, `unit_nat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open SymPlGH.Even.Record SymPlGH.Evaluation.Symmetric
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- The COPY multiplication is a carrier map of each fine strand. -/
theorem strand_hom_copy (p : Bool) :
    CodeFamily.Carrier.Hom ((d.strandCarrier p).tensor (d.strandCarrier p)) (d.strandCarrier p)
      (coordinateCopy (C := FineProbeLabel S T p))ᴴ :=
  CodeFamily.Carrier.hom_copy_of_carrierMagic _ (d.strandCarrier_magic p)

/-- The all-ones column is a carrier map from the unit carrier to each fine strand. -/
theorem strand_hom_unit (p : Bool) :
    CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC d.codeFamily) (d.strandCarrier p)
      (onesCol (FineProbeLabel S T p)) := by
  have h := (CodeFamily.Carrier.hom_counit (d.strandCarrier p) (d.strandCarrier_rowUnit p)).adjoint
  have e : (CodeFamily.Carrier.onesRow (FineProbeLabel S T p))ᴴ = onesCol (FineProbeLabel S T p) := by
    ext i j
    simp [CodeFamily.Carrier.onesRow, onesCol]
  rwa [e] at h

/-- **The product of the opened strand is the opened COPY product after the tensor comparison.** -/
theorem codeMul_eq (p : Bool) :
    (d.codeAlgebra R hV hp pass p).mul =
      (carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p) hV hp (pass p) (pass p)
          (passesCarrier_tensor R hV hp _ _ (pass p) (pass p))).hom ≫
        carrierHom R hV hp (d.strand_hom_copy p)
          (passesCarrier_tensor R hV hp _ _ (pass p) (pass p)) (pass p) :=
  letterMul_eq R (d.strandCarrier p) coordinateCopy_specialDaggerFrobenius hV hp (d.strand_hom_copy p)
    (d.strand_hom_unit p) (pass p) _

/-- The entry of the adjoint reassociation matrix times `M` at `((x, (y, z)), j)` is `M ((x, y), z)
    j`. -/
theorem assocMat_adj_mul_apply' {A B C W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (M : Matrix ((A × B) × C) W ℂ) (x : A) (y : B) (z : C) (j : W) :
    ((CodeFamily.Carrier.assocMat A B C)ᴴ * M) (x, (y, z)) j = M ((x, y), z) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((x, y), z)]
  · simp [CodeFamily.Carrier.assocMat]
  · rintro ⟨⟨x', y'⟩, z'⟩ _ h
    simp only [conjTranspose_apply, CodeFamily.Carrier.assocMat, of_apply]
    split_ifs with hh
    · obtain ⟨rfl, rfl, rfl⟩ := hh
      exact absurd rfl h
    · simp
  · simp

/-- The entries of the cabled passage of a carrier through two carriers. -/
theorem cableMat_apply {XZ XP XQ : Type} [Fintype XZ] [DecidableEq XZ] [Fintype XP] [DecidableEq XP]
    [Fintype XQ] [DecidableEq XQ] (rP : Matrix (XP × XZ) (XZ × XP) ℂ) (rQ : Matrix (XQ × XZ) (XZ × XQ) ℂ)
    (u : XP) (v : XQ) (w z : XZ) (a : XP) (b : XQ) :
    (CodeFamily.Carrier.assocMat XP XQ XZ * (((1 : Matrix XP XP ℂ) ⊗ₖ rQ) *
        ((CodeFamily.Carrier.assocMat XP XZ XQ)ᴴ * ((rP ⊗ₖ (1 : Matrix XQ XQ ℂ)) *
          CodeFamily.Carrier.assocMat XZ XP XQ)))) ((u, v), w) (z, (a, b)) =
      ∑ w', rP (u, w') (z, a) * rQ (v, w) (w', b) := by
  rw [CodeFamily.Carrier.assocMat_mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  simp only [assocMat_adj_mul_apply', CodeFamily.Carrier.mul_assocMat_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single u (fun x hx => by simp [Ne.symm hx])]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single b (fun y hy => by simp [hy])]
  simp [mul_comm]

/-- The entry of the adjoint COPY matrix at `(x, (u, v))` is `1` when `u = x` and `v = x`, and `0`
    otherwise. -/
theorem copyAdj_apply {Y : Type} [Fintype Y] [DecidableEq Y] (x u v : Y) :
    (coordinateCopy (C := Y))ᴴ x (u, v) = if u = x ∧ v = x then (1 : ℂ) else 0 := by
  by_cases h1 : u = x <;> by_cases h2 : v = x <;> simp [coordinateCopy, conjTranspose_apply, h1, h2]

/-- The exchange of two fine strands is natural for the COPY of the strand it passes, in entries. -/
theorem exch_copy_entries (p' p : Bool) (y : FineProbeLabel S T p) (w z : FineProbeLabel S T p')
    (a b : FineProbeLabel S T p) :
    ∑ w', d.exch p' p (y, w) (w', b) * d.exch p' p (y, w') (z, a) =
      if b = a then d.exch p' p (y, w) (z, b) else 0 := by
  have h := congrFun (congrFun (d.F.exchange p' p).copyRight (w, y)) ((b, a), z)
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply] at h
  simp only [copyAdj_apply, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, ite_and] at h
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero] at h
  rw [show successiveCablePassage (secondProbeExchange (d.F.exchange p' p).exchange)
      (secondProbeExchange (d.F.exchange p' p).exchange) (w, y, y) ((b, a), z) =
      (passageBlock (secondProbeExchange (d.F.exchange p' p).exchange) y b *
        passageBlock (secondProbeExchange (d.F.exchange p' p).exchange) y a) w z from rfl] at h
  rw [Matrix.mul_apply] at h
  simp only [passageBlock, secondProbeExchange, submatrix_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk] at h
  refine h.symm.trans ?_
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Ne.symm hab]

/-- **The exchange of two fine strands is natural for the COPY product of the strand it passes**
(Lemma 15.16: `R` is natural for COPY on both strands). -/
theorem exch_copyNatural (p' p : Bool) :
    d.exch p' p * ((1 : Matrix (FineProbeLabel S T p') (FineProbeLabel S T p') ℂ) ⊗ₖ
        (coordinateCopy (C := FineProbeLabel S T p))ᴴ) =
      ((coordinateCopy (C := FineProbeLabel S T p))ᴴ ⊗ₖ
          (1 : Matrix (FineProbeLabel S T p') (FineProbeLabel S T p') ℂ)) *
        (CodeFamily.Carrier.assocMat (FineProbeLabel S T p) (FineProbeLabel S T p) (FineProbeLabel S T p') *
          (((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ d.exch p' p) *
          ((CodeFamily.Carrier.assocMat (FineProbeLabel S T p) (FineProbeLabel S T p') (FineProbeLabel S T p))ᴴ *
            ((d.exch p' p ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) *
              CodeFamily.Carrier.assocMat (FineProbeLabel S T p') (FineProbeLabel S T p)
                (FineProbeLabel S T p))))) := by
  ext ⟨y, w⟩ ⟨z, ⟨a, b⟩⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, copyAdj_apply, mul_ite, ite_mul,
    mul_one, one_mul, mul_zero, zero_mul, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [cableMat_apply]
  simp_rw [mul_comm (d.exch p' p (y, _) (z, a))]
  rw [exch_copy_entries]
  by_cases hab : b = a
  · subst hab; rfl
  · simp [hab]

/-- **The product of the opened strand is natural for the opened passages of the strands**
(Lemma 15.16). -/
theorem mul_nat (p' p : Bool) :
    ((d.codeExchange R hV hp pass).detector p').Natural (d.codeAlgebra R hV hp pass p).mul := by
  unfold DetectorPassage.Natural
  rw [codeMul_eq]
  exact tensorOpened_cable_mul R hV hp (pass p') (pass p) (d.strand_hom_copy p) (d.exch_hom p' p)
    (by rw [d.exch_copyNatural]; simp only [Matrix.mul_assoc])

include hV in
/-- Every component passes the unit carrier. -/
theorem passes_unitC :
    PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (CodeFamily.Carrier.unitC d.codeFamily) sort R.ι) (V * Vᴴ) :=
  copies_passes R hV Unit

/-- **The unit of the opened strand is the opened unit of ones after the unit comparison.** -/
theorem codeUnit_eq (p : Bool) :
    (d.codeAlgebra R hV hp pass p).unit =
      (unitCarrierIso R hV hp (d.passes_unitC R hV)).hom ≫
        carrierHom R hV hp (d.strand_hom_unit p) (d.passes_unitC R hV) (pass p) :=
  letterUnit_eq R (d.strandCarrier p) coordinateCopy_specialDaggerFrobenius hV hp (d.strand_hom_copy p)
    (d.strand_hom_unit p) (pass p) _

/-- **The exchange of two fine strands has the unit flip on the strand it passes** (Lemma 15.16). -/
theorem exch_unitNatural (p' p : Bool) :
    d.exch p' p * (((1 : Matrix (FineProbeLabel S T p') (FineProbeLabel S T p') ℂ) ⊗ₖ
        onesCol (FineProbeLabel S T p)) * (CodeFamily.Carrier.rightUnitorMat (FineProbeLabel S T p'))ᴴ) =
      (onesCol (FineProbeLabel S T p) ⊗ₖ (1 : Matrix (FineProbeLabel S T p') (FineProbeLabel S T p') ℂ)) *
        (CodeFamily.Carrier.leftUnitorMat (FineProbeLabel S T p'))ᴴ := by
  have hM : ((1 : Matrix (FineProbeLabel S T p') (FineProbeLabel S T p') ℂ) ⊗ₖ
      onesCol (FineProbeLabel S T p)) * (CodeFamily.Carrier.rightUnitorMat (FineProbeLabel S T p'))ᴴ =
      Matrix.of fun (q : FineProbeLabel S T p' × FineProbeLabel S T p) z => if q.1 = z then (1 : ℂ) else 0 := by
    ext ⟨z', c⟩ z
    simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, onesCol,
      CodeFamily.Carrier.rightUnitorMat, eq_comm]
    split_ifs <;> simp
  have hN : (onesCol (FineProbeLabel S T p) ⊗ₖ (1 : Matrix (FineProbeLabel S T p') (FineProbeLabel S T p') ℂ)) *
      (CodeFamily.Carrier.leftUnitorMat (FineProbeLabel S T p'))ᴴ =
      Matrix.of fun (q : FineProbeLabel S T p × FineProbeLabel S T p') z => if q.2 = z then (1 : ℂ) else 0 := by
    ext ⟨y, w⟩ z
    simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, onesCol,
      CodeFamily.Carrier.leftUnitorMat, eq_comm]
    split_ifs <;> simp
  rw [hM, hN]
  ext ⟨y, w⟩ z
  have hs := (d.F.exchange p' p).units.second y w z
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Fintype.sum_eq_single z (fun x hx => by simp [hx])]
  simp only [ite_true]
  exact hs

/-- **The unit of the opened strand is natural for the opened passages of the strands** (Lemma 15.16,
the unit flips). -/
theorem unit_nat (p' p : Bool) :
    ((d.codeExchange R hV hp pass).detector p').Natural (d.codeAlgebra R hV hp pass p).unit := by
  unfold DetectorPassage.Natural
  rw [codeUnit_eq]
  exact tensorOpened_cable_unit R hV hp (pass p') (pass p) (d.passes_unitC R hV) (d.strand_hom_unit p)
    (d.exch_hom p' p) (d.exch_unitNatural p' p)

/-- **The opened fine strand at a component is a strand component** (Lemma 15.16), given that
the opened readers are natural for the opened exchanges of the strands (Lemma 15.16, covariance)
and the class of actual arrows. -/
def strandComponentOfFine (hk : 0 < (cornerRefFrobenius hV).k) (p : Bool)
    (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (vac : Fin (d.codeFamily.slotCount sort p))
    (hz : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R p vac (d.root p)) = Vᴴ)
    (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)
    (proj_nat : ∀ p' a, ((d.codeExchange R hV hp pass).detector p').Natural (d.codeProj R hV hp pass p a))
    (Act : CodeActual (d := d) (R := R) (hV := hV) (hp := hp) (pass := pass) p) :
    StrandComponent (d.fineRead R hV hp pass hk) :=
  d.strandComponentOfCode R hV hp pass hk p full vac hz hmin (d.codeExchange R hV hp pass)
    (fun p' => d.unit_nat R hV hp pass p' p) (fun p' => d.mul_nat R hV hp pass p' p) proj_nat Act

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
