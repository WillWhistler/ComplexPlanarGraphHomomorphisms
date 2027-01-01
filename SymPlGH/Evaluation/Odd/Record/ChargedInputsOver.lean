module

public import SymPlGH.Evaluation.Odd.Record.ChargedInputsExist
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimCat

/-!
# The odd record inputs on the charged datum over a field containing given algebraic numbers

Theorem 15.1, Lemma 15.23 (the entries of the datum lie in a number field),
Lemma 15.17, Section 15 (the realization of the maps of the old reference on the record is
defined over the field of the record when the coordinates of the two references are).

`exists_chargedInputData_over`: the data of `exists_chargedInputData`, with a record field whose complex embedding
contains a further finite set `T` of algebraic numbers (in the application, the entries of the coordinates of the
regular ranges of the old and of the extended frame); the data on the resolved frame of the slot resolution
(`exists_resolvedChargedData_over`), whose record field is the one of `exists_lift_covering` for the entries of the
charged datum together with the coupon values and `T`.

`ResolvedChargedData.emb_mul_eq`, `unitVecC_eq`, `emb_passage_eq`: the product, unit and passages of the record
datum read in `ℂ` are the product, unit and passages of the resolved frame; on a slot resolution
(`ChargedInputData.emb_mul_eq`, `unitVecC_eq`, `emb_passage_eq`) the compressed product, unit and passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.CopyPartition

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P}

variable (D : FramedProductData P Rp) (period : ℕ) [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
  (V W : ℕ → F.Carrier (Fin qP)) (letterSort : Fin (2 * period) → σ)
  (rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a))
/-- **The data of the odd record on the charged letters over a field containing a given finite set of
algebraic numbers** (Section 15): the data on the resolved frame of `R` (`exists_resolvedChargedData_over`). -/
theorem exists_chargedInputData_over (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y))
    (ι_algebraic : ∀ x i, IsAlgebraic ℚ (R.ι x i))
    (mateV : ∀ n m, (n + m) % period = 0 → ∀ (s : σ) (j l : F.X s), passageBlock ((V m).pass s) j l =
      ((passageBlock ((V n).pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _))
    (mateW : ∀ n m, (n + m) % period = 0 → ∀ (s : σ) (j l : F.X s), passageBlock ((W m).pass s) j l =
      ((passageBlock ((W n).pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _))
    (carrier_algebraic : ∀ a s u v, IsAlgebraic ℚ (((chargedCarrier period V W a).pass s) u v))
    (reader_algebraic : ∀ a x u v, IsAlgebraic ℚ ((rd a).proj x u v))
    (rootC : ℂ) (root_ne : rootC ≠ 0) (root_algebraic : IsAlgebraic ℚ rootC)
    (seed : Bool → Fin qP → ℂ) (norm : ∀ s, ∑ y, starRingEnd ℂ (seed s y) * seed s y = 1)
    (seed_algebraic : ∀ s y, IsAlgebraic ℚ (seed s y))
    (T : Finset ℂ) (T_algebraic : ∀ z ∈ T, IsAlgebraic ℚ z) :
    ∃ X : ChargedInputData D period R V W letterSort rd, X.seed = seed ∧ X.L.complexEmbedding X.root = rootC ∧
      X.fields = recordFields D X.ι ∧ X.block = recordBlock D ∧ X.invRoot = rootC⁻¹ ∧
      ∀ z ∈ T, z ∈ X.L.complexEmbedding.range := by
  obtain ⟨X, h1, h2, h3, h4, h5, h6, h7⟩ := exists_resolvedChargedData_over D period letterSort
    ((chargedCLetters period V W).resolvedLetters R) (fun a => R.sortPoints full (letterSort a))
    (fun a => (rd a).resolved R full) (CodeFamily.SlotResolution.pos _ R full)
    (R.resolvedFrame_algebraic cross_algebraic ι_algebraic)
    (ofOld_resolvedLetters_algebraic R (2 * period) (fun _ => qP) (chargedCarrier period V W) (Charged.dual period)
      ι_algebraic carrier_algebraic)
    (fun a => R.sortPoints_algebraic full cross_algebraic ι_algebraic (letterSort a)) reader_algebraic
    (ofOld_resolvedLetters_mates R (2 * period) (fun _ => qP) (chargedCarrier period V W) (Charged.dual period)
      (fun _ => rfl) (chargedMates period V W mateV mateW))
    ((chargedReadersRight period R V W letterSort rd full).on _)
    rootC root_ne root_algebraic seed norm seed_algebraic T T_algebraic
  exact ⟨ChargedInputData.ofResolved X (h7 (chargedReadersRight period R V W letterSort rd full)), h1, h2, h3, h4, h5,
    h6⟩


namespace ResolvedChargedData

variable {D period} {slots : σ → ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort}
  {reader : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort reader)

/-- The product of the record datum read in `ℂ` is the product of the frame. -/
theorem emb_mul_eq (i a b : Fin X.base.rdim) :
    X.L.complexEmbedding (X.base.mul i (a, b)) = Fr.mul i (a, b) :=
  X.hf _ (X.complexData.mul_mem i (a, b))

/-- The unit of the record datum read in `ℂ` is the unit of the frame. -/
theorem unitVecC_eq (i : Fin X.base.rdim) : Fr.unit i = X.base.unitVecC i :=
  (X.hf _ (X.complexData.unit_mem i)).symm

/-- The product of the datum read at the kept letters read in `ℂ` is the product of the frame. -/
theorem embK_mul_eq (i a b : Fin X.baseK.rdim) : X.L.complexEmbedding (X.baseK.mul i (a, b)) = Fr.mul i (a, b) :=
  X.hfK _ (X.complexDataK.mul_mem i (a, b))

/-- The unit of the datum read at the kept letters read in `ℂ` is the unit of the frame. -/
theorem unitVecCK_eq (i : Fin X.baseK.rdim) : Fr.unit i = X.baseK.unitVecC i :=
  (X.hfK _ (X.complexDataK.unit_mem i)).symm

/-- The passage of the record datum through a letter read in `ℂ` is the passage of the frame through its charged
letter. -/
theorem emb_passage_eq (a : Fin (Charged.dLetters period)) (y' : Fin qP) (v u : Fin X.base.rdim) (y : Fin qP) :
    X.L.complexEmbedding (X.base.passage a (y', v) (u, y)) = Lt.pass (Charged.chargeOf period a) (y', v) (u, y) :=
  X.hf _ (X.complexData.passage_mem a (y', v) (u, y))

end ResolvedChargedData

namespace ChargedInputData

variable {D period R V W letterSort rd} (X : ChargedInputData D period R V W letterSort rd)

/-- The product of the record datum read in `ℂ` is the compressed frame product. -/
theorem emb_mul_eq (i a b : Fin X.base.rdim) :
    X.L.complexEmbedding (X.base.mul i (a, b)) = F.compMulOf sort R.ι i (a, b) :=
  X.toResolved.emb_mul_eq i a b

/-- The unit of the record datum read in `ℂ` is the compressed frame unit. -/
theorem unitVecC_eq (i : Fin X.base.rdim) : R.unitCol i () = X.base.unitVecC i :=
  X.toResolved.unitVecC_eq i

/-- The passage of the record datum through a letter read in `ℂ` is the compressed passage of its carrier. -/
theorem emb_passage_eq (a : Fin (Charged.dLetters period)) (y' : Fin qP) (v u : Fin X.base.rdim) (y : Fin qP) :
    X.L.complexEmbedding (X.base.passage a (y', v) (u, y)) =
      F.compPass (chargedDCarrier period V W a) sort R.ι (y', v) (u, y) := by
  refine (X.toResolved.emb_passage_eq a y' v u y).trans ?_
  exact congrFun (congrFun (SymPlGH.Even.Record.ofOld_passage (2 * period) (fun _ => qP) (chargedCarrier period V W)
    (Charged.dual period) sort R.ι (Charged.chargeOf period a)) (y', v)) (u, y)

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
