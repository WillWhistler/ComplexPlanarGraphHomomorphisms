module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopy
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreField

/-!
# The entries of the copies of the centre of the cell lie in the field of the record (Lemma 15.17)

Lemma 15.17 (the bundle columns over the whole old reference), Lemma 15.17
(the lifted block units `p̂_i`), Lemma 13.19 (the column chain from the old reference into the regular
frame).

* `Fine.RefChain.compMulOf_overL`: the product of the reference of a column chain is over a field containing the
  chain, its scale and the target product: `c (e_a e_b) = K^* ((K e_a)(K e_b))`.
* `RNatCell.centreCol_overL`: the bundle columns of the code of the centre are over the field.
* `RNatCell.centreCopyField_zWord`: **the entries of the copies of the centre of the cell lie in the field of the
  record** (`CentreCopyField` at the code of the centre), when the field contains the entries of the code of the centre
  and of the slot embeddings (`centreEntries`) and the coordinates of the resolution.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {k' : ℕ} {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ}

/-- **The product of the reference of a column chain is over a field containing the chain, its scale and the target
product**: `c (e_a e_b) = K^* K (e_a e_b) = K^* ((K e_a)(K e_b))`. -/
theorem RefChain.compMulOf_overL {L : ExactFieldPresentation} (conj : L.K →+* L.K)
    (hconj : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z)) (Ch : RefChain R m' η')
    (hK : MatOverL L Ch.K) (hc : Ch.c ∈ L.complexEmbedding.range) (hm : MatOverL L m') :
    MatOverL L (F.compMulOf sort R.ι) := by
  rintro i ⟨a, b⟩
  set ea : Matrix (Fin k) Unit ℂ := Matrix.of fun j _ => if j = a then 1 else 0 with hea_def
  set eb : Matrix (Fin k) Unit ℂ := Matrix.of fun j _ => if j = b then 1 else 0 with heb_def
  have he : (frobeniusLeftAction (F.compMulOf sort R.ι) ea * eb) i () = F.compMulOf sort R.ι i (a, b) := by
    simp [hea_def, heb_def, Matrix.mul_apply, frobeniusLeftAction_apply]
  have hs : Ch.c • (frobeniusLeftAction (F.compMulOf sort R.ι) ea * eb) =
      Ch.Kᴴ * (frobeniusLeftAction m' (Ch.K * ea) * (Ch.K * eb)) := by
    rw [← Ch.mul, ← Matrix.mul_assoc, Ch.iso, Matrix.smul_mul, Matrix.one_mul]
  have hea : MatOverL L ea := MatOverL.of_zero_one fun j _ => by
    by_cases h : j = a <;> simp [hea_def, h]
  have heb : MatOverL L eb := MatOverL.of_zero_one fun j _ => by
    by_cases h : j = b <;> simp [heb_def, h]
  have hL : MatOverL L (frobeniusLeftAction m' (Ch.K * ea)) := fun x y => by
    rw [frobeniusLeftAction_apply]
    exact Subring.sum_mem _ fun t _ => Subring.mul_mem _ (hm _ _) ((hK.mul hea) t ())
  have hR := ((hK.conjTranspose conj hconj).mul (hL.mul (hK.mul heb))) i ()
  obtain ⟨z, hz⟩ := hc
  have e : F.compMulOf sort R.ι i (a, b) =
      Ch.c⁻¹ * (Ch.Kᴴ * (frobeniusLeftAction m' (Ch.K * ea) * (Ch.K * eb))) i () := by
    rw [← he, ← hs, Matrix.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ Ch.c_ne]
  rw [e]
  exact Subring.mul_mem _ ⟨z⁻¹, by rw [map_inv₀, hz]⟩ hR

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K)

include E hK in
/-- **The product of the old reference is over the field of the record**: it is tied by the chain of the old
reference to the product of the regular frame, read from the product of the record. -/
theorem oldMul_overL : MatOverL X.L (S.outer.compMulOf Y.O.sort Y.O.res.ι) :=
  RefChain.compMulOf_overL X.conj X.hconj (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R') hK
    ⟨_, map_natCast _ _⟩ fun i p => ⟨_, realize_hm N R' X E i p.1 p.2⟩

variable {Y}

include E hK in
/-- **The bundle columns of the code of the centre are over the field of the record** when the field contains the
entries of the code of the centre and the old reference is over the field. -/
theorem centreCol_overL (hE : ∀ z ∈ centreEntries Y Cd, z ∈ X.L.complexEmbedding.range)
    (hO : MatOverL X.L Y.O.res.ι) (a : (zWordCode Y).codeR.H) : MatOverL X.L (centreCol Y (zWordCode Y) a) := by
  have hm := oldMul_overL Y N R' X E hK
  have hv : ∀ z, MatOverL X.L (centreColVec Y (zWordCode Y) a z) := fun z =>
    (hO.conjTranspose X.conj X.hconj).mul fun τ _ => centreEntries_rangeIso hE _ a
  unfold centreCol
  refine MatOverL.sum _ fun y _ => MatOverL.sum _ fun z _ => MatOverL.kron ?_ (MatOverL.single _ _)
  intro i j
  simp only [frobRight, Matrix.of_apply]
  exact Subring.sum_mem _ fun t _ => Subring.mul_mem _ (hm i (j, t)) (hv z t ())

include E hK in
/-- **The entries of the copies of the centre of the cell lie in the field of the record** (`CentreCopyField` at the
code of the centre), when the field contains the entries of the code of the centre and of the slot embeddings and the
coordinates of the resolution and of the old reference are over the field. -/
theorem centreCopyField_zWord (hE : ∀ z ∈ centreEntries Y Cd, z ∈ X.L.complexEmbedding.range)
    (hR : MatOverL X.L R'.ι) (hO : MatOverL X.L Y.O.res.ι) {zs : N.τ} {hZ : N.G.code zs = (zWordCode Y).codeR} :
    CentreCopyField Y N R' (zWordCode Y) zs hZ X where
  vec h h' := conjTranspose_mul_overL X.conj X.hconj (centreEntries_m hE) (centreEntries_η hE) (h, h') ()
  image i _ t := copyImage_overL X.conj X.hconj R' hR (fun s x => centreEntries_gmat hE s x) (Sum.inr zs) i _ t
  col a := centreCol_overL N R' X E hK hE hO a

end SymPlGH.Evaluation.Odd.Record.RNatCell
