module

public import SymPlGH.Paper.Section15RefinedSlotRes
public import SymPlGH.Paper.Section15RefineTensor
public import SymPlGH.Evaluation.Odd.Fine.FineReaderEnds
public import SymPlGH.Evaluation.Frames.SlotImageLiteral
public import SymPlGH.Even.Record.ActionReaderRight

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opened readers of the fine strands are cut natural at the refined reference (Lemma 15.17(b))

Let `c` be a component of the fine opening, `Z` a realization of the centre code over the fine codes and `Pc p` the
passages of the centre code through the two fine strands. The fine codes and the centre code form the refined family,
with the refined reference `refinedRes c Z` and the column chain `refinedChain c Z` from the reference of `c`.

* `chainMat_compSlotImage`: the chain carries the slot image of a point at an old slot to the slot image of the same
  point at the position of that slot in the frame with the new slots placed first (`oldSlotPos`); the slot images are the
  regular projections of the literal slot columns, and a column constant in the new slots is the old column read at
  the old labels (`headChain_slotColumn`).
* `indMat_actionReader`: the realization of an opened action reader `∑ₓ R(h_x) ⊗ ρ_x` along the chain is the opened
  action reader of the chained images `K h_x`.
* `indMat_slotReader_right`: so the realized opened reader of an old slot is the opened reader at the corresponding
  slot of the extended reference, and it commutes with the whole extended reference acting on the right through the
  passages, for a reader of the extended family.
* `cornerExtend_mat_compressEnd`: the endomorphism of a letter compressed from a matrix `Θ` extends back to
  `Θ (V Vᴴ ⊗ 1)`.
* `cutNatural_reader`: the reader of a fine strand, natural for the passage of the centre code through the strand,
  is a reader of the refined family (`CodeFamily.Reader.extendNew`); hence the opened reader of the strand at a slot,
  extended from the corner of `c`, is cut natural at every corner `V'` of the refined reference under the image of
  the corner of `c`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open scoped Kronecker

section Positions

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {n : ℕ} (w : Fin (n + 2) → σ)

/-- The position of an old slot in the frame with `M` new slots placed first. -/
def oldSlotPos (M : ℕ) (j : Fin (n + 2)) : Fin ((n + M) + 2) := ⟨j.val + M, by omega⟩

/-- The label of an old slot of a tuple of the extended frame, as a point. -/
theorem pt_oldPart : ∀ (M : ℕ) (new : Fin M → σ) (z : F.Tup (extSort w M new)) (j : Fin (n + 2)),
    (⟨w j, F.oldPart w M new z j⟩ : F.Pt) = ⟨extSort w M new (oldSlotPos M j), z (oldSlotPos M j)⟩
  | 0, _, _, _ => rfl
  | M + 1, new, z, j => pt_oldPart M (Fin.tail new) (Fin.tail z) j

end Positions

section Chain

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {M : ℕ} {new : Fin M → σ'} {k k' : ℕ}
  (R' : F.SlotResolution (extSort (e ∘ old) M new) k') (R : (F.restrictSorts e).SlotResolution old k)
  (he : Function.Injective e)

include he in
theorem sigma_restrict_eq_iff {a a' : σ} (b : F.X (e a)) (b' : F.X (e a')) :
    ((⟨a, b⟩ : (F.restrictSorts e).Pt) = ⟨a', b'⟩) ↔ ((⟨e a, b⟩ : F.Pt) = ⟨e a', b'⟩) := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    have h1 : e a = e a' := congrArg Sigma.fst h
    have h2 := he h1
    subst h2
    have h3 : b = b' := eq_of_heq (Sigma.mk.inj h).2
    rw [h3]

include he in
/-- **The old slot column, made constant in the new slots, is the slot column at the old position.** -/
theorem headChain_slotColumn (j : Fin (n + 2)) (s : σ) :
    F.headChain (e ∘ old) M new *
        @id (Matrix (F.Tup (e ∘ old)) (F.X (e s)) ℂ) ((F.restrictSorts e).slotColumn old j s) =
      F.slotColumn (extSort (e ∘ old) M new) (oldSlotPos M j) (e s) := by
  ext z x
  have h := congrFun (F.headChain_mulVec (e ∘ old) M new
    (fun t => (F.restrictSorts e).slotColumn old j s t x)) z
  have hp := pt_oldPart F (e ∘ old) M new z j
  change (F.headChain (e ∘ old) M new *ᵥ (fun t => (F.restrictSorts e).slotColumn old j s t x)) z = _
  rw [h]
  simp only [slotColumn, Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  rw [sigma_restrict_eq_iff he, ← hp]
  rfl

include he in
/-- **The chain carries the slot images of the old reference to the slot images at the old positions.** -/
theorem chainMat_compSlotImage (s : σ) (x : F.X (e s)) (j : Fin (n + 2)) :
    chainMat R' R * (F.restrictSorts e).compSlotImage old R ⟨s, x⟩ j =
      F.compSlotImage (extSort (e ∘ old) M new) R' ⟨e s, x⟩ (oldSlotPos M j) := by
  have hold : (F.restrictSorts e).compSlotImage old R ⟨s, x⟩ j =
      R.ιᴴ * ((F.restrictSorts e).regularProjectionOn old *
        ((F.restrictSorts e).slotColumn old j s).submatrix id (fun _ : Unit => x)) := by
    rw [← slotImageOn_eq_regular]
    rfl
  have hnew : F.compSlotImage (extSort (e ∘ old) M new) R' ⟨e s, x⟩ (oldSlotPos M j) =
      R'.ιᴴ * (F.regularProjectionOn (extSort (e ∘ old) M new) *
        (F.slotColumn (extSort (e ∘ old) M new) (oldSlotPos M j) (e s)).submatrix id (fun _ : Unit => x)) := by
    rw [← slotImageOn_eq_regular]
    rfl
  have hQ : R.ιᴴ * (F.restrictSorts e).regularProjectionOn old = R.ιᴴ := by
    rw [← R.range, ← Matrix.mul_assoc, R.iso, Matrix.one_mul]
  have hQ' : R'.ιᴴ * F.regularProjectionOn (extSort (e ∘ old) M new) = R'.ιᴴ := by
    rw [← R'.range, ← Matrix.mul_assoc, R'.iso, Matrix.one_mul]
  have hc : R'.ιᴴ * F.headChain (e ∘ old) M new * (oldι R * (oldι R)ᴴ) = R'.ιᴴ * F.headChain (e ∘ old) M new := by
    have h := congrArg (R'.ιᴴ * ·) (regular_chain R' R he)
    simp only [← Matrix.mul_assoc, R'.iso, Matrix.one_mul] at h
    rw [← Matrix.mul_assoc, h]
  set c : Matrix (F.Tup (e ∘ old)) Unit ℂ :=
    ((F.restrictSorts e).slotColumn old j s).submatrix id (fun _ : Unit => x)
  have hcol : F.headChain (e ∘ old) M new * c =
      (F.slotColumn (extSort (e ∘ old) M new) (oldSlotPos M j) (e s)).submatrix id (fun _ : Unit => x) := by
    rw [mul_submatrix_id_right, ← headChain_slotColumn he]
    rfl
  rw [hold, hnew, ← Matrix.mul_assoc R'.ιᴴ, hQ', ← hcol, ← Matrix.mul_assoc R.ιᴴ, hQ]
  change chainMat R' R * ((oldι R)ᴴ * c) = _
  calc chainMat R' R * ((oldι R)ᴴ * c) = R'.ιᴴ * F.headChain (e ∘ old) M new * (oldι R * (oldι R)ᴴ) * c := by
        simp only [chainMat, oldι, Matrix.mul_assoc]
    _ = _ := by rw [hc, Matrix.mul_assoc]

theorem rightMulM_eq_frobRight_of {G : Type} [Fintype G] (m : Matrix G (G × G) ℂ) (w : G → ℂ) :
    rightMulM m w = frobRight m (Matrix.of fun t (_ : Unit) => w t) := by
  ext a b
  rfl

variable {Y : Type} [Fintype Y] [DecidableEq Y] {X : Type} [Fintype X]

include he in
/-- **The realization of an opened action reader along the chain** is the opened action reader of the chained images
of the points. -/
theorem indMat_actionReader (h : X → Fin k → ℂ) (ρ : X → Matrix Y Y ℂ) :
    indMat (F.compMulOf (extSort (e ∘ old) M new) R'.ι) R.unitCol (chainMat R' R)
        (actionReader ((F.restrictSorts e).compMulOf old R.ι) h ρ) =
      actionReader (F.compMulOf (extSort (e ∘ old) M new) R'.ι)
        (fun x t => (chainMat R' R * Matrix.of fun t' (_ : Unit) => h x t') t ()) ρ := by
  set m := (F.restrictSorts e).compMulOf old R.ι
  set m' := F.compMulOf (extSort (e ∘ old) M new) R'.ι
  set K := chainMat R' R
  have hmul := chainMat_mul R' R he
  have hL : ∀ (m₀ : Matrix (Fin k) (Fin k × Fin k) ℂ) {η₀ : Matrix (Fin k) Unit ℂ}
      (laws : SpecialDaggerFrobeniusMatrix m₀ η₀ 1) (h₀ : X → Fin k → ℂ), LeftLin m₀ (actionReader m₀ h₀ ρ) :=
    fun m₀ _ laws h₀ a => actionReader_left_comm laws h₀ ρ (frobeniusLeftAction_intertwines _ _ laws.assoc)
  have hL' : ∀ (h₀ : X → Fin k' → ℂ), LeftLin m' (actionReader m' h₀ ρ) := fun h₀ a =>
    actionReader_left_comm R'.specialDaggerFrobenius h₀ ρ
      (frobeniusLeftAction_intertwines _ _ R'.specialDaggerFrobenius.assoc)
  have hwire : actionReader m' (fun x t => (K * Matrix.of fun t' (_ : Unit) => h x t') t ()) ρ *
      (K ⊗ₖ (1 : Matrix Y Y ℂ)) = (K ⊗ₖ (1 : Matrix Y Y ℂ)) * actionReader m h ρ := by
    unfold actionReader
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, rightMulM_eq_frobRight_of,
      rightMulM_eq_frobRight_of]
    congr 1
    exact frobRight_col K hmul _
  have h0 := eq_zero_of_leftLin_wire R'.specialDaggerFrobenius K (chainMat_unit R' R he)
    (G := indMat m' R.unitCol K (actionReader m h ρ) -
      actionReader m' (fun x t => (K * Matrix.of fun t' (_ : Unit) => h x t') t ()) ρ)
    (leftLin_sub (leftLin_indMat R'.specialDaggerFrobenius K _) (hL' _))
    (by rw [Matrix.sub_mul, indMat_wire R.specialDaggerFrobenius K hmul (hL m R.specialDaggerFrobenius h), hwire,
      sub_self])
  exact sub_eq_zero.mp h0

include he in
/-- The chained coordinate idempotents of an old slot are the compressed slot images at its old position. -/
theorem chainMat_slotIdem (s : σ) (i : Fin ((F.restrictSorts e).slotCount old s)) :
    (fun (x : F.X (e s)) (t : Fin k') =>
        (chainMat R' R * Matrix.of fun t' (_ : Unit) => slotIdem R s i x t') t ()) =
      fun x a => compSlotCols R' (e s) (oldSlotPos M ((F.restrictSorts e).slotAt old s i)) a x := by
  funext x a
  rw [compSlotCols_apply, ← chainMat_compSlotImage R' R he s x]
  rfl

variable {P : F.Carrier Y}

include he in
/-- **The realized opened reader of an old slot is right-linear for the whole extended reference**, for a reader
of the extended family whose projections are those of the old reader. -/
theorem indMat_slotReader_right {s : σ} (ρ : F.Reader P (e s)) (i : Fin ((F.restrictSorts e).slotCount old s))
    (t : R'.refAlg) :
    indMat (F.compMulOf (extSort (e ∘ old) M new) R'.ι) R.unitCol (chainMat R' R)
        (actionReader ((F.restrictSorts e).compMulOf old R.ι) (slotIdem R s i) ρ.proj) * extRight R' P t =
      extRight R' P t * indMat (F.compMulOf (extSort (e ∘ old) M new) R'.ι) R.unitCol (chainMat R' R)
        (actionReader ((F.restrictSorts e).compMulOf old R.ι) (slotIdem R s i) ρ.proj) := by
  rw [indMat_actionReader R' R he, chainMat_slotIdem R' R he]
  unfold extRight
  rw [openedRight_eq_rightActM (R'.compPass_unitary' _).1 (R'.compPass_unitary' _).2 (R'.compPass_mul' _)]
  exact actionReader_right_comm _ _ (openedSlotReader_right R' ρ _) _

end Chain

section Letter

open CategoryTheory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {r : ℕ} {V : Matrix X (Fin r) ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}
  {L : Type} {Dl : L → OpenedLetterData laws std hV hp} {a : L}

theorem one_conj_mul {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    (1 : Matrix α α ℂ)ᴴ * A * 1 = A := by
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- **The compressed endomorphism of a letter, extended back to the whole reference**, is the matrix it compresses,
cut by the projection of the corner. -/
theorem cornerExtend_mat_compressEnd {Θ : Matrix (X × (Dl a).Y) (X × (Dl a).Y) ℂ}
    (h : OpenedLetterData.Commutes Dl a Θ) :
    cornerExtend V (BimCat.mat (BalObj.hom (OpenedLetterData.compressEnd h))) =
      Θ * ((V * Vᴴ) ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ)) := by
  have hb : BalObj.bQ (letterObj (openedLetters Dl) a) = 1 := rfl
  have hm : BimCat.mat (BalObj.hom (OpenedLetterData.compressEnd h)) = (Dl a).Wᴴ * Θ * (Dl a).W := by
    rw [BalObj.mat_eq_bflat, OpenedLetterData.bflat_compressEnd, hb]
    exact one_conj_mul (α := Fin r × (Dl a).Y) _
  rw [hm]
  unfold cornerExtend
  change (V ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ)) *
      ((V ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ))ᴴ * Θ * (V ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ))) *
      (Vᴴ ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ)) = _
  have hid : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV.iso, Matrix.one_mul]
  rw [conjTranspose_kronecker, conjTranspose_one]
  calc (V ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ)) *
        ((Vᴴ ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ)) * Θ * (V ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ))) *
        (Vᴴ ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ))
      = ((V * Vᴴ) ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ)) * Θ * ((V * Vᴴ) ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ)) := by
        rw [← cornerKron_mul]
        simp only [Matrix.mul_assoc]
    _ = Θ * (((V * Vᴴ) ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ)) * ((V * Vᴴ) ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ))) := by
        rw [← h.left _ hp, Matrix.mul_assoc]
    _ = _ := by rw [cornerKron_mul, hid]

end Letter


section Reader

open CategoryTheory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine.FineCodeData

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d) (Z : CentreRealization d)

/-- **The cut naturality of the opened readers of the fine strands at the refined reference** (Lemma 15.17(b)): for a
corner `V'` of the refined reference under the image of the corner of the fine cut, the realization of the opened
reader of a fine strand at a slot, cut by `V'`, commutes with the opened right actions of the refined reference
through the passage of the fine codes and of the centre code, when the reader of the strand is natural for the
passage of the centre code through the strand. -/
theorem cutNatural_reader (Pc : ∀ p, Z.Pass (FineProbeLabel S T p) (d.strandCarrier p)) (p : Bool)
    (i : Fin (d.codeFamily.slotCount c.sort p)) {r' : ℕ} {V' : Matrix (Fin (refinedDim c Z)) (Fin r') ℂ}
    (hV' : CornerData (refinedRes c Z).refAlg V') (hp' : V' * V'ᴴ ∈ (refinedRes c Z).refAlg)
    (hU : Under (refinedChain c Z) c.V V')
    (hread : ∀ (a b : Z.I) (x : Fin (d.s p)), passageBlock (Pc p).zpass a b * (d.strandReader p).proj x =
      ∑ b', ∑ x', passageBlock (Z.mix p)ᴴ b' b x' x • ((d.strandReader p).proj x' * passageBlock (Pc p).zpass a b')) :
    CutNatural (refinedChain c Z) V' (Pc p).carrier (Pc p).carrier
      (cornerExtend c.V (BimCat.mat (BalObj.hom (d.readerEnd c.R c.hV c.hp c.pass p i)))) := by
  set Θ := carrierSlotReader c.R (d.strandCarrier p) (d.strandReader p) i
  have hmat : cornerExtend c.V (BimCat.mat (BalObj.hom (d.readerEnd c.R c.hV c.hp c.pass p i))) =
      Θ * cornerExtend c.V (1 : Matrix (Fin c.r × FineProbeLabel S T p) (Fin c.r × FineProbeLabel S T p) ℂ) := by
    rw [cornerExtend_one]
    unfold FineCodeData.readerEnd readerProj
    exact cornerExtend_mat_compressEnd _
  let ρ' : (refinedFamily Z).Reader (Pc p).carrier (Sum.inl p) :=
    CodeFamily.Reader.extendNew (d.strandReader p) (fun _ => hread)
  have hnat : (refinedChain c Z).Natural (rPass (refinedRes c Z) (Pc p).carrier) (rPass (refinedRes c Z) (Pc p).carrier)
      Θ := fun t => indMat_slotReader_right (refinedRes c Z) (oldRes c Z) Sum.inl_injective ρ' i t
  have hΘ : LeftLin (d.codeFamily.compMulOf c.sort c.R.ι) Θ := fun a =>
    actionReader_left_comm c.R.specialDaggerFrobenius _ _
      (frobeniusLeftAction_intertwines _ _ c.R.specialDaggerFrobenius.assoc)
  have h1 : LeftLin (d.codeFamily.compMulOf c.sort c.R.ι)
      (cornerExtend c.V (1 : Matrix (Fin c.r × FineProbeLabel S T p) (Fin c.r × FineProbeLabel S T p) ℂ)) :=
    leftLin_cornerExtend c.R.specialDaggerFrobenius c.hV (cornerLeftComm_one _)
  refine (congrArg (CutNatural (refinedChain c Z) V' (Pc p).carrier (Pc p).carrier) hmat).mpr ?_
  exact cutNatural_mul (Cn := refinedChain c Z) (hV' := hV') (hp' := hp') h1 hΘ
    (cutNatural_one (Cn := refinedChain c Z) (hV' := hV') (hp' := hp') hU _)
    (cutNatural_of_natural (refinedChain c Z) hp' hnat)

end Reader

end SymPlGH.Paper.Section15
