module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMulField
public import SymPlGH.Evaluation.Odd.Record.Member.MemberCoupons
public import SymPlGH.Evaluation.Odd.Record.PhysicalFrameCoherence

/-!
# The coproduct of a reference with its block in the member frame of a merged frame

Theorem 13.16 (slot products, units, adjoints and permutations on the full frame are actual),
Lemma 13.19 (opened points), Lemma 13.28 (reflection takes the adjoint), Lemma 15.19.

The merges of the code lines carry the star of the codes, so the adjoint of the merges of a block acts on the right
factor of the compressed product (`MergedFrame.lineProd_adj_mul`). With the regular projection central for the frame
product, `ι Λᴴ m = m_frame (ι ⊗ ι Λᴴ)` (`MergedFrame.iota_lineProd_adj_mul`, entry by entry
`MergedFrame.iota_lineProd_adj_mul_apply`). Hence the adjoint of the physical product of a reference without legs and
a reference with a block opens to the coproduct of the datum next to the spectators (`mergedMulPB_adj_factor`), and
the field `mulAdj` of `PhysicalClosure` holds when these adjoints are members (`mergedMemberFrame_mulAdj`). For a
slot resolution these are `slotMulPB_adj_factor` and `slotMemberFrame_mulAdj`, at its merged frame, with the merge
laws in the coordinates of the resolution (`SlotResolution.z_mul_columnTensor`, `SlotResolution.lineProd_adj_mul`,
`SlotResolution.iota_lineProd_adj_mul`, `SlotResolution.iota_lineProd_adj_mul_apply`). The mirrored coupons hold
when their compressions are members (`MemberFrame.couponAdj_of_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition
open scoped BigOperators Kronecker

/-- **The entries of the lift of the adjoint merges of a product**:
`Σ_r (ι Λᴴ)_(t,r) m_(r,(r₁,r₂)) = Σ_(t₁,t₂) m_frame(t,(t₁,t₂)) ι_(t₁,r₁) (ι Λᴴ)_(t₂,r₂)`. -/
theorem MergedFrame.iota_lineProd_adj_mul_apply {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
    (MF : MergedFrame σ slots k) {p : ℕ} (x : Fin p → MF.P) (js : Fin p → MF.Q) (t : MF.T) (r₁ r₂ : Fin k) :
    ∑ r, (MF.ι * (MF.merges.lineProd x js)ᴴ) t r * MF.Fr.mul r (r₁, r₂) =
      ∑ t₁, ∑ t₂, MF.frameMul t (t₁, t₂) * MF.ι t₁ r₁ * (MF.ι * (MF.merges.lineProd x js)ᴴ) t₂ r₂ := by
  let e : Fin k → Matrix (Fin k) Unit ℂ := fun r => Matrix.of fun i _ => if i = r then 1 else 0
  have h := congrFun (congrFun (MF.iota_lineProd_adj_mul x js (e r₁) (e r₂)) t) ()
  simp only [e, Matrix.mul_apply, columnTensor_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc]

end SymPlGH.Evaluation.Frames

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition
open scoped BigOperators Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))

/-- **A merge acts on the right factor of the compressed product.** -/
theorem SlotResolution.z_mul_columnTensor (c : F.Pt) (j : Fin (n + 2)) (a b : Matrix (Fin k) Unit ℂ) :
    (R.slotReaders full).z c j * (F.compMulOf sort R.ι * columnTensor a b) =
      F.compMulOf sort R.ι * columnTensor a ((R.slotReaders full).z c j * b) :=
  (R.toMergedFrame full).z_mul_columnTensor c j a b

/-- **The adjoint of the merges of a block acts on the right factor of the compressed product.** -/
theorem SlotResolution.lineProd_adj_mul : ∀ {p : ℕ} (x : Fin p → F.Pt) (js : Fin p → Fin (n + 2))
    (a b : Matrix (Fin k) Unit ℂ),
    ((R.slotReaders full).lineProd x js)ᴴ * (F.compMulOf sort R.ι * columnTensor a b) =
      F.compMulOf sort R.ι * columnTensor a (((R.slotReaders full).lineProd x js)ᴴ * b) :=
  fun x js a b => (R.toMergedFrame full).lineProd_adj_mul x js a b

/-- **The lift of the adjoint merges of a product** (Theorem 13.16 and Lemma 13.19):
`ι Λᴴ m(a ⊗ b) = m_frame(ι a ⊗ ι Λᴴ b)`. -/
theorem SlotResolution.iota_lineProd_adj_mul {p : ℕ} (x : Fin p → F.Pt) (js : Fin p → Fin (n + 2))
    (a b : Matrix (Fin k) Unit ℂ) :
    R.ι * (((R.slotReaders full).lineProd x js)ᴴ * (F.compMulOf sort R.ι * columnTensor a b)) =
      F.frameMul sort * columnTensor (R.ι * a) (R.ι * (((R.slotReaders full).lineProd x js)ᴴ * b)) :=
  (R.toMergedFrame full).iota_lineProd_adj_mul x js a b

/-- **The entries of the lift of the adjoint merges of a product.** -/
theorem SlotResolution.iota_lineProd_adj_mul_apply {p : ℕ} (x : Fin p → F.Pt) (js : Fin p → Fin (n + 2))
    (t : F.Tup sort) (r₁ r₂ : Fin k) :
    ∑ r, (R.ι * ((R.slotReaders full).lineProd x js)ᴴ) t r * F.compMulOf sort R.ι r (r₁, r₂) =
      ∑ t₁, ∑ t₂, F.frameMul sort t (t₁, t₂) * R.ι t₁ r₁ *
        (R.ι * ((R.slotReaders full).lineProd x js)ᴴ) t₂ r₂ :=
  (R.toMergedFrame full).iota_lineProd_adj_mul_apply x js t r₁ r₂

end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily PhysicalFrame SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} (D : RecordDatum L)

section Merged

variable {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

/-- **The opened coproduct of a reference** (Theorem 13.16 and Lemma 13.28): the opening of a reference without legs and
a reference with a block, times the adjoint of their physical product, is the coproduct of the datum next to the
spectators times the opening of the reference with the block. -/
theorem mergedMulPB_adj_factor (laws : D.Laws)
    (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂))
    {p : ℕ} (τ : Fin p → D.sorts) :
    (MMF).toPhysical.opening (.prod .ref .ref)
        ((⟨0, Fin.elim0⟩, ⟨p, τ⟩) : (MMF).toPhysical.Attach (.prod .ref .ref)) *
      (show Matrix (Index (MMF).toPhysical.B.dim ((MMF).toPhysical.physWord (.prod .ref .ref)
            ((⟨0, Fin.elim0⟩, ⟨p, τ⟩) : (MMF).toPhysical.Attach (.prod .ref .ref))))
          (Index (MMF).toPhysical.B.dim ((MMF).toPhysical.physWord .ref
            (⟨0 + p, Fin.append Fin.elim0 τ⟩ : (MMF).toPhysical.Attach .ref))) ℂ
        from (mergedMulPB D MF (Fin.elim0 : Fin 0 → D.sorts) τ)ᴴ) =
    (MMF).toPhysical.withSpectators (P := 0) (s := .ref) (t := .prod .ref .ref)
        (σ := Fin.append Fin.elim0 τ) (σ' := Fin.append Fin.elim0 τ)
        (finCongr ((rfl : 0 + p = 0 + p).trans (Nat.zero_add _).symm))
        (fun _ => (D.adj (D.regAlgebra laws).mul).map L.complexEmbedding) *
      (MMF).toPhysical.opening .ref (⟨0 + p, Fin.append Fin.elim0 τ⟩ : (MMF).toPhysical.Attach .ref) := by
  refine Matrix.ext fun ⟨⟨r₁, r₂⟩, w⟩ y => ?_
  change ∑ yy : Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T)
        (Fin.elim0 : Fin 0 → D.sorts))) × Fin (Fintype.card (SlotPB D MF.sortP
        (T := MF.T) τ)),
      lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.elim0 : Fin 0 → D.sorts)
          (r₁, TypedLegs.left w) (slotPB D MF.sortP (Fin.elim0 : Fin 0 → D.sorts) yy.1) *
        lineTBO D MF.merges MF.sortP slotOf MF.ι τ (r₂, TypedLegs.right w)
          (slotPB D MF.sortP τ yy.2) *
        star (mergedMulMat D MF (Fin.elim0 : Fin 0 → D.sorts) τ
          (slotPB D MF.sortP (Fin.append (Fin.elim0 : Fin 0 → D.sorts) τ) y)
          (slotPB D MF.sortP (Fin.elim0 : Fin 0 → D.sorts) yy.1,
            slotPB D MF.sortP τ yy.2)) =
    ∑ x : D.Reg × TypedLegs (slotLegs D) (Fin.append (Fin.elim0 : Fin 0 → D.sorts) τ),
      (if (fun i => w.1 ((finCongr ((rfl : 0 + p = 0 + p).trans (Nat.zero_add _).symm)).symm
          (Fin.natAdd 0 i))) = x.2.1 then L.complexEmbedding (D.conj (D.mul x.1 (r₁, r₂))) else 0) *
        lineTBO D MF.merges MF.sortP slotOf MF.ι
          (Fin.append (Fin.elim0 : Fin 0 → D.sorts) τ) x
          (slotPB D MF.sortP (Fin.append (Fin.elim0 : Fin 0 → D.sorts) τ) y)
  generalize slotPB D MF.sortP (T := MF.T)
    (Fin.append (Fin.elim0 : Fin 0 → D.sorts) τ) y = ty
  obtain ⟨t, x⟩ := ty
  set xs : Fin p → MF.P := fun i => x.1 (Fin.natAdd 0 i) with hxs
  set Λ := MF.merges.lineProd xs (legSlots D slotOf τ (TypedLegs.right w)) with hΛ
  have hline : MF.merges.lineProd x.1
      (legSlots D slotOf (Fin.append (Fin.elim0 : Fin 0 → D.sorts) τ) w) = Λ := by
    rw [legSlots_append, ← Fin.append_castAdd_natAdd (f := x.1), LineMerges.lineProd_append,
      LineMerges.lineProd_zero, Matrix.mul_one]
  have hx₂ : ∀ l, MF.sortP (xs l) = τ l := fun l => by
    have h := x.2 (Fin.natAdd 0 l)
    rwa [Fin.append_right] at h
  let x₂ : TypedPoints D MF.sortP τ := ⟨xs, hx₂⟩
  have hc : Fintype.card (TypedPoints D MF.sortP (Fin.elim0 : Fin 0 → D.sorts)) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨Fin.elim0, fun l => l.elim0⟩, fun z => Subtype.ext (funext fun l => l.elim0)⟩
  -- the left side: the frame coproduct read on the two openings
  have hL : ∑ yy : Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T)
        (Fin.elim0 : Fin 0 → D.sorts))) × Fin (Fintype.card (SlotPB D MF.sortP
        (T := MF.T) τ)),
      lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.elim0 : Fin 0 → D.sorts)
          (r₁, TypedLegs.left w) (slotPB D MF.sortP (Fin.elim0 : Fin 0 → D.sorts) yy.1) *
        lineTBO D MF.merges MF.sortP slotOf MF.ι τ (r₂, TypedLegs.right w)
          (slotPB D MF.sortP τ yy.2) *
        star (mergedMulMat D MF (Fin.elim0 : Fin 0 → D.sorts) τ (t, x)
          (slotPB D MF.sortP (Fin.elim0 : Fin 0 → D.sorts) yy.1,
            slotPB D MF.sortP τ yy.2)) =
      ∑ t₁, ∑ t₂, star (MF.ι t₁ r₁) * (Λ * MF.ιᴴ) r₂ t₂ * star (MF.frameMul t (t₁, t₂)) := by
    refine (Fintype.sum_equiv ((slotPB D MF.sortP (T := MF.T)
        (Fin.elim0 : Fin 0 → D.sorts)).prodCongr (slotPB D MF.sortP (T := MF.T) τ)) _
      (fun z => lineTBO D MF.merges MF.sortP slotOf MF.ι
          (Fin.elim0 : Fin 0 → D.sorts) (r₁, TypedLegs.left w) z.1 *
        lineTBO D MF.merges MF.sortP slotOf MF.ι τ (r₂, TypedLegs.right w) z.2 *
        star (mergedMulMat D MF (Fin.elim0 : Fin 0 → D.sorts) τ (t, x) z)) (fun _ => rfl)).trans ?_
    simp only [Fintype.sum_prod_type, lineTBO_apply, mergedMulMat, Matrix.of_apply, MergedFrame.cablePass, lineCable,
      LineMerges.lineProd_zero, Matrix.one_mul, Matrix.conjTranspose_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, hc, one_smul]
    refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
    have hcast : ∀ h : p = 0 + p, (fun i => x.1 (Fin.cast h i)) = xs :=
      fun h => funext fun i => congrArg x.1 (Fin.ext (by simp))
    rw [Finset.sum_eq_single x₂ (fun z _ hz => by
      have hne : ∀ h : p = 0 + p, ¬ (fun i => x.1 (Fin.cast h i)) = z.1 := fun h e =>
        hz (Subtype.ext ((hcast h).symm.trans e).symm)
      simp [hne]) (by simp)]
    simp [x₂, hcast, ← hΛ]
  rw [hL]
  -- the right side: the coproduct of the datum on the opening
  have hw : (fun i => w.1 ((finCongr ((rfl : 0 + p = 0 + p).trans (Nat.zero_add _).symm)).symm
      (Fin.natAdd 0 i))) = w.1 := funext fun i => congrArg w.1 (Fin.ext (by simp))
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single w (fun w' _ hw' => Finset.sum_eq_zero fun r _ => by
      split_ifs with h
      · exact absurd (Subtype.ext (h.symm.trans hw)) hw'
      · exact zero_mul _) (by simp)]
  simp only [hw, ite_true, lineTBO_apply, hline, laws.conj_embedding, hmul]
  -- the lift of the adjoint merges of the product
  have key := congrArg star (MF.iota_lineProd_adj_mul_apply xs (legSlots D slotOf τ (TypedLegs.right w)) t r₁ r₂)
  have hΛ' : ∀ u r, (MF.ι * Λᴴ) u r = star ((Λ * MF.ιᴴ) r u) := fun u r => by
    rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [← hΛ, hΛ', star_sum, star_mul', star_star] at key
  calc ∑ t₁, ∑ t₂, star (MF.ι t₁ r₁) * (Λ * MF.ιᴴ) r₂ t₂ * star (MF.frameMul t (t₁, t₂))
      = ∑ t₁, ∑ t₂, star (MF.frameMul t (t₁, t₂)) * star (MF.ι t₁ r₁) * (Λ * MF.ιᴴ) r₂ t₂ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ r, (Λ * MF.ιᴴ) r t * star (MF.Fr.mul r (r₁, r₂)) := key.symm
    _ = _ := Finset.sum_congr rfl fun _ _ => by rw [starRingEnd_apply]; ring

/-- **The coproduct of a reference with its block** (the field `mulAdj` of `PhysicalClosure`, Theorem 13.16 and
Lemma 13.28): the adjoint of the physical product of a reference without legs and the reference with the block, when
these adjoints are members and the product of the datum is the compressed frame product. -/
theorem mergedMemberFrame_mulAdj (laws : D.Laws)
    (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂))
    (mem : ∀ {p : ℕ} (τ : Fin p → D.sorts),
      Mem (.letter (.inl ⟨0 + p, Fin.append Fin.elim0 τ⟩))
        (.tensor (.letter (.inl ⟨0, Fin.elim0⟩)) (.letter (.inl ⟨p, τ⟩)))
        (mergedMulPB D MF (Fin.elim0 : Fin 0 → D.sorts) τ)ᴴ) :
    PhysHolds (MMF).toPhysical (m := 0) (s := .ref) (t := .prod .ref .ref)
      fun _ => D.adj (D.regAlgebra laws).mul := by
  refine (MMF).physHolds_const_of_mem fun a => ?_
  obtain ⟨p, τ⟩ := a
  have ha : (⟨p, τ⟩ : (MMF).toPhysical.Attach .ref) = ⟨0 + p, Fin.append Fin.elim0 τ⟩ :=
    Sigma.ext (Nat.zero_add p).symm ((Fin.heq_fun_iff (Nat.zero_add p).symm).2 fun i => by
      rw [Fin.elim0_append]
      rfl)
  rw [ha]
  refine ⟨(⟨0, Fin.elim0⟩, ⟨p, τ⟩), rfl, (mergedMulPB D MF (Fin.elim0 : Fin 0 → D.sorts) τ)ᴴ, 1, mem τ, one_ne_zero,
    fun i => rfl, ?_⟩
  rw [one_smul]
  exact mergedMulPB_adj_factor D MF slotOf typed hslot Mem laws hmul τ

end Merged

section Copy

variable (F : CodeFamily D.sorts) {n : ℕ} {sort : Fin (n + 2) → D.sorts} (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X' Y' → Prop)

local notation "MF" => resMemberFrame D F R full slotOf typed hslot Mem

end Copy

namespace MemberFrame

variable {q : ℕ} (MF' : MemberFrame D q)

/-- **The mirrored coupons, cups and caps of the letters** (the field `couponAdj` of
`PhysicalClosure`, Lemma 17.24), when the adjoint of each, read on the physical coordinates of its
letter words, is a member. -/
theorem couponAdj_of_mem (k : Fin D.signature.coupons)
    (mem : MF'.Mem (MF'.toPhysical.physWord (.word (D.signature.output k)) ())
      (MF'.toPhysical.physWord (.word (D.signature.input k)) ())
      ((MF'.toPhysical.opening (.word (D.signature.input k)) ())ᴴ *
        MF'.toPhysical.withSpectators (s := .word (D.signature.output k)) (t := .word (D.signature.input k))
          (P := 0) (σ := Attach.sorts MF'.toPhysical (s := .word (D.signature.output k)) ())
          (σ' := Attach.sorts MF'.toPhysical (s := .word (D.signature.input k)) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
          (fun _ => (D.adj (D.signatureMat k)).map L.complexEmbedding) *
        MF'.toPhysical.opening (.word (D.signature.output k)) ())) :
    PhysHolds MF'.toPhysical (m := 0) (s := .word (D.signature.output k))
      (t := .word (D.signature.input k)) fun _ => D.adj (D.signatureMat k) :=
  MF'.physHolds_const_of_compression fun () => ⟨(), rfl, fun i => i.elim0, mem⟩

/-- **The adjoint of the compression of a coupon is the compression of its adjoint.** -/
theorem couponCompression_adj (laws : D.Laws) (k : Fin D.signature.coupons) :
    ((MF'.toPhysical.opening (.word (D.signature.output k)) ())ᴴ *
        MF'.toPhysical.withSpectators (s := .word (D.signature.input k)) (t := .word (D.signature.output k))
          (P := 0) (σ := Attach.sorts MF'.toPhysical (s := .word (D.signature.input k)) ())
          (σ' := Attach.sorts MF'.toPhysical (s := .word (D.signature.output k)) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
          (fun _ => (D.signatureMat k).map L.complexEmbedding) *
        MF'.toPhysical.opening (.word (D.signature.input k)) ())ᴴ =
      (MF'.toPhysical.opening (.word (D.signature.input k)) ())ᴴ *
        MF'.toPhysical.withSpectators (s := .word (D.signature.output k)) (t := .word (D.signature.input k))
          (P := 0) (σ := Attach.sorts MF'.toPhysical (s := .word (D.signature.output k)) ())
          (σ' := Attach.sorts MF'.toPhysical (s := .word (D.signature.input k)) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
          (fun _ => (D.adj (D.signatureMat k)).map L.complexEmbedding) *
        MF'.toPhysical.opening (.word (D.signature.output k)) () := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2
  have hnil : ∀ {β : Type} (f g : Fin 0 → β), f = g := fun f g => funext fun i => i.elim0
  ext y x
  simp only [Matrix.conjTranspose_apply, withSpectators_zero_apply, hnil _ x.2.1, ite_true,
    Matrix.map_apply, RecordDatum.adj, Matrix.transpose_apply, laws.conj_embedding, starRingEnd_apply]

end MemberFrame

end SymPlGH.Evaluation.Odd.Record
