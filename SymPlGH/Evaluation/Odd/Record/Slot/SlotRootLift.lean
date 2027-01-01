module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotRootField
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMulField

/-!
# The root vector at a general root, in the member frame of a merged frame

Lemma 15.18 (the root is restricted by `h` with the section `σ`, and its root
vector `m^* h`), Section 15 (an available projection is actual), Lemma 13.19 (the
frame coproduct).

The root `h` of the datum need not be the unit. Its frame lift `ι h` (a frame vector on the reference with the
empty block, `slotStateCol`) followed by the frame coproduct `m_frameᴴ` on two references with empty blocks
(`slotComulMat`) has the opening `(ιᴴ ⊗ ιᴴ) m_frameᴴ ι h = compMulᴴ h` (`lineRootCol_factor`,
`comul_root_eq_of_compress`), which is `m^* h` when the product of the datum is the compressed frame product. So the
field `rootVec` holds for any root (`mergedMemberFrame_rootVec_lift`) when the frame lift of the root and the frame
coproduct are members; for a slot resolution this is `slotMemberFrame_rootVec_lift`, at the merged frame of the
resolution.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} (D : RecordDatum L)
  {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

section Lines

variable (M : LineMerges D.rdim P Q) (sortP : P → D.sorts) (sortQ : Q → D.sorts)
  (slotOf : Fin D.slotWidth → Q) {T : Type} [Fintype T] [DecidableEq T] (ι : Matrix T (Fin D.rdim) ℂ)
  (hι : ιᴴ * ι = 1) (zero : ∀ c j, sortP c ≠ sortQ j → M.z c j = 0)
  (hslot : Function.Injective slotOf) (typed : ∀ s v, v ∈ slotLegs D s → sortQ (slotOf v) = s)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D sortP (T := T) x.2)) D.letterDim) X' Y' → Prop)

local notation "LMF" => lineMemberFrame D M sortP sortQ slotOf ι hι zero hslot typed Mem

/-- **The opening of a frame vector on two references with empty blocks** is its compression next to the
empty legs. -/
theorem lineRootCol_factor (w : T × T → ℂ) (V : Matrix (D.Reg × D.Reg) Unit L.K)
    (hroot : ∀ r₁ r₂, L.complexEmbedding (V (r₁, r₂) ()) =
      ∑ t₁, ∑ t₂, star (ι t₁ r₁) * star (ι t₂ r₂) * w (t₁, t₂)) :
    (LMF).toPhysical.opening (.prod (.prod .ref .ref) (.word [])) ((⟨0, Fin.elim0⟩, ⟨0, Fin.elim0⟩), ()) *
        (show Mat (LMF).toPhysical.B.dim ((LMF).toPhysical.physWord (.word []) ())
          ((LMF).toPhysical.physWord (.prod (.prod .ref .ref) (.word [])) ((⟨0, Fin.elim0⟩, ⟨0, Fin.elim0⟩), ())) from
          slotRootCol D sortP w) =
      (LMF).toPhysical.withSpectators (s := .word []) (t := .prod (.prod .ref .ref) (.word []))
        (σ := Attach.sorts (LMF).toPhysical (s := .word []) ())
        (σ' := Attach.sorts (LMF).toPhysical (s := .prod (.prod .ref .ref) (.word []))
          ((⟨0, Fin.elim0⟩, ⟨0, Fin.elim0⟩), ()))
        (P := 0) (finCongr ((rfl : 0 + 0 + 0 = 0 + 0 + 0).trans (Nat.zero_add _).symm))
        (fun _ => (Matrix.of fun p (_ : Unit) => V p.1 ()).map L.complexEmbedding) *
        (LMF).toPhysical.opening (.word []) () := by
  refine Matrix.ext fun ⟨⟨⟨r₁, r₂⟩, u⟩, v⟩ (_ : Unit) => ?_
  have hU : ∀ x : Unit × (LMF).toPhysical.Typed (Fin.elim0 : Fin 0 → D.sorts), x = ((), TypedLegs.nil _ _) :=
    fun x => Prod.ext (Subsingleton.elim _ _) (Subtype.ext (funext fun i => i.elim0))
  change ∑ z : (Fin (Fintype.card (SlotPB D sortP (T := T) (Fin.elim0 : Fin 0 → D.sorts))) ×
      Fin (Fintype.card (SlotPB D sortP (T := T) (Fin.elim0 : Fin 0 → D.sorts)))) × Unit,
      (lineBlockOpen D M sortP slotOf ι (Fin.elim0 : Fin 0 → D.sorts) (r₁, TypedLegs.nil _ _) z.1.1 *
        lineBlockOpen D M sortP slotOf ι (Fin.elim0 : Fin 0 → D.sorts) (r₂, TypedLegs.nil _ _) z.1.2 * 1) *
        w ((slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) z.1.1).1,
          (slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) z.1.2).1) =
    ∑ x : Unit × (LMF).toPhysical.Typed (Fin.elim0 : Fin 0 → D.sorts),
      (LMF).toPhysical.withSpectators (s := .word []) (t := .prod (.prod .ref .ref) (.word []))
        (σ := Fin.elim0) (σ' := Attach.sorts (LMF).toPhysical (s := .prod (.prod .ref .ref) (.word []))
          ((⟨0, Fin.elim0⟩, ⟨0, Fin.elim0⟩), ()))
        (finCongr ((rfl : 0 + 0 + 0 = 0 + 0 + 0).trans (Nat.zero_add _).symm))
        (fun _ => (Matrix.of fun p (_ : Unit) => V p.1 ()).map L.complexEmbedding)
        (((r₁, r₂), u), v) x * 1
  rw [Finset.sum_eq_single ((), TypedLegs.nil _ _) (fun x _ hx => absurd (hU x) hx) (by simp)]
  simp only [withSpectators, Matrix.of_apply, Matrix.map_apply, mul_one]
  rw [ite_eq_left (funext fun i => i.elim0), hroot]
  rw [Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [Fintype.sum_prod_type]
  have e1 : ∀ y₁, ∑ y₂, lineBlockOpen D M sortP slotOf ι (Fin.elim0 : Fin 0 → D.sorts) (r₁, TypedLegs.nil _ _) y₁ *
      lineBlockOpen D M sortP slotOf ι (Fin.elim0 : Fin 0 → D.sorts) (r₂, TypedLegs.nil _ _) y₂ *
      w ((slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) y₁).1,
        (slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) y₂).1) =
      lineBlockOpen D M sortP slotOf ι (Fin.elim0 : Fin 0 → D.sorts) (r₁, TypedLegs.nil _ _) y₁ *
        ∑ t₂, star (ι t₂ r₂) * w ((slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) y₁).1, t₂) := by
    intro y₁
    rw [← lineBlockOpen_empty_apply D M sortP slotOf ι, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e1]
  rw [lineBlockOpen_empty_apply D M sortP slotOf ι (fun t₁ => ∑ t₂, star (ι t₂ r₂) * w (t₁, t₂))]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Lines

section Readers

variable (S : SlotReaders D.rdim P Q) (sortP : P → D.sorts) (sortQ : Q → D.sorts)
  (slotOf : Fin D.slotWidth → Q) {T : Type} [Fintype T] [DecidableEq T] (ι : Matrix T (Fin D.rdim) ℂ)
  (hι : ιᴴ * ι = 1) (zero : ∀ c j, sortP c ≠ sortQ j → S.z c j = 0)
  (hslot : Function.Injective slotOf) (typed : ∀ s v, v ∈ slotLegs D s → sortQ (slotOf v) = s)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D sortP (T := T) x.2)) D.letterDim) X' Y' → Prop)

local notation "MF" => slotMemberFrame D S sortP sortQ slotOf ι hι zero hslot typed Mem

end Readers

section Columns

variable (sortP : P → D.sorts) {T : Type} [Fintype T] [DecidableEq T]

/-- The numbered coordinates of a reference with the empty block. -/
abbrev EmptyPB : Type := Fin (Fintype.card (SlotPB D sortP (T := T) (Fin.elim0 : Fin 0 → D.sorts)))

/-- **A frame vector on the reference with the empty block.** -/
def slotStateCol (f : T → ℂ) : Matrix (EmptyPB D sortP (T := T)) Unit ℂ :=
  Matrix.of fun i _ => f (slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) i).1

/-- **The adjoint of a frame product on references with empty blocks.** -/
def slotComulMat (m : Matrix T (T × T) ℂ) :
    Matrix ((EmptyPB D sortP (T := T) × EmptyPB D sortP (T := T)) × Unit) (EmptyPB D sortP (T := T)) ℂ :=
  Matrix.of fun i j => star (m (slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) j).1
    ((slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) i.1.1).1, (slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) i.1.2).1))

/-- The slot coproduct applied to a slot state column is the slot state column of the
conjugate-weighted sums. -/
theorem slotComulMat_mul_slotStateCol (m : Matrix T (T × T) ℂ) (f : T → ℂ) :
    slotComulMat D sortP m * slotStateCol D sortP f =
      slotRootCol D sortP (fun tt => ∑ d, star (m d tt) * f d) := by
  ext i u
  have : Unique (TypedPoints D sortP (Fin.elim0 : Fin 0 → D.sorts)) :=
    ⟨⟨⟨Fin.elim0, fun i => i.elim0⟩⟩, fun x => Subtype.ext (funext fun i => i.elim0)⟩
  simp only [Matrix.mul_apply, slotComulMat, slotStateCol, slotRootCol, Matrix.of_apply]
  rw [(slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts)).sum_comp (fun c =>
    star (m c.1 ((slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) i.1.1).1,
      (slotPB D sortP (Fin.elim0 : Fin 0 → D.sorts) i.1.2).1)) * f c.1), Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]

end Columns

/-- The compression `ιᴴ m (ι ⊗ ι)` of a frame product, entry by entry. -/
theorem compressMul_apply {k : ℕ} {T : Type} [Fintype T] (ι : Matrix T (Fin k) ℂ) (m : Matrix T (T × T) ℂ)
    (t x z : Fin k) :
    (ιᴴ * m * (ι ⊗ₖ ι)) t (x, z) = ∑ d, ∑ e, ∑ f, star (ι d t) * m d (e, f) * ι e x * ι f z := by
  simp only [Matrix.mul_apply, kronecker_apply, conjTranspose_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]
  exact (sum_rotate_three _).symm

/-- **The root vector of the datum is the compression of the frame coproduct of the frame lift of the root**, when
the product of the datum is the compressed frame product `ιᴴ m (ι ⊗ ι)`. -/
theorem comul_root_eq_of_compress {T : Type} [Fintype T] [DecidableEq T] (ι : Matrix T (Fin D.rdim) ℂ)
    (m : Matrix T (T × T) ℂ) (laws : D.Laws)
    (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = (ιᴴ * m * (ι ⊗ₖ ι)) r (r₁, r₂))
    (rC : Fin D.rdim → ℂ) (hr : ∀ i, L.complexEmbedding (D.root i) = rC i) (r₁ r₂ : D.Reg) :
    L.complexEmbedding ((D.comul *ᵥ D.root) (r₁, r₂)) =
      ∑ t₁, ∑ t₂, star (ι t₁ r₁) * star (ι t₂ r₂) * (fun tt => ∑ d, star (m d tt) * (ι *ᵥ rC) d) (t₁, t₂) := by
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, RecordDatum.comul, RecordDatum.adj, Matrix.map_apply,
    Matrix.transpose_apply, laws.conj_embedding, hmul, compressMul_apply, hr, Finset.mul_sum, Finset.sum_mul]
  simp only [starRingEnd_apply, star_star]
  refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun d _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun e _ => Finset.sum_comm))).trans ?_
  refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun e _ => Finset.sum_comm)).trans ?_
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun r _ => by ring

section Merged

variable {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

end Merged

section Resolution

variable (F : CodeFamily D.sorts) {n : ℕ} {sort : Fin (n + 2) → D.sorts} (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf' : Fin D.slotWidth → Fin (n + 2))
  (typed' : ∀ s v, v ∈ slotLegs D s → sort (slotOf' v) = s) (hslot' : Function.Injective slotOf')
  (Mem' : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X' Y' → Prop)

end Resolution

end SymPlGH.Evaluation.Odd.Record
