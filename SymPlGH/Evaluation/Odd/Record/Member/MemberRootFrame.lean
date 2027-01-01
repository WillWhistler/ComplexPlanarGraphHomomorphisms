module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootShape
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResCup
public import SymPlGH.Evaluation.Frames.PaletteFrameCorollaries

/-!
# The frame product, the slot exchanges and the left multiplications, realized with no leg

Lemma 13.28 (slot products, units, adjoints and permutations on the full frame are actual; the regular
projection is central for the frame product), Lemma 13.27 (`π_g = m(I ⊗ α_g)`).

At a line placement with a frame, opened by an isometry `ι`: a frame product `m` that is a member and for which the
range projection `ι ιᴴ` is central on each factor realizes the compressed product `ιᴴ m (ι ⊗ ι)`
(`LinePlacement.realized_mul`); a frame map `X` that is a member and commutes with `ι ιᴴ` realizes its compression
`ιᴴ X ι` (`LinePlacement.realized_exchange`), and so `m (1 ⊗ ιᴴ X ι)` is realized (`LinePlacement.realized_pi`); the
left multiplication by the compression of a frame state that is a member is realized by the frame product with the
state on the left (`LinePlacement.realized_leftMul`). In each case the frame matrix is a member commuting with the range
projections, so it realizes its compression (`LinePlacement.realized_compress`).

At the placement of a code family these are the compressed frame product `compMul` (`realized_mul`), the compressed
slot exchange `α_g` (`realized_exchange`), `π_g = m (1 ⊗ α_g)` (`realized_pi`) and `compLeftMul`
(`realized_leftMul`): the frame product and the slot exchanges of the codes are members at the palette, and the
regular projection is central for the frame product and commutes with the slot exchanges.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section EmptyInput

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} {a b : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → Pal.PortCurrent} {p' : Fin b → Pal.PortCurrent}
  {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ}
  (e : Fin 0 → Bool) (pe : Fin 0 → Pal.PortCurrent)

/-- **An empty word at the start of the source can be dropped.** -/
theorem bank_emptyInputLeft_drop {M : Matrix J (Unit × I) ℂ}
    (h : M ∈ Pal.currentCodeMapBank (Fin.append e u) v (Fin.append pe p) p' (orderedProductChart (emptyChart q) A) B) :
    M.submatrix id (Equiv.punitProd I).symm ∈ Pal.currentCodeMapBank u v p p' A B := by
  refine Pal.currentCodeMapBank_recastCuts h (Nat.zero_add a).symm rfl ?_ rfl ?_ rfl
    (Equiv.punitProd I).symm (Equiv.refl J) ?_ rfl
  · rw [← append_emptyLeft e u]
    funext i
    simp only [Function.comp_apply, Fin.cast_cast]
    rfl
  · rw [← append_emptyLeft pe p]
    funext i
    simp only [Function.comp_apply, Fin.cast_cast]
    rfl
  · rw [← chart_emptyLeft A, Matrix.submatrix_submatrix]
    ext pins i
    simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.punitProd_apply,
      Equiv.punitProd_symm_apply]
    congr 1

end EmptyInput

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) {frameMul : Matrix T (T × T) ℂ}
  (mulF : frameMul ∈ Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores Lp.frameWord))
    (shores Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents Lp.frameWord)) (currents Lp.frameWord)
    (orderedProductChart Lp.frameChart Lp.frameChart) Lp.frameChart)

include mulF in
/-- The frame product is a member between the shapes of two references and of one. -/
theorem frameMul_bank : frameMul ∈ Rp.currentCodeMapBank (shores (Lp.shapeWord (.prod .ref .ref)))
    (shores (Lp.shapeWord .ref)) (currents (Lp.shapeWord (.prod .ref .ref))) (currents (Lp.shapeWord .ref))
    (Lp.shapeChart (.prod .ref .ref)) (Lp.shapeChart .ref) :=
  Rp.currentCodeMapBank_recastCuts mulF rfl rfl (shores_tensor _ _).symm rfl (currents_tensor _ _).symm rfl
    (Equiv.refl _) (Equiv.refl _) rfl rfl

end LinePlacement

section Regular

variable {L : ExactFieldPresentation} {D : RecordDatum L} {T : Type} [Fintype T] [DecidableEq T]
  {ι : Matrix T D.Reg ℂ} (hι : ιᴴ * ι = 1)

include hι in
/-- The regular projection is idempotent. -/
theorem line_regular_idem : (ι * ιᴴ) * (ι * ιᴴ) = ι * ιᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ιᴴ, hι, Matrix.one_mul]

include hι in
/-- **The regular projection on both factors of the frame product**, when it is central on each factor. -/
theorem line_frameMul_regular_both {frameMul : Matrix T (T × T) ℂ}
    (regL : frameMul * ((ι * ιᴴ) ⊗ₖ (1 : Matrix T T ℂ)) = ι * ιᴴ * frameMul)
    (regR : frameMul * ((1 : Matrix T T ℂ) ⊗ₖ (ι * ιᴴ)) = ι * ιᴴ * frameMul) :
    frameMul * ((ι * ιᴴ) ⊗ₖ (ι * ιᴴ)) = ι * ιᴴ * frameMul := by
  have hsplit : ((ι * ιᴴ) ⊗ₖ (ι * ιᴴ)) =
      ((ι * ιᴴ) ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix T T ℂ) ⊗ₖ (ι * ιᴴ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hsplit, ← Matrix.mul_assoc, regL, Matrix.mul_assoc, regR, ← Matrix.mul_assoc, line_regular_idem hι]

/-- The line projection of the reference shape is `ι ιᴴ`. -/
theorem lineProjR_ref : lineProjR ι .ref = ι * ιᴴ := by
  change ιᴴᴴ * ιᴴ = _
  rw [Matrix.conjTranspose_conjTranspose]

/-- The line projection of the product of two references is `ι ιᴴ ⊗ ι ιᴴ`. -/
theorem lineProjR_ref_ref : lineProjR ι (.prod .ref .ref) = (ι * ιᴴ) ⊗ₖ (ι * ιᴴ) := by
  change (ιᴴ ⊗ₖ ιᴴ)ᴴ * (ιᴴ ⊗ₖ ιᴴ) = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul]

end Regular

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) {ι : Matrix T D.Reg ℂ} (hι : ιᴴ * ι = 1)
  {frameMul : Matrix T (T × T) ℂ}
  (mulF : frameMul ∈ Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores Lp.frameWord))
    (shores Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents Lp.frameWord)) (currents Lp.frameWord)
    (orderedProductChart Lp.frameChart Lp.frameChart) Lp.frameChart)
  (regL : frameMul * ((ι * ιᴴ) ⊗ₖ (1 : Matrix T T ℂ)) = ι * ιᴴ * frameMul)
  (regR : frameMul * ((1 : Matrix T T ℂ) ⊗ₖ (ι * ιᴴ)) = ι * ιᴴ * frameMul)

include hι mulF regL regR in
/-- **The compressed frame product is realized by the frame product.** -/
theorem realized_mul : Lp.Realized ι (.prod .ref .ref) .ref (ιᴴ * frameMul * (ι ⊗ₖ ι)) := by
  refine (Lp.realized_compress hι (s := .prod .ref .ref) (t := .ref) (M := frameMul)
    (Or.inr (ResiduePalette.scaledMem_of_mem (Lp.frameMul_bank mulF))) ?_).congr Lp ι ?_
  · rw [lineProjR_ref, lineProjR_ref_ref, line_frameMul_regular_both hι regL regR]
  · change ιᴴ * frameMul * (ιᴴ ⊗ₖ ιᴴ)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose]

include hι in
/-- **A compressed slot exchange is realized by the slot exchange** `X` when `X` is a member at the frame chart and
commutes with the regular projection. -/
theorem realized_exchange (X : Matrix T T ℂ)
    (memX : X ∈ Rp.currentCodeMapBank (shores Lp.frameWord) (shores Lp.frameWord) (currents Lp.frameWord)
      (currents Lp.frameWord) Lp.frameChart Lp.frameChart)
    (comm : X * (ι * ιᴴ) = ι * ιᴴ * X) : Lp.Realized ι .ref .ref (ιᴴ * X * ι) := by
  refine (Lp.realized_compress hι (s := .ref) (t := .ref) (M := X)
    (Or.inr (ResiduePalette.scaledMem_of_mem memX)) ?_).congr Lp ι ?_
  · rw [lineProjR_ref]
    exact comm.symm
  · change ιᴴ * X * ιᴴᴴ = _
    rw [Matrix.conjTranspose_conjTranspose]

include hι mulF regL regR in
/-- **The compressed `π = m (1 ⊗ α)` is realized**, for a compressed slot exchange `α = ιᴴ X ι` realized by the slot
exchange `X`. -/
theorem realized_pi (X : Matrix T T ℂ)
    (memX : X ∈ Rp.currentCodeMapBank (shores Lp.frameWord) (shores Lp.frameWord) (currents Lp.frameWord)
      (currents Lp.frameWord) Lp.frameChart Lp.frameChart)
    (comm : X * (ι * ιᴴ) = ι * ιᴴ * X) :
    Lp.Realized ι (.prod .ref .ref) .ref
      (Matrix.of fun i ab => ∑ t, (ιᴴ * frameMul * (ι ⊗ₖ ι)) i (ab.1, t) * (ιᴴ * X * ι) t ab.2) := by
  refine (((Realized.one Lp ι .ref).kron Lp ι (Lp.realized_exchange hι X memX comm)).comp Lp ι
    (Lp.realized_mul hι mulF regL regR)).congr Lp ι ?_
  ext i ⟨a, b⟩
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [Finset.sum_comm]
  simp

end LinePlacement

/-- The left multiplication of a compressed product `cm` by an element. -/
def lineCompLeftMul {k : ℕ} (cm : Matrix (Fin k) (Fin k × Fin k) ℂ) (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i b => ∑ a, cm i (a, b) * z a

/-- The state on the left of the frame: `t ↦ w₀ ⊗ t`. -/
def lineStateLeft {T : Type} [DecidableEq T] (w₀ : T → ℂ) : Matrix (T × T) T ℂ :=
  Matrix.of fun tt t => w₀ tt.1 * (1 : Matrix T T ℂ) tt.2 t

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) {ι : Matrix T D.Reg ℂ} (hι : ιᴴ * ι = 1)
  {frameMul : Matrix T (T × T) ℂ}
  (mulF : frameMul ∈ Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores Lp.frameWord))
    (shores Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents Lp.frameWord)) (currents Lp.frameWord)
    (orderedProductChart Lp.frameChart Lp.frameChart) Lp.frameChart)
  (regL : frameMul * ((ι * ιᴴ) ⊗ₖ (1 : Matrix T T ℂ)) = ι * ιᴴ * frameMul)
  (regR : frameMul * ((1 : Matrix T T ℂ) ⊗ₖ (ι * ιᴴ)) = ι * ιᴴ * frameMul)
  (w₀ : T → ℂ)
  (state : (Matrix.of fun t (_ : Unit) => w₀ t : Matrix T Unit ℂ) ∈ Rp.currentCodeMapBank
    (shores (.empty : Word (Letter Rp))) (shores Lp.frameWord) (currents (.empty : Word (Letter Rp)))
    (currents Lp.frameWord) (emptyChart qP) Lp.frameChart)

include hι mulF regL regR state in
/-- **The left multiplication by the compression of a member state is realized** by the frame product with the state
on the left. -/
theorem realized_leftMul :
    Lp.Realized ι .ref .ref (lineCompLeftMul (ιᴴ * frameMul * (ι ⊗ₖ ι)) (ιᴴ *ᵥ w₀)) := by
  have pair := Rp.currentCodeMapBank_parallel state Lp.frame_wire
  have drop := bank_emptyInputLeft_drop _ _ pair
  have hs : lineStateLeft w₀ = ((Matrix.of fun t (_ : Unit) => w₀ t : Matrix T Unit ℂ) ⊗ₖ
      (1 : Matrix T T ℂ)).submatrix id (Equiv.punitProd T).symm := by
    ext ⟨t₁, t₂⟩ t
    rfl
  have memS : lineStateLeft w₀ ∈ Rp.currentCodeMapBank (shores (Lp.shapeWord .ref))
      (shores (Lp.shapeWord (.prod .ref .ref))) (currents (Lp.shapeWord .ref))
      (currents (Lp.shapeWord (.prod .ref .ref))) (Lp.shapeChart .ref) (Lp.shapeChart (.prod .ref .ref)) := by
    rw [hs]
    exact Rp.currentCodeMapBank_recastCuts drop rfl rfl rfl (shores_tensor _ _).symm rfl (currents_tensor _ _).symm
      (Equiv.refl _) (Equiv.refl _) rfl rfl
  have memL := Rp.currentCodeMapBank_series (by convert Lp.shapeChart_iso (.prod .ref .ref)) memS
    (Lp.frameMul_bank mulF)
  have hP : lineStateLeft w₀ * (ι * ιᴴ) = ((1 : Matrix T T ℂ) ⊗ₖ (ι * ιᴴ)) * lineStateLeft w₀ := by
    ext ⟨t₁, t₂⟩ t
    simp [lineStateLeft, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Finset.mul_sum]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hC : (ιᴴ ⊗ₖ ιᴴ) * lineStateLeft w₀ =
      (Matrix.of fun (rr : D.Reg × D.Reg) (b : D.Reg) =>
        (ιᴴ *ᵥ w₀) rr.1 * (1 : Matrix D.Reg D.Reg ℂ) rr.2 b) * ιᴴ := by
    ext ⟨r₁, r₂⟩ t
    simp only [lineStateLeft, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  refine ⟨frameMul * lineStateLeft w₀, Or.inr (ResiduePalette.scaledMem_of_mem memL), ?_, ?_⟩
  · change ιᴴ * (frameMul * lineStateLeft w₀) = lineCompLeftMul (ιᴴ * frameMul * (ι ⊗ₖ ι)) (ιᴴ *ᵥ w₀) * ιᴴ
    have h1 : ιᴴ * frameMul = (ιᴴ * frameMul * (ι ⊗ₖ ι)) * (ιᴴ ⊗ₖ ιᴴ) := by
      rw [Matrix.mul_assoc _ (ι ⊗ₖ ι), ← Matrix.mul_kronecker_mul, Matrix.mul_assoc,
        line_frameMul_regular_both hι regL regR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hι, Matrix.one_mul]
    generalize ιᴴ * frameMul * (ι ⊗ₖ ι) = cm at h1 ⊢
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, hC, ← Matrix.mul_assoc]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    ext i b
    simp only [lineCompLeftMul, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [lineProjR_ref, ← Matrix.mul_assoc, ← regR, Matrix.mul_assoc, ← hP, Matrix.mul_assoc]

end LinePlacement

/-! ## The frame operations at the placement of a code family -/

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp)) (R : F.SlotResolution sort D.rdim)

variable (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
    (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))

namespace SlotPlacementData

include mul cross in
/-- The frame product is in the current code map bank, from the shape of two references to that of
one. -/
theorem frameMul_bank : F.frameMul sort ∈ Rp.currentCodeMapBank (shores (S.shapeWord sort (.prod .ref .ref)))
    (shores (S.shapeWord sort .ref)) (currents (S.shapeWord sort (.prod .ref .ref))) (currents (S.shapeWord sort .ref))
    (S.shapeChart sort (.prod .ref .ref)) (S.shapeChart sort .ref) :=
  (S.toLine sort).frameMul_bank (palette_frameMul F S.codeWord S.codeChart S.codeIso S.codeWire mul cross sort)

end SlotPlacementData

/-- **The regular projection on both factors of the frame product.** -/
theorem frameMul_regular_both :
    F.frameMul sort * ((R.ι * R.ιᴴ) ⊗ₖ (R.ι * R.ιᴴ)) = R.ι * R.ιᴴ * F.frameMul sort :=
  line_frameMul_regular_both R.iso R.frameMul_regular_left R.frameMul_regular_right

namespace SlotPlacementData

include mul cross in
/-- **The compressed frame product is realized by the frame product.** -/
theorem realized_mul : S.Realized sort R (.prod .ref .ref) .ref (F.compMul sort R.ι) :=
  (S.toLine sort).realized_mul R.iso (palette_frameMul F S.codeWord S.codeChart S.codeIso S.codeWire mul cross sort)
    R.frameMul_regular_left R.frameMul_regular_right

include cross in
/-- **The compressed slot exchange is realized by the slot exchange.** -/
theorem realized_exchange (g : SlotPerm (F.slotCount sort)) : S.Realized sort R .ref .ref (R.α g) :=
  LinePlacement.Realized.congr (S.toLine sort) R.ι
    ((S.toLine sort).realized_exchange R.iso (F.slotExchange sort g)
      (palette_slotExchange F S.codeWord S.codeChart S.codeIso S.codeWire cross sort g)
      (by rw [R.range]; exact F.slotExchange_regular sort g))
    (R.α_def g).symm

include mul cross in
/-- **The compressed `π_g = m (1 ⊗ α_g)` is realized.** -/
theorem realized_pi (g : SlotPerm (F.slotCount sort)) :
    S.Realized sort R (.prod .ref .ref) .ref (F.compPi sort R.ι R.α g) := by
  have h := (S.toLine sort).realized_pi R.iso
    (palette_frameMul F S.codeWord S.codeChart S.codeIso S.codeWire mul cross sort)
    R.frameMul_regular_left R.frameMul_regular_right (F.slotExchange sort g)
    (palette_slotExchange F S.codeWord S.codeChart S.codeIso S.codeWire cross sort g)
    (by rw [R.range]; exact F.slotExchange_regular sort g)
  have e : F.compPi sort R.ι R.α g = Matrix.of fun i ab =>
      ∑ t, (R.ιᴴ * F.frameMul sort * (R.ι ⊗ₖ R.ι)) i (ab.1, t) * (R.ιᴴ * F.slotExchange sort g * R.ι) t ab.2 := by
    rw [show F.compPi sort R.ι R.α g = Matrix.of fun i ab => ∑ t, F.compMul sort R.ι i (ab.1, t) * R.α g t ab.2
      from rfl, R.α_def]
    rfl
  rw [e]
  exact h

end SlotPlacementData

/-- The left multiplication of the compressed product by an element. -/
def compLeftMul (z : Fin D.rdim → ℂ) : Matrix (Fin D.rdim) (Fin D.rdim) ℂ :=
  Matrix.of fun i b => ∑ a, F.compMul sort R.ι i (a, b) * z a

variable (w₀ : F.Tup sort → ℂ)
  (state : (Matrix.of fun t (_ : Unit) => w₀ t : Matrix (F.Tup sort) Unit ℂ) ∈ Rp.currentCodeMapBank
    (shores (.empty : Word (Letter Rp))) (shores (S.frameWord sort)) (currents (.empty : Word (Letter Rp)))
    (currents (S.frameWord sort)) (emptyChart qP) (S.frameChart sort))

namespace SlotPlacementData

/-- The state on the left of the frame: `t ↦ w₀ ⊗ t`. -/
def stateLeft : Matrix (F.Tup sort × F.Tup sort) (F.Tup sort) ℂ :=
  lineStateLeft w₀

include mul cross state in
/-- **The left multiplication by the compression of a member state is realized** by the frame product with the state
on the left. -/
theorem realized_leftMul : S.Realized sort R .ref .ref (compLeftMul sort R (R.ιᴴ *ᵥ w₀)) :=
  (S.toLine sort).realized_leftMul R.iso
    (palette_frameMul F S.codeWord S.codeChart S.codeIso S.codeWire mul cross sort)
    R.frameMul_regular_left R.frameMul_regular_right w₀ state

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
