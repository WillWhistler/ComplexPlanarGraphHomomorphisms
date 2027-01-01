module

public import SymPlGH.Even.Direct.Even.EvenRouteFrameProduct
public import SymPlGH.Evaluation.Frames.SlotImageLiteral
public import SymPlGH.Evaluation.Frames.RegularCentral
public import SymPlGH.Evaluation.Odd.Structure.RightMulCompress

/-!
# The slot merges, the slot readers and the labelled resolution of a frame as bank members

See Lemma 13.19 (the merges `β_i = m (I ⊗ γ_i)`; a reader which is a
natural dagger action of a code splits a strand into orthogonal bimodule projections `Θ_i` summing
to identity) and Lemma 13.27 (`π_g = m (I ⊗ α_g)`).

The frame on the slots `0, …, N` is placed on the concatenated code words at the ordered product of
the code charts (`frameCableWord`, `frameCableChart`).

* `currentCodeMapBank_slotEmbedding`: the literal slot embedding `γ_j` (the code units at the other
  slots, the wire of the code at slot `j`) is a bank member when the wires and the units of the codes
  are.
* `ResiduePalette.currentCodeMapBank_rightMerge`: `m (I ⊗ c)` is a member when the product `m`, the
  wire and `c` are. With `c = γ_j` this is the slot merge `β_j`, with `c = α_g` the map `π_g`.
* `ResiduePalette.currentCodeMapBank_coactionReader`: `(β ⊗ I)(I ⊗ δ)` for a coaction `δ : Y → D ⊗ Y`.
* `coactionReader_eq`: in entries this composite is `∑_x R(γ(e_x)) ⊗ ρ_x`, the right multiplication by
  the slot image of each point tensored with the action of that point on the letter.
* `CodeFamily.slotReader_eq_regular`: the reader written with the slot images of the regular range
  (`slotImageOn`) is the regular projection times the literal reader. The two have the same
  compression by the regular coordinates (`CodeFamily.compress_slotReader`), and only the literal
  one is a composite of palette maps: the regular projection is not.
* `CodeFamily.compPi_eq_compress`: the compressed `π_g` of a slot resolution is the compression of
  the full `m (I ⊗ α_g)`. The relations `π_g π_h^* = [g = h] I` and `∑_g π_g^* π_g = I` hold for the
  compressed maps (`SlotResolution.pi_orth`, `pi_complete`), not on the full frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {a b c : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
  {C : Matrix (Fin c → Fin l ⊕ Fin r) K ℂ}

omit [DecidableEq J] in
/-- **The right merge `m (I ⊗ c)` is a bank member** (Lemma 13.19, the merges `β_i = m(I ⊗ γ_i)`,
and Lemma 13.27, the maps `π_g = m(I ⊗ α_g)`): from the product `m` of `A`, the wire of `A` and the map `c` into `A`. -/
theorem currentCodeMapBank_rightMerge (iso : Aᴴ * A = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u p p A A)
    {m : Matrix I (I × I) ℂ} (mul : m ∈ R.currentCodeMapBank (Fin.append u u) u (Fin.append p p) p
      (orderedProductChart A A) A)
    {γ : Matrix I J ℂ} (map : γ ∈ R.currentCodeMapBank v u q p B A) :
    m * ((1 : Matrix I I ℂ) ⊗ₖ γ) ∈ R.currentCodeMapBank (Fin.append u v) u (Fin.append p q) p
      (orderedProductChart A B) A :=
  R.currentCodeMapBank_series (by convert orderedProductChart_isometry A A iso iso)
    (R.currentCodeMapBank_parallel wire map) mul

/-- **The coaction reader `(β ⊗ I)(I ⊗ δ)` is a bank member** (Lemma 13.19): from a
member `β : A ⊗ B → A` and a member `δ : C → B ⊗ C`, with the wires of `A` and `C`. -/
theorem currentCodeMapBank_coactionReader (isoA : Aᴴ * A = 1) (isoB : Bᴴ * B = 1) (isoC : Cᴴ * C = 1)
    (wireA : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u p p A A)
    (wireC : (1 : Matrix K K ℂ) ∈ R.currentCodeMapBank w w s s C C)
    {β : Matrix I (I × J) ℂ} (merge : β ∈ R.currentCodeMapBank (Fin.append u v) u (Fin.append p q) p
      (orderedProductChart A B) A)
    {δ : Matrix (J × K) K ℂ} (coaction : δ ∈ R.currentCodeMapBank w (Fin.append v w) s (Fin.append q s)
      C (orderedProductChart B C)) :
    (β ⊗ₖ (1 : Matrix K K ℂ)) * ((1 : Matrix I I ℂ) ⊗ₖ δ).submatrix (Equiv.prodAssoc I J K) id ∈
      R.currentCodeMapBank (Fin.append u w) (Fin.append u w) (Fin.append p s) (Fin.append p s)
        (orderedProductChart A C) (orderedProductChart A C) := by
  have h1 := R.currentCodeMapBank_assocOutputLeft (R.currentCodeMapBank_parallel wireA coaction)
  have h2 := R.currentCodeMapBank_parallel merge wireC
  exact R.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ C (orderedProductChart_isometry A B isoA isoB) isoC) h1 h2

end SymPlGH.TwoSorted.ResiduePalette

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Structure
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces Word
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- An empty word followed by a word, read along the cast of the lengths. -/
theorem append_nil_cast {α : Type} {n : ℕ} (u : Fin 0 → α) (v : Fin n → α) (h : n = 0 + n) (k : Fin n) :
    Fin.append u v (Fin.cast h k) = v k := by
  rw [← Fin.append_right u v k]
  congr 1
  ext
  simp

/-- **The literal slot embedding is a bank member** (Lemma 13.19, the coordinate
embedding `γ_j`): on the frame placed on the concatenated slot words at the ordered product of the
slot charts, when the wire and the unit of every slot are members at its chart. -/
theorem currentCodeMapBank_slotEmbedding : ∀ {N : ℕ} {C : Fin (N + 1) → Type} [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (W : Fin (N + 1) → Word (Letter R))
    (χ : ∀ i, Matrix (Fin (len (W i)) → Fin q ⊕ Fin q) (C i) ℂ),
    (∀ i, (1 : Matrix (C i) (C i) ℂ) ∈ R.currentCodeMapBank (shores (W i)) (shores (W i))
      (currents (W i)) (currents (W i)) (χ i) (χ i)) →
    (∀ i, unitColumn (C i) ∈ R.currentCodeMapBank (shores (.empty : Word (Letter R))) (shores (W i))
      (currents (.empty : Word (Letter R))) (currents (W i)) (emptyChart q) (χ i)) →
    ∀ j, slotEmbedding (C := C) j ∈ R.currentCodeMapBank (shores (W j)) (shores (frameCableWord W))
      (currents (W j)) (currents (frameCableWord W)) (χ j) (frameCableChart W χ)
  | 0, C, _, _, W, χ, wire, _, j => by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    have h := R.currentCodeMapBank_recastCuts (wire 0) rfl rfl rfl rfl rfl rfl (Equiv.refl (C 0))
      (oneSlotEquiv C) rfl rfl
    refine Set.mem_of_eq_of_mem ?_ h
    ext t x
    simp [slotEmbedding, oneSlotEquiv, Matrix.one_apply]
  | N + 1, C, _, _, W, χ, wire, unit, j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · have tail := currentCodeMapBank_frameUnit (fun i => W i.succ) (fun i => χ i.succ)
        (fun i => unit i.succ)
      have pair := R.currentCodeMapBank_parallel (wire 0) tail
      have h := R.currentCodeMapBank_recastCuts (u' := shores (W 0)) (v' := shores (frameCableWord W))
        (p' := currents (W 0)) (q' := currents (frameCableWord W)) (A' := χ 0)
        (B' := frameCableChart W χ) pair
        (show len (W 0) = len (W 0) + len (.empty : Word (Letter R)) from rfl) rfl
        (by funext i; exact Fin.append_left _ _ i) (by rw [shores_frameCableWord_succ]; rfl)
        (by funext i; exact Fin.append_left _ _ i) (by rw [currents_frameCableWord_succ]; rfl)
        (Equiv.prodPUnit (C 0)).symm (Fin.consEquiv C).symm
        (by ext z x; exact mul_one (χ 0 z x)) rfl
      refine Set.mem_of_eq_of_mem ?_ h
      ext t x
      simp [slotEmbedding, Matrix.one_apply]
    · have IH := currentCodeMapBank_slotEmbedding (fun i => W i.succ) (fun i => χ i.succ)
        (fun i => wire i.succ) (fun i => unit i.succ) j
      have pair := R.currentCodeMapBank_parallel (unit 0) IH
      have h := R.currentCodeMapBank_recastCuts (u' := shores (W j.succ))
        (v' := shores (frameCableWord W)) (p' := currents (W j.succ)) (q' := currents (frameCableWord W))
        (A' := χ j.succ) (B' := frameCableChart W χ) pair
        (show len (W j.succ) = len (.empty : Word (Letter R)) + len (W j.succ) from (Nat.zero_add _).symm) rfl
        (by funext k; exact append_nil_cast _ _ _ k)
        (by rw [shores_frameCableWord_succ]; rfl)
        (by funext k; exact append_nil_cast _ _ _ k)
        (by rw [currents_frameCableWord_succ]; rfl)
        (Equiv.punitProd (C j.succ)).symm (Fin.consEquiv C).symm
        (by
          ext z x
          change (1 : ℂ) * χ j.succ _ x = _
          rw [one_mul]
          congr 1
          funext i
          exact congrArg z (Fin.ext (by rw [Fin.val_cast, Fin.val_natAdd]; exact Nat.zero_add _)))
        rfl
      refine Set.mem_of_eq_of_mem ?_ h
      ext t x
      simp only [slotEmbedding, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
        Fin.consEquiv, Equiv.coe_fn_symm_mk, Equiv.punitProd_symm_apply, unitColumn, one_mul, Fin.tail]
      exact if_congr Iff.rfl rfl rfl

/-- **The slot merge `β_j = m (I ⊗ γ_j)` is a bank member** (Lemma 13.19): on the
frame of a code family placed on the code words at the ordered product of the code charts, from
the code inputs (isometric charts, wires, units, COPY products, crossings). -/
theorem currentCodeMapBank_slotMerge {σ : Type} [Fintype σ] [DecidableEq σ] (Fm : CodeFamily σ)
    (codeWord : σ → Word (Letter R))
    (codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin q ⊕ Fin q) (Fm.X s) ℂ)
    (iso : ∀ s, (codeChart s)ᴴ * codeChart s = 1)
    (wire : ∀ s, (1 : Matrix (Fm.X s) (Fm.X s) ℂ) ∈ R.currentCodeMapBank (shores (codeWord s))
      (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s))
    (unit : ∀ s, unitColumn (Fm.X s) ∈ R.currentCodeMapBank (shores (.empty : Word (Letter R)))
      (shores (codeWord s)) (currents (.empty : Word (Letter R))) (currents (codeWord s)) (emptyChart q)
      (codeChart s))
    (mul : ∀ s, copyProduct (Fm.X s) ∈ R.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord s))) (shores (codeWord s))
      (Fin.append (currents (codeWord s)) (currents (codeWord s))) (currents (codeWord s))
      (orderedProductChart (codeChart s) (codeChart s)) (codeChart s))
    (cross : ∀ s t, Fm.cross s t ∈ R.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord t)))
      (Fin.append (shores (codeWord t)) (shores (codeWord s)))
      (Fin.append (currents (codeWord s)) (currents (codeWord t)))
      (Fin.append (currents (codeWord t)) (currents (codeWord s)))
      (orderedProductChart (codeChart s) (codeChart t)) (orderedProductChart (codeChart t) (codeChart s)))
    {N : ℕ} (sort : Fin (N + 1) → σ) (j : Fin (N + 1)) :
    Fm.frameMul sort * ((1 : Matrix (Fm.Tup sort) (Fm.Tup sort) ℂ) ⊗ₖ
        slotEmbedding (C := fun i => Fm.X (sort i)) j) ∈
      R.currentCodeMapBank
        (Fin.append (shores (frameCableWord (fun i => codeWord (sort i)))) (shores (codeWord (sort j))))
        (shores (frameCableWord (fun i => codeWord (sort i))))
        (Fin.append (currents (frameCableWord (fun i => codeWord (sort i)))) (currents (codeWord (sort j))))
        (currents (frameCableWord (fun i => codeWord (sort i))))
        (orderedProductChart (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i)))
          (codeChart (sort j)))
        (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i))) :=
  R.currentCodeMapBank_rightMerge
    (frameCableChart_isometry _ _ (fun i => iso (sort i)))
    (frameCableChart_wire _ _ (fun i => wire (sort i)))
    (currentCodeMapBank_frameMul Fm codeWord codeChart iso wire mul cross sort)
    (currentCodeMapBank_slotEmbedding (fun i => codeWord (sort i)) (fun i => codeChart (sort i))
      (fun i => wire (sort i)) (fun i => unit (sort i)) j)

end SymPlGH.Record.Direct

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

section Algebra

/-- The coaction of a family of maps `ρ_x : Y → Y`: `y ↦ ∑_x e_x ⊗ ρ_x y`. -/
def coactionMatrix {X Y : Type} (ρ : X → Matrix Y Y ℂ) : Matrix (X × Y) Y ℂ :=
  Matrix.of fun xy y => ρ xy.1 xy.2 y


variable {G X Y : Type} [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [DecidableEq X] in
/-- **The coaction reader in entries** (Lemma 13.19): `(β ⊗ I)(I ⊗ δ)` with
`β = m (I ⊗ γ)` and the coaction `δ y = ∑_x e_x ⊗ ρ_x y` is `∑_x R(γ e_x) ⊗ ρ_x`, the right
multiplication by the image of each point tensored with the action of the point. -/
theorem coactionReader_eq (m : Matrix G (G × G) ℂ) (γ : Matrix G X ℂ) (ρ : X → Matrix Y Y ℂ) :
    ((m * ((1 : Matrix G G ℂ) ⊗ₖ γ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((1 : Matrix G G ℂ) ⊗ₖ coactionMatrix ρ).submatrix (Equiv.prodAssoc G X Y) id =
      ∑ x, rightMulM m (fun t => γ t x) ⊗ₖ ρ x := by
  ext ⟨a', y'⟩ ⟨a, y⟩
  have hβ : ∀ b x, (m * ((1 : Matrix G G ℂ) ⊗ₖ γ)) a' (b, x) = ∑ t, m a' (b, t) * γ t x := by
    intro b x
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simp [Matrix.kroneckerMap_apply]
    · intro c _ hc
      simp [Matrix.kroneckerMap_apply, hc]
    · simp
  rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single y']
    · simp [Matrix.kroneckerMap_apply, hβ, coactionMatrix, rightMulM]
    · intro y'' _ h
      simp [Matrix.kroneckerMap_apply, Ne.symm h]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y'' _ => ?_
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hb]
  · simp

/-- The right insertion of `B *ᵥ z` is `(I ⊗ B)` after the right insertion of `z`. -/
theorem insertRight_mulVec (B : Matrix G G ℂ) (z : G → ℂ) :
    insertRight (B *ᵥ z) = ((1 : Matrix G G ℂ) ⊗ₖ B) * insertRight z := by
  have h : ∀ w : G → ℂ, insertRight w = colTensor (1 : Matrix G G ℂ) w := fun w => by
    ext ⟨a, b⟩ c
    simp [insertRight, colTensor, Matrix.one_apply]
  rw [h, h, colTensor_mulVec]

/-- **Right multiplication by a projected vector** (Lemma 13.19, the pattern projection is central):
if `m (I ⊗ O) = O m`, then `R(O z) = O R(z)`. -/
theorem rightMulM_mulVec_of_central (m : Matrix G (G × G) ℂ) (O : Matrix G G ℂ)
    (central : m * ((1 : Matrix G G ℂ) ⊗ₖ O) = O * m) (z : G → ℂ) :
    rightMulM m (O *ᵥ z) = O * rightMulM m z := by
  rw [rightMulM_eq_mul, rightMulM_eq_mul, insertRight_mulVec, ← Matrix.mul_assoc, central,
    Matrix.mul_assoc]

end Algebra

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {n : ℕ} (sort : Fin (n + 2) → σ)

/-- **The reader at slot `j` with the slot images of the regular range** (Lemma 13.19):
`∑_x R(z_j(x)) ⊗ ρ_x` for the action `ρ` of the code `s` on a letter. -/
def regularSlotReader (j : Fin (n + 2)) (s : σ) {Y : Type} [Fintype Y] (ρ : F.X s → Matrix Y Y ℂ) :
    Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ :=
  ∑ x, rightMulM (F.frameMul sort) (fun t => F.slotImageOn sort j ⟨s, x⟩ t ()) ⊗ₖ ρ x

/-- **The literal reader at slot `j`** (Lemma 13.19): `∑_x R(γ_j(e_x)) ⊗ ρ_x` with the
literal slot column. It is the composite `(β_j ⊗ I)(I ⊗ δ)` of palette maps
(`literalSlotReader_eq_comp`). -/
def literalSlotReader (j : Fin (n + 2)) (s : σ) {Y : Type} [Fintype Y] (ρ : F.X s → Matrix Y Y ℂ) :
    Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ :=
  ∑ x, rightMulM (F.frameMul sort) (fun t => F.slotColumn sort j s t x) ⊗ₖ ρ x

/-- The literal slot reader is the composite of the frame product, the slot copy and the reading
    `ρ`. -/
theorem literalSlotReader_eq_comp (j : Fin (n + 2)) (s : σ) {Y : Type} [Fintype Y] [DecidableEq Y]
    (ρ : F.X s → Matrix Y Y ℂ) :
    F.literalSlotReader sort j s ρ =
      ((F.frameMul sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ F.slotColumn sort j s)) ⊗ₖ
          (1 : Matrix Y Y ℂ)) *
        ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ coactionMatrix ρ).submatrix
          (Equiv.prodAssoc (F.Tup sort) (F.X s) Y) id :=
  (coactionReader_eq _ _ ρ).symm

variable {sort} {k : ℕ} (S : F.SlotResolution sort k)

/-- **The reader with the regular slot images is the regular projection times the literal reader**
(Lemma 13.19: the multiplication by a pattern indicator is a central orthogonal projection). -/
theorem regularSlotReader_eq (j : Fin (n + 2)) (s : σ) {Y : Type} [Fintype Y] [DecidableEq Y]
    (ρ : F.X s → Matrix Y Y ℂ) :
    F.regularSlotReader sort j s ρ =
      ((S.ι * S.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * F.literalSlotReader sort j s ρ := by
  unfold regularSlotReader literalSlotReader
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hz : (fun t => F.slotImageOn sort j ⟨s, x⟩ t ()) =
      (S.ι * S.ιᴴ) *ᵥ fun t => F.slotColumn sort j s t x := by
    funext t
    rw [S.range, F.slotImageOn_eq_regular sort j s x]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hz, rightMulM_mulVec_of_central _ _ (SlotResolution.frameMul_regular_right S), ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

/-- **The regular and the literal readers have the same compression** by the regular coordinates. -/
theorem compress_regularSlotReader (j : Fin (n + 2)) (s : σ) {Y : Type} [Fintype Y] [DecidableEq Y]
    (ρ : F.X s → Matrix Y Y ℂ) :
    (S.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * F.regularSlotReader sort j s ρ * (S.ι ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (S.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * F.literalSlotReader sort j s ρ * (S.ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [F.regularSlotReader_eq S, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← Matrix.mul_assoc, S.iso, Matrix.one_mul]

/-- **The literal reader commutes with the regular projection** (Lemma 13.19). -/
theorem literalSlotReader_regular (j : Fin (n + 2)) (s : σ) {Y : Type} [Fintype Y] [DecidableEq Y]
    (ρ : F.X s → Matrix Y Y ℂ) :
    ((S.ι * S.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * F.literalSlotReader sort j s ρ =
      F.literalSlotReader sort j s ρ * ((S.ι * S.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  unfold literalSlotReader
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    rightMulM_commute _ _ (SlotResolution.frameMul_regular_left S)]

end CodeFamily

end SymPlGH.Evaluation.Frames

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces Word
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **The literal reader of a letter at a slot is a bank member** (Lemma 13.19: a
reader which is a natural dagger action of a code splits a strand into the projections `Θ_i`): the
composite of the coaction `δ` of the action of the code `s` on the letter, the slot merge `β_j` and
the wire of the letter, on the frame of a code family placed on the code words, from the code
inputs and the coaction as a bank member. -/
theorem currentCodeMapBank_literalSlotReader {σ : Type} [Fintype σ] [DecidableEq σ] (Fm : CodeFamily σ)
    (codeWord : σ → Word (Letter R))
    (codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin q ⊕ Fin q) (Fm.X s) ℂ)
    (iso : ∀ s, (codeChart s)ᴴ * codeChart s = 1)
    (wire : ∀ s, (1 : Matrix (Fm.X s) (Fm.X s) ℂ) ∈ R.currentCodeMapBank (shores (codeWord s))
      (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s))
    (unit : ∀ s, unitColumn (Fm.X s) ∈ R.currentCodeMapBank (shores (.empty : Word (Letter R)))
      (shores (codeWord s)) (currents (.empty : Word (Letter R))) (currents (codeWord s)) (emptyChart q)
      (codeChart s))
    (mul : ∀ s, copyProduct (Fm.X s) ∈ R.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord s))) (shores (codeWord s))
      (Fin.append (currents (codeWord s)) (currents (codeWord s))) (currents (codeWord s))
      (orderedProductChart (codeChart s) (codeChart s)) (codeChart s))
    (cross : ∀ s t, Fm.cross s t ∈ R.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord t)))
      (Fin.append (shores (codeWord t)) (shores (codeWord s)))
      (Fin.append (currents (codeWord s)) (currents (codeWord t)))
      (Fin.append (currents (codeWord t)) (currents (codeWord s)))
      (orderedProductChart (codeChart s) (codeChart t)) (orderedProductChart (codeChart t) (codeChart s)))
    {n : ℕ} (sort : Fin (n + 2) → σ) (j : Fin (n + 2)) {s : σ} (hs : sort j = s)
    {Y : Type} [Fintype Y] [DecidableEq Y] (ρ : Fm.X s → Matrix Y Y ℂ)
    {L : Word (Letter R)} {H : Matrix (Fin (len L) → Fin q ⊕ Fin q) Y ℂ} (isoH : Hᴴ * H = 1)
    (wireH : (1 : Matrix Y Y ℂ) ∈ R.currentCodeMapBank (shores L) (shores L) (currents L) (currents L) H H)
    (coaction : SymPlGH.Evaluation.Frames.coactionMatrix ρ ∈ R.currentCodeMapBank (shores L) (Fin.append (shores (codeWord s)) (shores L))
      (currents L) (Fin.append (currents (codeWord s)) (currents L)) H (orderedProductChart (codeChart s) H)) :
    Fm.literalSlotReader sort j s ρ ∈ R.currentCodeMapBank
      (Fin.append (shores (frameCableWord (fun i => codeWord (sort i)))) (shores L))
      (Fin.append (shores (frameCableWord (fun i => codeWord (sort i)))) (shores L))
      (Fin.append (currents (frameCableWord (fun i => codeWord (sort i)))) (currents L))
      (Fin.append (currents (frameCableWord (fun i => codeWord (sort i)))) (currents L))
      (orderedProductChart (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i))) H)
      (orderedProductChart (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i))) H) := by
  subst hs
  rw [CodeFamily.literalSlotReader_eq_comp, CodeFamily.slotColumn_self]
  exact R.currentCodeMapBank_coactionReader (frameCableChart_isometry _ _ (fun i => iso (sort i)))
    (iso (sort j)) isoH (frameCableChart_wire _ _ (fun i => wire (sort i))) wireH
    (currentCodeMapBank_slotMerge Fm codeWord codeChart iso wire unit mul cross sort j) coaction

end SymPlGH.Record.Direct
