module

public import SymPlGH.Evaluation.Odd.Record.LegsX.ChargedFuse
public import SymPlGH.Even.Record.OpenedActionReader

@[expose] public section

attribute [local simp] Function.swap

/-!
# The readers of the fused pairs from a natural action of a code on the pair (Lemma 15.17)

Lemma 15.17 (the action of a point λ of the opened `J` at `(i, j)` is the orthogonal projection of `Y_(ij)` onto its
part, the projections of the distinct points sum to `I` on `Y_(ij)`, and a reader and its adjoint
are actual), Lemma 13.19 (a reader that is a natural dagger action of a code splits a strand into
orthogonal bimodule projections `Θ_i`
summing to the identity), Lemma 13.23.

At the charged datum on a resolved frame, a code of sort `srt k` acts on the pair word `[l(s, 1), l(s, −1)]` of
each shore by orthogonal projections `ρ_x`, one for each point `x` of the code in the frame (`SortPoints`), summing to
one (`ResolvedChargedData.ExtendedReaders`). The opened reader at the slot `i` of that sort is
`Θ_i = ∑ₓ R(h_(i,x)) ⊗ ρ_x` (`actionReader`, with the images `h_(i,x)` of the points), read in the record field
through a lift `readerL` of its entries. Its right linearity for the right action of the fused letter (the naturality
of the action for the passages) is the one input (`ExtendedReaders.right`). From these, the reader clauses of the fused
letters hold (`ExtendedReaders.readerLaws`): left linearity by the associativity of the reference, self-adjointness
since the right multiplications by the images of the points and the `ρ_x` are self-adjoint, orthogonality and
completeness from the images of one point over the slots, and the transport by the slot action since the slot action
moves the images of the points. These identities are proved in `ℂ` (Even/Record/OpenedActionReader) and carried to the
record field by the injectivity of its complex embedding. This gives the readers and their laws that
`ResolvedChargedData.fusedInputs` takes.

On a slot resolution of a code family (`ChargedInputData.ExtendedReaders`) the points are the coordinate idempotents
of the slot resolution (`ChargedInputData.ExtendedReaders.toResolved`, `SlotResolution.sortPoints`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Record.Legs SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open scoped Kronecker

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P}

/-- The leg of a reader of the slots of one sort is that sort. -/
theorem ReaderSystem.ofSort_get {σ : Type} [Fintype σ] [DecidableEq σ] (slots : σ → ℕ) (s : σ)
    (t : Fin (ReaderSystem.ofSort slots s).w.length) : (ReaderSystem.ofSort slots s).w.get t = s := by
  obtain ⟨_ | n, h⟩ := t
  · rfl
  · exact absurd h (by simp)

/-- **The product of a finite family of matrices** in the order of `Fin n`; at `n = 1` the matrix itself. -/
def finProdM {m : Type} [Fintype m] [DecidableEq m] : (n : ℕ) → (Fin n → Matrix m m ℂ) → Matrix m m ℂ
  | 0, _ => 1
  | 1, f => f ⟨0, Nat.zero_lt_one⟩
  | n + 2, f => f ⟨0, Nat.zero_lt_succ _⟩ * finProdM (n + 1) fun t => f t.succ

/-- A product of matrices commuting with a matrix commutes with it. -/
theorem finProdM_comm {m : Type} [Fintype m] [DecidableEq m] (S : Matrix m m ℂ) :
    ∀ (n : ℕ) (f : Fin n → Matrix m m ℂ), (∀ t, S * f t = f t * S) → S * finProdM n f = finProdM n f * S
  | 0, _, _ => by simp [finProdM]
  | 1, f, h => h ⟨0, Nat.zero_lt_one⟩
  | n + 2, f, h => by
    show S * (f ⟨0, Nat.zero_lt_succ _⟩ * finProdM (n + 1) fun t => f t.succ) =
      (f ⟨0, Nat.zero_lt_succ _⟩ * finProdM (n + 1) fun t => f t.succ) * S
    rw [← Matrix.mul_assoc, h ⟨0, Nat.zero_lt_succ _⟩, Matrix.mul_assoc,
      finProdM_comm S (n + 1) _ (fun t => h t.succ), Matrix.mul_assoc]

/-- **A matrix commuting with the left multiplications satisfies the left law of the readers.** -/
theorem left_of_leftComm {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
    (m : Matrix G (G × G) ℂ) (N : Matrix (G × Y) (G × Y) ℂ)
    (h : ∀ x : G → ℂ, (leftMulM m x ⊗ₖ (1 : Matrix Y Y ℂ)) * N = N * (leftMulM m x ⊗ₖ (1 : Matrix Y Y ℂ)))
    (p : G × Y) (a₀ b₀ : G) (y : Y) :
    ∑ t, N p (t, y) * m t (a₀, b₀) =
      ∑ s, ∑ y₁, m p.1 (a₀, s) * (if y₁ = p.2 then 1 else 0) * N (s, y₁) (b₀, y) := by
  have e := congrFun (congrFun (h (Pi.single a₀ 1)) p) (b₀, y)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, leftMulM, Matrix.of_apply,
    Matrix.one_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at e
  rw [← e]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y₁ _ => ?_
  by_cases hy : y₁ = p.2
  · subst hy; simp
  · simp [hy, Ne.symm hy]

/-- **A matrix satisfying the left law of the readers commutes with the left multiplications.** -/
theorem leftComm_of_left {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
    (m : Matrix G (G × G) ℂ) (N : Matrix (G × Y) (G × Y) ℂ)
    (hl : ∀ (p : G × Y) (a₀ b₀ : G) (y : Y), ∑ t, N p (t, y) * m t (a₀, b₀) =
      ∑ s, ∑ y₁, m p.1 (a₀, s) * (if y₁ = p.2 then 1 else 0) * N (s, y₁) (b₀, y)) (x : G → ℂ) :
    (leftMulM m x ⊗ₖ (1 : Matrix Y Y ℂ)) * N = N * (leftMulM m x ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext ⟨p, y'⟩ ⟨b, y⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, leftMulM, Matrix.of_apply, Matrix.one_apply]
  have hl'' : ∀ a, ∑ t, N (p, y') (t, y) * m t (a, b) = ∑ s, m p (a, s) * N (s, y') (b, y) := fun a => by
    rw [hl (p, y') a b y]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc ∑ s, ∑ y₁, (∑ a, m p (a, s) * x a) * (if y' = y₁ then 1 else 0) * N (s, y₁) (b, y)
        = ∑ s, (∑ a, m p (a, s) * x a) * N (s, y') (b, y) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = ∑ a, x a * ∑ s, m p (a, s) * N (s, y') (b, y) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, x a * ∑ t, N (p, y') (t, y) * m t (a, b) := by simp only [hl'']
    _ = ∑ t, N (p, y') (t, y) * ∑ a, m t (a, b) * x a := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, ∑ y₂, N (p, y') (t, y₂) * ((∑ a, m t (a, b) * x a) * (if y₂ = y then 1 else 0)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

namespace ResolvedChargedData


variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

/-- The product of the reference in `ℂ`, on the coordinates of the record datum. -/
abbrev mB : Matrix (Fin X.base.rdim) (Fin X.base.rdim × Fin X.base.rdim) ℂ := Fr.mul

/-- The image of a point at a slot, on the coordinates of the record datum. -/
abbrev hB {s : σ} (pts : SortPoints Fr s) (i : Fin (X.base.slots s)) (x : pts.X) : Fin X.base.rdim → ℂ := pts.h i x

/-- The slot action in `ℂ`, on the coordinates of the record datum. -/
abbrev αB (g : X.base.Perms) : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ :=
  Fr.α (show SlotPerm slots from g)

/-- The opened reader in `ℂ` of an action by projections at a slot of its sort. -/
abbrev pairActionReader (srt : Fin 2 → σ) (pts : ∀ j, SortPoints Fr (srt j)) (Jproj : ∀ j, (pts j).X →
      Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (j : Fin 2) (i : Fin (X.base.slots (srt j))) :
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) ℂ :=
  actionReader X.mB (X.hB (pts j) i) (Jproj j)

/-- The opened reader in `ℂ` of an action at a slot of its sort, by the images `img j i λ` at the slot of the
coordinates `λ` of the action and the matrices `act j λ` of the action on the pair word:
`∑_λ R(img j i λ) ⊗ act j λ`. -/
abbrev actionPairReader (srt : Fin 2 → σ) {Λ : Fin 2 → Type} [∀ j, Fintype (Λ j)]
    (img : ∀ j, Fin (X.base.slots (srt j)) → Λ j → Fin X.base.rdim → ℂ)
    (act : ∀ j, Λ j → Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (j : Fin 2) (i : Fin (X.base.slots (srt j))) :
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) ℂ :=
  actionReader X.mB (img j i) (act j)

/-- **The opened reader of a reader system**: the product along the legs of the reader `i` of the opened readers
`∑_λ R(img j t (leg t) λ) ⊗ act j t λ` of the codes of the sorts of the legs; at one leg the opened reader of the
slot. -/
abbrev legPairReader (srt : Fin 2 → σ) (rs : (j : Fin 2) → ReaderSystem X.base.slots (srt j))
    {Λ : (j : Fin 2) → Fin (rs j).w.length → Type} [∀ j t, Fintype (Λ j t)]
    (img : ∀ j t, Fin (X.base.slots ((rs j).w.get t)) → Λ j t → Fin X.base.rdim → ℂ)
    (act : ∀ j t, Λ j t → Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (j : Fin 2) (i : Fin (rs j).n) :
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) ℂ :=
  finProdM (rs j).w.length fun t => actionReader X.mB (img j t ((rs j).legs i t)) (act j t)

theorem mB_assoc : ∀ i a b d, ∑ t, X.mB i (t, d) * X.mB t (a, b) = ∑ t, X.mB i (a, t) * X.mB t (b, d) :=
  Fr.mul_assoc

theorem hB_herm {s : σ} (pts : SortPoints Fr s) (i : Fin (X.base.slots s)) (x : pts.X) :
    (rightMulM X.mB (X.hB pts i x))ᴴ = rightMulM X.mB (X.hB pts i x) :=
  pts.herm i x

theorem hB_mul {s : σ} (pts : SortPoints Fr s) (i j : Fin (X.base.slots s)) (x : pts.X) :
    rightMulM X.mB (X.hB pts i x) * rightMulM X.mB (X.hB pts j x) =
      if i = j then rightMulM X.mB (X.hB pts i x) else 0 :=
  pts.mul i j x

theorem hB_sum {s : σ} (pts : SortPoints Fr s) (x : pts.X) :
    ∑ i : Fin (X.base.slots s), rightMulM X.mB (X.hB pts i x) = 1 :=
  pts.sum x

theorem hB_moves (g : X.base.Perms) {s : σ} (pts : SortPoints Fr s) (i : Fin (X.base.slots s)) (x : pts.X) :
    X.αB g * rightMulM X.mB (X.hB pts i x) = rightMulM X.mB (X.hB pts (g s i) x) * X.αB g :=
  pts.moves g i x

/-- **A natural dagger action of a code on each fused pair** (Lemmas 15.17 and 13.19), with its opened readers read in
the record field: for each fused letter, the coordinates `Λ j` of the action, their images at the slots of the sort
`srt j` and the matrices of the action on the pair word; the opened readers `∑_λ R(img j i λ) ⊗ act j λ` self-adjoint,
orthogonal over the slots, summing to one and moved by the slot action as the slots; the opened readers lifted to the
record field entrywise; their right linearity for the right action of the fused letter. -/
structure ExtendedReaders where
  srt : Fin 2 → σ
  /-- The reader system of each fused letter: the slots of the sort `srt j`, unless the readers are pieces read on
  tuples of slots (Lemma 15.17). -/
  rs : (j : Fin 2) → ReaderSystem X.base.slots (srt j) := fun j => ReaderSystem.ofSort X.base.slots (srt j)
  /-- The coordinates of the action of the code of the sort of each leg. -/
  Λ : (j : Fin 2) → Fin (rs j).w.length → Type
  [fintypeΛ : ∀ j t, Fintype (Λ j t)]
  [decEqΛ : ∀ j t, DecidableEq (Λ j t)]
  /-- The images of the coordinates at the slots of the sort of each leg. -/
  img : ∀ j t, Fin (X.base.slots ((rs j).w.get t)) → Λ j t → Fin X.base.rdim → ℂ
  /-- The action of the coordinates on the pair word. -/
  act : ∀ j t, Λ j t → Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ
  herm : ∀ j i, (X.legPairReader srt rs img act j i)ᴴ = X.legPairReader srt rs img act j i
  orth : ∀ j i i', X.legPairReader srt rs img act j i * X.legPairReader srt rs img act j i' =
    if i = i' then X.legPairReader srt rs img act j i else 0
  sum : ∀ j, ∑ i, X.legPairReader srt rs img act j i = 1
  moves : ∀ (g : X.base.Perms) j i,
    (X.αB g ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)) *
        X.legPairReader srt rs img act j i =
      X.legPairReader srt rs img act j ((rs j).act g i) *
        (X.αB g ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ))
  readerL : ∀ j, Fin (rs j).n →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K
  readerL_emb : ∀ j i p q, X.L.complexEmbedding (readerL j i p q) = X.legPairReader srt rs img act j i p q
  /-- The right linearity of the readers of the fused letters (the naturality of the action for the
  passages through the pair). -/
  right : ∀ (a : Fin 2) i, (X.fusedSys srt rs readerL).reader a i * (X.fusedSys srt rs readerL).rightAct a =
    (X.fusedSys srt rs readerL).rightAct a * ((X.fusedSys srt rs readerL).reader a i ⊗ₖ 1)

attribute [instance] ExtendedReaders.fintypeΛ ExtendedReaders.decEqΛ

/-- **The natural dagger action of the points of a code on each fused pair** (Lemmas 15.17, 13.19 and 13.23): the
points of the code of the sort `srt j` in the frame, orthogonal projections of the pair word, one for each point,
summing to one; the opened readers `∑ₓ R(h_(i,x)) ⊗ ρ_x` are self-adjoint, orthogonal over the slots, sum to one and
are moved by the slot action, from the images of one point over the slots. -/
def ExtendedReaders.ofPoints (srt : Fin 2 → σ) (pts : ∀ j, SortPoints Fr (srt j))
    (Jproj : ∀ j, (pts j).X →
      Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (herm : ∀ j x, (Jproj j x)ᴴ = Jproj j x)
    (orth : ∀ j x x', Jproj j x * Jproj j x' = if x = x' then Jproj j x else 0)
    (sum : ∀ j, ∑ x, Jproj j x = 1)
    (readerL : ∀ j, Fin (X.base.slots (srt j)) →
      Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
        (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K)
    (readerL_emb : ∀ j i p q, X.L.complexEmbedding (readerL j i p q) = X.pairActionReader srt pts Jproj j i p q)
    (right : ∀ (a : Fin 2) i, (X.fused srt readerL).reader a i * (X.fused srt readerL).rightAct a =
      (X.fused srt readerL).rightAct a * ((X.fused srt readerL).reader a i ⊗ₖ 1)) :
    ExtendedReaders X where
  srt := srt
  Λ j _ := (pts j).X
  img j t i := X.hB (pts j) (Fin.cast (congrArg X.base.slots (ReaderSystem.ofSort_get X.base.slots (srt j) t)) i)
  act j _ := Jproj j
  herm j i := show (actionReader X.mB (X.hB (pts j) i) (Jproj j))ᴴ = actionReader X.mB (X.hB (pts j) i) (Jproj j) from
    actionReader_herm X.mB (X.hB (pts j) i) (Jproj j) (fun x => X.hB_herm (pts j) i x) (herm j)
  orth j i i' := show actionReader X.mB (X.hB (pts j) i) (Jproj j) * actionReader X.mB (X.hB (pts j) i') (Jproj j) =
      if i = i' then actionReader X.mB (X.hB (pts j) i) (Jproj j) else 0 from
    actionReader_mul X.mB (fun i x => X.hB (pts j) i x) (Jproj j) (fun i j' x => X.hB_mul (pts j) i j' x) (orth j) i i'
  sum j := show ∑ i, actionReader X.mB (X.hB (pts j) i) (Jproj j) = 1 from
    actionReader_sum X.mB (fun i x => X.hB (pts j) i x) (Jproj j) (fun x => X.hB_sum (pts j) x) (sum j)
  moves g j i := show (X.αB g ⊗ₖ _) * actionReader X.mB (X.hB (pts j) i) (Jproj j) =
      actionReader X.mB (X.hB (pts j) (g (srt j) i)) (Jproj j) * (X.αB g ⊗ₖ _) from
    actionReader_transport X.mB (X.αB g) (X.hB (pts j) i) (X.hB (pts j) (g (srt j) i)) (Jproj j)
      (fun x => X.hB_moves g (pts j) i x)
  readerL := readerL
  readerL_emb := readerL_emb
  right := right

namespace ExtendedReaders

variable {X} (E : ExtendedReaders X)

theorem emb_injective : Function.Injective X.L.complexEmbedding := X.L.complexEmbedding.injective

theorem emb_mul (i : Fin X.base.rdim) (p : Fin X.base.rdim × Fin X.base.rdim) :
    X.L.complexEmbedding (X.base.mul i p) = Fr.mul i p :=
  X.hf _ (X.complexData.mul_mem i p)

theorem emb_slot (g : X.base.Perms) (a b : Fin X.base.rdim) :
    X.L.complexEmbedding (X.base.slotAction g a b) = X.αB g a b :=
  X.hf _ (X.complexData.slotAction_mem g a b)

theorem emb_mulMap (i : Fin X.base.rdim) (p : Fin X.base.rdim × Fin X.base.rdim) :
    X.L.complexEmbedding (X.complexData.mul.map X.f i p) = Fr.mul i p :=
  X.hf _ (X.complexData.mul_mem i p)

/-- The number of coordinates of a pair word. -/
abbrev dimP (j : Fin 2) : ℕ := Fintype.card (WordIdx X.base.letterDim (X.pairOf j))

/-- The coordinates of a fused letter as those of its pair word. -/
abbrev cd (j : Fin 2) : Fin (dimP (X := X) j) ≃ WordIdx X.base.letterDim (X.pairOf j) :=
  (Fintype.equivFin _).symm

/-- The coordinates of an opened fused letter as those of the opened pair word. -/
abbrev cd2 (j : Fin 2) :
    Fin X.base.rdim × Fin (dimP (X := X) j) ≃ Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j) :=
  Equiv.prodCongr (Equiv.refl _) (cd (X := X) j)

/-- The reader of a fused letter in the record field. -/
abbrev rL (j : Fin 2) (i : Fin (E.rs j).n) :
    Matrix (Fin X.base.rdim × Fin (dimP (X := X) j)) (Fin X.base.rdim × Fin (dimP (X := X) j)) X.L.K :=
  Matrix.of fun p q => E.readerL j i (p.1, cd (X := X) j p.2) (q.1, cd (X := X) j q.2)

theorem map_rL (j : Fin 2) (i : Fin (E.rs j).n) :
    (E.rL j i).map X.L.complexEmbedding =
      (X.legPairReader E.srt E.rs E.img E.act j i).submatrix (cd2 (X := X) j) (cd2 (X := X) j) := by
  ext p q
  exact E.readerL_emb j i (cd2 (X := X) j p) (cd2 (X := X) j q)

theorem map_slotAction_kron (j : Fin 2) (g : X.base.Perms) :
    ((X.base.slotAction g ⊗ₖ (1 : Matrix (Fin (dimP (X := X) j)) (Fin (dimP (X := X) j)) X.L.K)).map
        X.L.complexEmbedding) =
      (X.αB g ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j))
        (WordIdx X.base.letterDim (X.pairOf j)) ℂ)).submatrix (cd2 (X := X) j) (cd2 (X := X) j) := by
  ext ⟨a, y⟩ ⟨b, z⟩
  rw [Matrix.map_apply, kroneckerMap_apply, map_mul, emb_slot, Matrix.submatrix_apply, kroneckerMap_apply]
  simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Matrix.one_apply,
    (cd (X := X) j).injective.eq_iff]
  split_ifs <;> simp

theorem rL_left (j : Fin 2) (i : Fin (E.rs j).n) (p : Fin X.base.rdim × Fin (dimP (X := X) j))
    (a₀ b₀ : Fin X.base.rdim) (y : Fin (dimP (X := X) j)) :
    ∑ t, E.rL j i p (t, y) * X.base.mul t (a₀, b₀) =
      ∑ s, ∑ y₁, X.base.mul p.1 (a₀, s) * (if y₁ = p.2 then 1 else 0) * E.rL j i (s, y₁) (b₀, y) := by
  have hN : ∀ x : Fin X.base.rdim → ℂ, (leftMulM X.mB x ⊗ₖ
      (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)) *
        X.legPairReader E.srt E.rs E.img E.act j i =
      X.legPairReader E.srt E.rs E.img E.act j i * (leftMulM X.mB x ⊗ₖ
        (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)) :=
    fun x => finProdM_comm _ _ _ fun t => leftComm_of_left X.mB _
      (fun r a b z => actionReader_left X.mB X.mB_assoc (E.img j t ((E.rs j).legs i t)) (E.act j t) r a b z) x
  have h := left_of_leftComm X.mB _ hN (p.1, cd (X := X) j p.2) a₀ b₀ (cd (X := X) j y)
  apply emb_injective
  simp only [map_sum, map_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, rL, Matrix.of_apply, E.readerL_emb]
  simp only [emb_mulMap]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  exact h

theorem rL_herm (j : Fin 2) (i : Fin (E.rs j).n) : X.base.adj (E.rL j i) = E.rL j i := by
  apply Matrix.map_injective emb_injective
  beta_reduce
  have ha : (X.base.adj (E.rL j i)).map X.L.complexEmbedding = ((E.rL j i).map X.L.complexEmbedding)ᴴ := by
    ext p q
    simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
    exact X.hconj _
  rw [ha, E.map_rL, conjTranspose_submatrix, E.herm j i]

theorem rL_orth (j : Fin 2) (i i' : Fin (E.rs j).n) :
    E.rL j i * E.rL j i' = if i = i' then E.rL j i else 0 := by
  apply Matrix.map_injective emb_injective
  beta_reduce
  rw [Matrix.map_mul, E.map_rL, E.map_rL, Matrix.submatrix_mul_equiv, E.orth j i i']
  split_ifs
  · exact (E.map_rL j i).symm
  · ext p q; simp

theorem rL_sum (j : Fin 2) : ∑ i, E.rL j i = 1 := by
  apply Matrix.map_injective emb_injective
  beta_reduce
  have hs : (∑ i, E.rL j i).map X.L.complexEmbedding = ∑ i, (E.rL j i).map X.L.complexEmbedding := by
    ext p q; simp [Matrix.sum_apply, map_sum]
  rw [hs, Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [E.map_rL]
  have hsub : ∑ i, (X.legPairReader E.srt E.rs E.img E.act j i).submatrix (cd2 (X := X) j) (cd2 (X := X) j) =
      (∑ i, X.legPairReader E.srt E.rs E.img E.act j i).submatrix (cd2 (X := X) j) (cd2 (X := X) j) := by
    ext p q; simp [Matrix.sum_apply]
  rw [hsub, E.sum j, Matrix.submatrix_one_equiv]

theorem rL_slotAction (j : Fin 2) (i : Fin (E.rs j).n) (g : X.base.Perms) :
    (X.base.slotAction g ⊗ₖ (1 : Matrix (Fin (dimP (X := X) j)) (Fin (dimP (X := X) j)) X.L.K)) * E.rL j i =
      E.rL j ((E.rs j).act g i) *
        (X.base.slotAction g ⊗ₖ (1 : Matrix (Fin (dimP (X := X) j)) (Fin (dimP (X := X) j)) X.L.K)) := by
  apply Matrix.map_injective emb_injective
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, E.map_rL, E.map_rL, map_slotAction_kron,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    E.moves g j i]

/-- **The reader clauses of the fused letters** (Lemmas 15.17 and 13.19). -/
theorem readerLaws : ((X.pairGroupingSys E.srt E.rs E.readerL).fuseData).ReaderLaws where
  reader_left a i p a₀ b₀ y := E.rL_left a i p a₀ b₀ y
  reader_right := E.right
  reader_herm a i := E.rL_herm a i
  reader_orth a i j := E.rL_orth a i j
  reader_sum a := E.rL_sum a
  reader_slotAction a i g := E.rL_slotAction a i g

end ExtendedReaders

end ResolvedChargedData

namespace ChargedInputData

variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k}
  {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd)

/-- The product of the reference in `ℂ`, on the coordinates of the record datum. -/
abbrev mB : Matrix (Fin X.base.rdim) (Fin X.base.rdim × Fin X.base.rdim) ℂ := F.compMulOf sort R.ι

/-- The coordinate idempotent of a point at a slot, on the coordinates of the record datum. -/
abbrev hB {s : σ} (i : Fin (X.base.slots s)) (x : F.X s) : Fin X.base.rdim → ℂ := slotIdem R s i x

/-- The slot action in `ℂ`, on the coordinates of the record datum. -/
abbrev αB (g : X.base.Perms) : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ :=
  R.α (show SlotPerm (F.slotCount sort) from g)

/-- The opened reader in `ℂ` of an action by projections at a slot of its sort. -/
abbrev pairActionReader (srt : Fin 2 → σ) (Jproj : ∀ j, F.X (srt j) →
      Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (j : Fin 2) (i : Fin (X.base.slots (srt j))) :
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) ℂ :=
  actionReader X.mB (X.hB i) (Jproj j)

theorem mB_assoc : ∀ i a b d, ∑ t, X.mB i (t, d) * X.mB t (a, b) = ∑ t, X.mB i (a, t) * X.mB t (b, d) :=
  R.compMulOf_assoc

theorem hB_herm {s : σ} (i : Fin (X.base.slots s)) (x : F.X s) :
    (rightMulM X.mB (X.hB i x))ᴴ = rightMulM X.mB (X.hB i x) :=
  slotIdem_herm R s i x

theorem hB_mul (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) {s : σ}
    (i j : Fin (X.base.slots s)) (x : F.X s) :
    rightMulM X.mB (X.hB i x) * rightMulM X.mB (X.hB j x) =
      if i = j then rightMulM X.mB (X.hB i x) else 0 :=
  slotIdem_mul R full s i j x

theorem hB_sum (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) {s : σ} (x : F.X s) :
    ∑ i : Fin (X.base.slots s), rightMulM X.mB (X.hB i x) = 1 :=
  sum_slotIdem R full s x

theorem hB_moves (g : X.base.Perms) {s : σ} (i : Fin (X.base.slots s)) (x : F.X s) :
    X.αB g * rightMulM X.mB (X.hB i x) = rightMulM X.mB (X.hB (g s i) x) * X.αB g :=
  slotIdem_moves R g s i x

/-- **A natural dagger action of a code on each fused pair** (Lemmas 15.17 and 13.19), with its opened
readers read in the record field: orthogonal projections of the pair word, one for each point of the
code, summing to one; the opened readers lifted to the record field entrywise; their right linearity
for the right action of the fused letter. -/
structure ExtendedReaders where
  srt : Fin 2 → σ
  Jproj : ∀ j, F.X (srt j) →
    Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ
  herm : ∀ j x, (Jproj j x)ᴴ = Jproj j x
  orth : ∀ j x x', Jproj j x * Jproj j x' = if x = x' then Jproj j x else 0
  sum : ∀ j, ∑ x, Jproj j x = 1
  /-- As many slots of each sort as the code has points. -/
  full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)
  readerL : ∀ j, Fin (X.base.slots (srt j)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) X.L.K
  readerL_emb : ∀ j i p q, X.L.complexEmbedding (readerL j i p q) = X.pairActionReader srt Jproj j i p q
  /-- The right linearity of the readers of the fused letters (the naturality of the action for the
  passages through the pair). -/
  right : ∀ (a : Fin 2) i, (X.fused srt readerL).reader a i * (X.fused srt readerL).rightAct a =
    (X.fused srt readerL).rightAct a * ((X.fused srt readerL).reader a i ⊗ₖ 1)

namespace ExtendedReaders

variable {X} (E : ExtendedReaders X)

/-- **The readers at the resolved frame of the slot resolution**: the points of the code of the sort `srt j` are the
compressed images of its points at the slots (`SlotResolution.sortPoints`). -/
abbrev toResolved : X.toResolved.ExtendedReaders :=
  ResolvedChargedData.ExtendedReaders.ofPoints X.toResolved E.srt (fun j => R.sortPoints E.full (E.srt j)) E.Jproj
    E.herm E.orth
    E.sum E.readerL E.readerL_emb E.right

theorem emb_injective : Function.Injective X.L.complexEmbedding := X.L.complexEmbedding.injective

theorem emb_mul (i : Fin X.base.rdim) (p : Fin X.base.rdim × Fin X.base.rdim) :
    X.L.complexEmbedding (X.base.mul i p) = F.compMulOf sort R.ι i p :=
  ResolvedChargedData.ExtendedReaders.emb_mul (X := X.toResolved) i p

theorem emb_slot (g : X.base.Perms) (a b : Fin X.base.rdim) :
    X.L.complexEmbedding (X.base.slotAction g a b) = X.αB g a b :=
  ResolvedChargedData.ExtendedReaders.emb_slot (X := X.toResolved) g a b

theorem emb_mulMap (i : Fin X.base.rdim) (p : Fin X.base.rdim × Fin X.base.rdim) :
    X.L.complexEmbedding (X.complexData.mul.map X.f i p) = F.compMulOf sort R.ι i p :=
  ResolvedChargedData.ExtendedReaders.emb_mulMap (X := X.toResolved) i p

/-- The number of coordinates of a pair word. -/
abbrev dimP (j : Fin 2) : ℕ := ResolvedChargedData.ExtendedReaders.dimP (X := X.toResolved) j

/-- The coordinates of a fused letter as those of its pair word. -/
abbrev cd (j : Fin 2) : Fin (dimP (X := X) j) ≃ WordIdx X.base.letterDim (X.pairOf j) :=
  ResolvedChargedData.ExtendedReaders.cd (X := X.toResolved) j

/-- The coordinates of an opened fused letter as those of the opened pair word. -/
abbrev cd2 (j : Fin 2) :
    Fin X.base.rdim × Fin (dimP (X := X) j) ≃ Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j) :=
  ResolvedChargedData.ExtendedReaders.cd2 (X := X.toResolved) j

/-- The reader of a fused letter in the record field. -/
abbrev rL (j : Fin 2) (i : Fin (X.base.slots (E.srt j))) :
    Matrix (Fin X.base.rdim × Fin (dimP (X := X) j)) (Fin X.base.rdim × Fin (dimP (X := X) j)) X.L.K :=
  E.toResolved.rL j i

theorem map_rL (j : Fin 2) (i : Fin (X.base.slots (E.srt j))) :
    (E.rL j i).map X.L.complexEmbedding =
      (X.pairActionReader E.srt E.Jproj j i).submatrix (cd2 (X := X) j) (cd2 (X := X) j) :=
  E.toResolved.map_rL j i

theorem map_slotAction_kron (j : Fin 2) (g : X.base.Perms) :
    ((X.base.slotAction g ⊗ₖ (1 : Matrix (Fin (dimP (X := X) j)) (Fin (dimP (X := X) j)) X.L.K)).map
        X.L.complexEmbedding) =
      (X.αB g ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j))
        (WordIdx X.base.letterDim (X.pairOf j)) ℂ)).submatrix (cd2 (X := X) j) (cd2 (X := X) j) :=
  ResolvedChargedData.ExtendedReaders.map_slotAction_kron (X := X.toResolved) j g

theorem rL_left (j : Fin 2) (i : Fin (X.base.slots (E.srt j))) (p : Fin X.base.rdim × Fin (dimP (X := X) j))
    (a₀ b₀ : Fin X.base.rdim) (y : Fin (dimP (X := X) j)) :
    ∑ t, E.rL j i p (t, y) * X.base.mul t (a₀, b₀) =
      ∑ s, ∑ y₁, X.base.mul p.1 (a₀, s) * (if y₁ = p.2 then 1 else 0) * E.rL j i (s, y₁) (b₀, y) :=
  E.toResolved.rL_left j i p a₀ b₀ y

theorem rL_herm (j : Fin 2) (i : Fin (X.base.slots (E.srt j))) : X.base.adj (E.rL j i) = E.rL j i :=
  E.toResolved.rL_herm j i

theorem rL_orth (j : Fin 2) (i i' : Fin (X.base.slots (E.srt j))) :
    E.rL j i * E.rL j i' = if i = i' then E.rL j i else 0 :=
  E.toResolved.rL_orth j i i'

theorem rL_sum (j : Fin 2) : ∑ i, E.rL j i = 1 := E.toResolved.rL_sum j

theorem rL_slotAction (j : Fin 2) (i : Fin (X.base.slots (E.srt j))) (g : X.base.Perms) :
    (X.base.slotAction g ⊗ₖ (1 : Matrix (Fin (dimP (X := X) j)) (Fin (dimP (X := X) j)) X.L.K)) * E.rL j i =
      E.rL j (g (E.srt j) i) *
        (X.base.slotAction g ⊗ₖ (1 : Matrix (Fin (dimP (X := X) j)) (Fin (dimP (X := X) j)) X.L.K)) :=
  E.toResolved.rL_slotAction j i g

/-- **The reader clauses of the fused letters** (Lemmas 15.17 and 13.19). -/
theorem readerLaws : ((X.pairGrouping E.srt E.readerL).fuseData).ReaderLaws := E.toResolved.readerLaws

end ExtendedReaders

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
