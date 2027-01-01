module

public import SymPlGH.Evaluation.Odd.Record.LegsX.ExtendedReaders

/-!
# The reader of a reader system as one action reader (Lemma 15.17)

Lemma 15.17 (the opened reader of a slot is `Θ_i = ∑ₓ R(h_(i,x)) ⊗ ρ_x`; a piece is read on a
tuple of slots, its reader the product of the readers of its legs).

The reader of an extended reader family at a reader `i` of a reader system is the product along the legs `t` of the
opened readers `∑_λ R(img t (leg t) λ) ⊗ act t λ` (`ResolvedChargedData.legPairReader`). Since
`R(a) R(b) = R(b a)` for the product of the reference, this product is again an action reader: its coordinates are the
tuples of coordinates of the legs (`finProdT`, the type of the leg itself at one leg), the image of a tuple is the
product in `R` of the images of its entries, from the last leg to the first (`finProdImg`, the unit at no leg), and
its action is the product of the actions in the order of the legs (`finProdAct`)
(`ResolvedChargedData.ExtendedReaders.legPairReader_eq_action`). At one leg all three are those of the leg, by
definition. The images computed in a field are carried by a ring map (`finProdImg_map`), so images of the legs in the
field of the record give images of the tuples in that field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Record.Legs SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open scoped Kronecker

/-- **The product of a finite family of types** in the order of `Fin n`; at `n = 1` the type itself. -/
def finProdT : (n : ℕ) → (Fin n → Type) → Type
  | 0, _ => Unit
  | 1, Λ => Λ ⟨0, Nat.zero_lt_one⟩
  | n + 2, Λ => Λ ⟨0, Nat.zero_lt_succ _⟩ × finProdT (n + 1) fun t => Λ t.succ

/-- The product of finite types is finite; at `n = 1` the instance of the type. -/
@[instance_reducible] def finProdTFintype : (n : ℕ) → (Λ : Fin n → Type) → (∀ t, Fintype (Λ t)) → Fintype (finProdT n Λ)
  | 0, _, _ => inferInstanceAs (Fintype Unit)
  | 1, _, h => h ⟨0, Nat.zero_lt_one⟩
  | n + 2, Λ, h => @instFintypeProd _ _ (h ⟨0, Nat.zero_lt_succ _⟩) (finProdTFintype (n + 1) (fun t => Λ t.succ)
      fun t => h t.succ)

instance finProdT.instFintype (n : ℕ) (Λ : Fin n → Type) [h : ∀ t, Fintype (Λ t)] : Fintype (finProdT n Λ) :=
  finProdTFintype n Λ h

/-- The product of types with decidable equality has decidable equality. -/
@[instance_reducible] def finProdTDecEq :
    (n : ℕ) → (Λ : Fin n → Type) → (∀ t, DecidableEq (Λ t)) → DecidableEq (finProdT n Λ)
  | 0, _, _ => inferInstanceAs (DecidableEq Unit)
  | 1, _, h => h ⟨0, Nat.zero_lt_one⟩
  | n + 2, Λ, h => @instDecidableEqProd _ _ (h ⟨0, Nat.zero_lt_succ _⟩) (finProdTDecEq (n + 1) (fun t => Λ t.succ)
      fun t => h t.succ)

instance finProdT.instDecidableEq (n : ℕ) (Λ : Fin n → Type) [h : ∀ t, DecidableEq (Λ t)] :
    DecidableEq (finProdT n Λ) :=
  finProdTDecEq n Λ h

section Images

variable {𝕜 : Type} [Semiring 𝕜] {G : Type} [Fintype G]

/-- The product `b a` of two elements of the algebra with product `m`. -/
def mulB (m : Matrix G (G × G) 𝕜) (b a : G → 𝕜) : G → 𝕜 :=
  fun t => ∑ u, ∑ s, m t (u, s) * b u * a s

/-- **The image of a tuple of coordinates**: the product of the images of its entries, the last leg first; the unit
`u` at no leg; at one leg the image of the leg. -/
def finProdImg (m : Matrix G (G × G) 𝕜) (u : G → 𝕜) :
    (n : ℕ) → (Λ : Fin n → Type) → (∀ t, Λ t → G → 𝕜) → finProdT n Λ → G → 𝕜
  | 0, _, _ => fun _ => u
  | 1, _, h => h ⟨0, Nat.zero_lt_one⟩
  | n + 2, Λ, h => fun x =>
      mulB m (finProdImg m u (n + 1) (fun t => Λ t.succ) (fun t => h t.succ) x.2) (h ⟨0, Nat.zero_lt_succ _⟩ x.1)

/-- A ring map carries the images of the tuples to the images of the tuples of the mapped images. -/
theorem finProdImg_map {𝕜' : Type} [Semiring 𝕜'] (φ : 𝕜 →+* 𝕜') (m : Matrix G (G × G) 𝕜) (u : G → 𝕜) :
    ∀ (n : ℕ) (Λ : Fin n → Type) (h : ∀ t, Λ t → G → 𝕜) (x : finProdT n Λ) (r : G),
      φ (finProdImg m u n Λ h x r) =
        finProdImg (m.map φ) (fun r => φ (u r)) n Λ (fun t y r => φ (h t y r)) x r
  | 0, _, _, _, _ => rfl
  | 1, _, _, _, _ => rfl
  | n + 2, Λ, h, x, r => by
    show φ (∑ u', ∑ s, m r (u', s) * finProdImg m u (n + 1) (fun t => Λ t.succ) (fun t => h t.succ) x.2 u' *
        h ⟨0, Nat.zero_lt_succ _⟩ x.1 s) =
      ∑ u', ∑ s, φ (m r (u', s)) * finProdImg (m.map φ) (fun r => φ (u r)) (n + 1) (fun t => Λ t.succ)
        (fun t y r => φ (h t.succ y r)) x.2 u' * φ (h ⟨0, Nat.zero_lt_succ _⟩ x.1 s)
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun s _ => ?_
    rw [finProdImg_map φ m u (n + 1) (fun t => Λ t.succ) (fun t => h t.succ) x.2 u']

end Images

/-- **The action of a tuple of coordinates**: the product of the actions of its entries in the order of the legs;
one at no leg; at one leg the action of the leg. -/
def finProdAct {Y : Type} [Fintype Y] [DecidableEq Y] :
    (n : ℕ) → (Λ : Fin n → Type) → (∀ t, Λ t → Matrix Y Y ℂ) → finProdT n Λ → Matrix Y Y ℂ
  | 0, _, _ => fun _ => 1
  | 1, _, ρ => ρ ⟨0, Nat.zero_lt_one⟩
  | n + 2, Λ, ρ => fun x =>
      ρ ⟨0, Nat.zero_lt_succ _⟩ x.1 * finProdAct (n + 1) (fun t => Λ t.succ) (fun t => ρ t.succ) x.2

section Readers

variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- `R(a) R(b) = R(b a)` for an associative product. -/
theorem rightMulM_mul_rightMulM (m : Matrix G (G × G) ℂ)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d)) (a b : G → ℂ) :
    rightMulM m a * rightMulM m b = rightMulM m (mulB m b a) := by
  ext k' k
  simp only [Matrix.mul_apply, rightMulM, Matrix.of_apply, mulB]
  have swap3 : ∀ F : G → G → G → ℂ, ∑ x, ∑ s, ∑ u, F x s u = ∑ s, ∑ u, ∑ x, F x s u := fun F =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  have perm3 : ∀ F : G → G → G → ℂ, ∑ s, ∑ u, ∑ t, F s u t = ∑ t, ∑ u, ∑ s, F s u t := fun F =>
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))
  calc ∑ x, (∑ s, m k' (x, s) * a s) * ∑ u, m x (k, u) * b u
        = ∑ x, ∑ s, ∑ u, m k' (x, s) * a s * (m x (k, u) * b u) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_mul_sum _ _ _ _
    _ = ∑ s, ∑ u, ∑ x, m k' (x, s) * a s * (m x (k, u) * b u) := swap3 _
    _ = ∑ s, ∑ u, (∑ x, m k' (x, s) * m x (k, u)) * (b u * a s) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s, ∑ u, (∑ t, m k' (k, t) * m t (u, s)) * (b u * a s) := by
          simp only [hm]
    _ = ∑ s, ∑ u, ∑ t, m k' (k, t) * (m t (u, s) * b u * a s) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, ∑ u, ∑ s, m k' (k, t) * (m t (u, s) * b u * a s) := perm3 _
    _ = ∑ t, m k' (k, t) * ∑ u, ∑ s, m t (u, s) * b u * a s :=
          Finset.sum_congr rfl fun _ _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]

/-- **A product of action readers is an action reader** (Lemma 15.17): the product along the legs of the readers
`∑_λ R(h t λ) ⊗ ρ t λ` is the reader of the tuples of coordinates, with the products of the images and of the
actions. -/
theorem finProdM_actionReader (m : Matrix G (G × G) ℂ)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d)) (u : G → ℂ)
    (hu : ∀ i a, ∑ b, u b * m i (a, b) = if i = a then 1 else 0) :
    ∀ (n : ℕ) (Λ : Fin n → Type) [∀ t, Fintype (Λ t)] (h : ∀ t, Λ t → G → ℂ) (ρ : ∀ t, Λ t → Matrix Y Y ℂ),
      finProdM n (fun t => actionReader m (h t) (ρ t)) = actionReader m (finProdImg m u n Λ h) (finProdAct n Λ ρ)
  | 0, _, _, _, _ => by
    show (1 : Matrix (G × Y) (G × Y) ℂ) = ∑ _x : Unit, rightMulM m u ⊗ₖ (1 : Matrix Y Y ℂ)
    rw [Fintype.sum_unique, Structure.rightMulM_unit m u fun i a =>
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (hu i a), Matrix.one_kronecker_one]
  | 1, _, _, _, _ => rfl
  | n + 2, Λ, _, h, ρ => by
    have ih := finProdM_actionReader m hm u hu (n + 1) (fun t => Λ t.succ) (fun t => h t.succ) (fun t => ρ t.succ)
    show actionReader m (h ⟨0, Nat.zero_lt_succ _⟩) (ρ ⟨0, Nat.zero_lt_succ _⟩) *
        finProdM (n + 1) (fun t => actionReader m (h t.succ) (ρ t.succ)) = _
    rw [ih]
    show (∑ x, rightMulM m (h ⟨0, Nat.zero_lt_succ _⟩ x) ⊗ₖ ρ ⟨0, Nat.zero_lt_succ _⟩ x) *
        (∑ y, rightMulM m (finProdImg m u (n + 1) (fun t => Λ t.succ) (fun t => h t.succ) y) ⊗ₖ
          finProdAct (n + 1) (fun t => Λ t.succ) (fun t => ρ t.succ) y) =
      ∑ p : Λ ⟨0, Nat.zero_lt_succ _⟩ × finProdT (n + 1) (fun t => Λ t.succ),
        rightMulM m (mulB m (finProdImg m u (n + 1) (fun t => Λ t.succ) (fun t => h t.succ) p.2)
          (h ⟨0, Nat.zero_lt_succ _⟩ p.1)) ⊗ₖ
        (ρ ⟨0, Nat.zero_lt_succ _⟩ p.1 * finProdAct (n + 1) (fun t => Λ t.succ) (fun t => ρ t.succ) p.2)
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← Matrix.mul_kronecker_mul, rightMulM_mul_rightMulM m hm]

end Readers

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P}

namespace ResolvedChargedData

variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period Fr Lt letterSort lrd}

namespace ExtendedReaders

variable (E : X.ExtendedReaders)

/-- **The coordinates of the reader of a fused letter**: the tuples of coordinates of the legs of its reader system;
at one leg the coordinates of the leg. -/
abbrev legΛ (j : Fin 2) : Type := finProdT (E.rs j).w.length (E.Λ j)

/-- **The image of a tuple of coordinates at a reader**: the product in `R` of the images of the coordinates of the
legs at the slots of the legs of the reader. -/
abbrev legImg (j : Fin 2) (i : Fin (E.rs j).n) : E.legΛ j → Fin X.base.rdim → ℂ :=
  finProdImg X.mB Fr.unit (E.rs j).w.length (E.Λ j) fun t => E.img j t ((E.rs j).legs i t)

/-- **The action of a tuple of coordinates** on the pair word: the product of the actions of the legs. -/
abbrev legAct (j : Fin 2) :
    E.legΛ j → Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ :=
  finProdAct (E.rs j).w.length (E.Λ j) (E.act j)

/-- **The reader of a reader system is an action reader** (Lemma 15.17): the reader at `i` is
`∑_λ R(legImg i λ) ⊗ legAct λ` over the tuples `λ` of coordinates of the legs. -/
theorem legPairReader_eq_action (j : Fin 2) (i : Fin (E.rs j).n) :
    X.legPairReader E.srt E.rs E.img E.act j i = actionReader X.mB (E.legImg j i) (E.legAct j) :=
  finProdM_actionReader X.mB X.mB_assoc Fr.unit Fr.mul_unit _ (E.Λ j) _ (E.act j)

/-- The reader of a fused letter in the record field read as the action reader of the tuples of coordinates. -/
theorem map_rL_action (j : Fin 2) (i : Fin (E.rs j).n) :
    (E.rL j i).map X.L.complexEmbedding =
      (actionReader X.mB (E.legImg j i) (E.legAct j)).submatrix (cd2 (X := X) j) (cd2 (X := X) j) := by
  rw [E.map_rL, E.legPairReader_eq_action]

/-- The product of the reference in the record field maps to the product in `ℂ`. -/
theorem map_baseMul : X.base.mul.map X.L.complexEmbedding = X.mB := by
  ext i p
  exact emb_mul (X := X) i p

/-- The unit of the reference in the record field maps to the unit in `ℂ`. -/
theorem emb_baseUnit (r : Fin X.base.rdim) : X.L.complexEmbedding (X.base.unit r) = Fr.unit r :=
  X.hf _ (X.complexData.unit_mem r)

/-- **The images of the tuples in the field of the record**: from lifts `w` of the images of the legs, the product of
the lifts in the field of the record lifts the image of a tuple. -/
abbrev legImgK (j : Fin 2) (i : Fin (E.rs j).n)
    (w : ∀ t, Fin (X.base.slots ((E.rs j).w.get t)) → E.Λ j t → Fin X.base.rdim → X.L.K) :
    E.legΛ j → Fin X.base.rdim → X.L.K :=
  finProdImg X.base.mul X.base.unit (E.rs j).w.length (E.Λ j) fun t => w t ((E.rs j).legs i t)

theorem emb_legImgK (j : Fin 2) (i : Fin (E.rs j).n)
    (w : ∀ t, Fin (X.base.slots ((E.rs j).w.get t)) → E.Λ j t → Fin X.base.rdim → X.L.K)
    (hw : ∀ t i' x r, X.L.complexEmbedding (w t i' x r) = E.img j t i' x r) (x : E.legΛ j) (r : Fin X.base.rdim) :
    X.L.complexEmbedding (E.legImgK j i w x r) = E.legImg j i x r := by
  have e := finProdImg_map X.L.complexEmbedding X.base.mul X.base.unit (E.rs j).w.length (E.Λ j)
    (fun t => w t ((E.rs j).legs i t)) x r
  refine e.trans ?_
  have hm : X.base.mul.map X.L.complexEmbedding = X.mB := map_baseMul
  have hu : (fun r => X.L.complexEmbedding (X.base.unit r)) = Fr.unit := funext emb_baseUnit
  have hh : (fun t y r => X.L.complexEmbedding (w t ((E.rs j).legs i t) y r)) =
      fun t => E.img j t ((E.rs j).legs i t) := funext fun t => funext fun y => funext fun r => hw t _ y r
  simp only [legImg]
  rw [← hm, ← hu, ← hh]

end ExtendedReaders

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
