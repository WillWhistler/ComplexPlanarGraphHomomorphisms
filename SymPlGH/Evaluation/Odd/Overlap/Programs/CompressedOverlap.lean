module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Factorization
public import SymPlGH.Evaluation.Odd.Overlap.Programs.CornerTransport
public import SymPlGH.Evaluation.Odd.Overlap.Programs.KoszulLists

/-!
# Block products compressed to corner sites

See Lemma 12.7.

For corner data `V_c` and a choice of a corner `c_i` over every position of a word, the compressed
product `(⊗ V_{c_i}^*) a` is the product of the compressed block spinors `χ = (⊗ V^*) ψ`
(`compressed_productValue`), and the overlap of two compressed products is `b^* (⊗ r_{c_i}) a` with
`r_c = V_c V_c^*` (`compressed_overlap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Compress

open Corner Factor
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S S' : SiteAlphabet} (D : CornerData L S S')
  (conj : L.K →+* L.K)

/-- The columns of a corner embedding, on natural-number indices (zero off range). -/
def Vn (c : Fin S'.types) (s a : ℕ) : L.K :=
  if h : s < S.spin (D.base c) ∧ a < S'.spin c then D.V c ⟨s, h.1⟩ ⟨a, h.2⟩ else 0

/-- The compressed block spinor `χ = (⊗_j V_{ζ_j}^*) ψ_k`, on index lists. -/
def chi (spinors : SpinorList L S) (k : Fin spinors.size)
    (ζ : Fin (spinors.sites k).length → Fin S'.types) (ℓ' : List ℕ) : L.K :=
  ∑ ℓ ∈ validLists (spinors.sites k),
    (∏ j : Fin (spinors.sites k).length,
      conj (Vn D (ζ j) (ℓ.getD j 0) (ℓ'.getD j 0))) * spinors.coeff k ℓ

/-- The kernel `∏_i conj V_{c_i}(x_i, y_i)` of the compression. -/
def kernel {word : List (Fin S.types)} {word' : List (Fin S'.types)} (cz : ℕ → Fin S'.types)
    (y : Assignment word') (x : Assignment word) : L.K :=
  ∏ i : Fin word.length, conj (Vn D (cz i) (letterAt x i) (letterAt y i))

/-- The product of the compressed block spinors, read at an assignment of the corner word. -/
def compressedProduct (spinors : SpinorList L S) {word' : List (Fin S'.types)}
    (cz : ℕ → Fin S'.types) (bl : List (Block spinors.size)) (y : Assignment word') : L.K :=
  signOf L (koszulExponent y (positions bl)) *
    (bl.map fun β => chi D conj spinors β.1 (fun j => cz (β.2.getD j 0)) (β.2.map (letterAt y))).prod

/-- A product over a mapped list is a product over its positions. -/
theorem list_prod_map_eq_range {K : Type} [CommMonoid K] (l : List ℕ) (f : ℕ → K) :
    (l.map f).prod = ∏ j ∈ Finset.range l.length, f (l.getD j 0) := by
  rw [← Fin.prod_univ_fun_getElem, ← Fin.prod_univ_eq_prod_range (fun j => f (l.getD j 0))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem _ _ j.isLt]

/-- The product over the positions of a word regroups over the blocks of a cover. -/
theorem prod_positions {K : Type} [CommMonoid K] (spinors : SpinorList L S) {word : List (Fin S.types)}
    (bl : List (Block spinors.size)) (cover : BlocksCover spinors word bl) (f : ℕ → K) :
    ∏ i : Fin word.length, f i = (bl.map fun β => (β.2.map f).prod).prod := by
  rw [Fin.prod_univ_eq_prod_range f]
  have hperm : (positions bl).Perm (List.range word.length) := by
    rw [List.perm_ext_iff_of_nodup cover.1.1 List.nodup_range]
    intro p
    rw [cover.2 p, List.mem_range]
  calc ∏ i ∈ Finset.range word.length, f i = ((List.range word.length).map f).prod := by
        rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
    _ = ((positions bl).map f).prod := (hperm.map f).prod_eq.symm
    _ = (bl.map fun β => (β.2.map f).prod).prod := by
        unfold positions
        rw [List.map_flatMap]
        clear hperm cover
        induction bl with
        | nil => rfl
        | cons β bl ih => simp [List.flatMap_cons, List.prod_append, ih]

variable {D conj}

/-- Where the kernel is nonzero the parities of the two assignments agree. -/
theorem parityAt_eq_of_kernel (laws : CornerLaws D conj) {word : List (Fin S.types)}
    {word' : List (Fin S'.types)} (cz : ℕ → Fin S'.types) (hlen : word'.length = word.length)
    (hcz : ∀ (p : ℕ) (hp : p < word.length), word'[p]'(hlen ▸ hp) = cz p ∧ D.base (cz p) = word[p])
    (y : Assignment word') (x : Assignment word) (hK : kernel D conj cz y x ≠ 0) (p : ℕ) :
    parityAt x p = parityAt y p := by
  by_cases hp : p < word.length
  · have hfac : Vn D (cz p) (letterAt x p) (letterAt y p) ≠ 0 := by
      intro z
      apply hK
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨p, hp⟩) (by simp [z])
    unfold Vn at hfac
    split_ifs at hfac with hin
    swap
    · exact absurd rfl hfac
    obtain ⟨e1, e2⟩ := hcz p hp
    have hp' : p < word'.length := hlen ▸ hp
    have := laws.homog (cz p) _ _ hfac
    simp only [parityAt, hp, hp', ↓reduceDIte]
    simp only [letterAt, hp, hp', ↓reduceDIte] at this
    rw [← e2, e1]
    exact this
  · have hp' : ¬ p < word'.length := by omega
    simp [parityAt, hp, hp']

/-- **The compressed product is the compression of the product**:
`(⊗ V^*) a = ∏_β χ_β` at every assignment of the corner word. -/
theorem compressedProduct_eq (laws : CornerLaws D conj) (spinors : SpinorList L S)
    {word : List (Fin S.types)} {word' : List (Fin S'.types)} (bl : List (Block spinors.size))
    (cover : BlocksCover spinors word bl) (cz : ℕ → Fin S'.types) (hlen : word'.length = word.length)
    (hcz : ∀ (p : ℕ) (hp : p < word.length), word'[p]'(hlen ▸ hp) = cz p ∧ D.base (cz p) = word[p])
    (y : Assignment word') :
    compressedProduct D conj spinors cz bl y =
      ∑ x : Assignment word, kernel D conj cz y x * productValue spinors bl x := by
  have step1 : ∀ x : Assignment word, kernel D conj cz y x * productValue spinors bl x =
      signOf L (koszulExponent y (positions bl)) * (kernel D conj cz y x *
        (bl.map fun β => spinors.coeff β.1 (β.2.map (letterAt x))).prod) := by
    intro x
    by_cases hK : kernel D conj cz y x = 0
    · simp [hK]
    · have hpar : parityAt x = parityAt y := funext (parityAt_eq_of_kernel laws cz hlen hcz y x hK)
      unfold productValue
      rw [koszulExponent_eq_kz, koszulExponent_eq_kz, hpar]
      ring
  simp only [step1, ← Finset.mul_sum]
  unfold compressedProduct
  congr 1
  have step2 : ∀ x : Assignment word, kernel D conj cz y x *
      (bl.map fun β => spinors.coeff β.1 (β.2.map (letterAt x))).prod =
      (bl.map fun β => (∏ j : Fin (spinors.sites β.1).length,
        conj (Vn D (cz (β.2.getD j 0)) ((β.2.map (letterAt x)).getD j 0)
          ((β.2.map (letterAt y)).getD j 0))) * spinors.coeff β.1 (β.2.map (letterAt x))).prod := by
    intro x
    unfold kernel
    rw [prod_positions spinors bl cover (fun p => conj (Vn D (cz p) (letterAt x p) (letterAt y p))),
      ← List.prod_map_mul]
    congr 1
    refine List.map_congr_left fun β hβ => ?_
    congr 1
    rw [list_prod_map_eq_range]
    have hlenβ : β.2.length = (spinors.sites β.1).length := by
      simpa using congrArg List.length (cover.1.2 β hβ)
    rw [hlenβ, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj' : j.val < β.2.length := by rw [hlenβ]; exact j.isLt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj',
      Option.map_some, Option.getD_some]
  simp only [step2]
  rw [Factor.sum_prod_blocks spinors bl cover
    (fun β ℓ => (∏ j : Fin (spinors.sites β.1).length,
      conj (Vn D (cz (β.2.getD j 0)) (ℓ.getD j 0) ((β.2.map (letterAt y)).getD j 0))) *
        spinors.coeff β.1 ℓ)]
  rfl

/-- The matrix entries of `⊗ r_{c_i}` with `r_c = V_c V_c^*`. -/
def projEntry {word : List (Fin S.types)} (cz : ℕ → Fin S'.types) (x x' : Assignment word) : L.K :=
  ∏ i : Fin word.length, ∑ a ∈ Finset.range (S'.spin (cz i)),
    Vn D (cz i) (letterAt x i) a * conj (Vn D (cz i) (letterAt x' i) a)

/-- The corner kernels contract to the identity on assignments, under the corner laws. -/
theorem sum_kernel (laws : CornerLaws D conj) {word : List (Fin S.types)} {word' : List (Fin S'.types)}
    (cz : ℕ → Fin S'.types) (hlen : word'.length = word.length)
    (hcz : ∀ (p : ℕ) (hp : p < word.length), word'[p]'(hlen ▸ hp) = cz p ∧ D.base (cz p) = word[p])
    (x x' : Assignment word) :
    ∑ y : Assignment word', conj (kernel D conj cz y x) * kernel D conj cz y x' =
      projEntry (D := D) (conj := conj) cz x x' := by
  unfold kernel projEntry
  simp only [map_prod, laws.involutive, ← Finset.prod_mul_distrib]
  set F : ℕ → ℕ → L.K := fun i a =>
    Vn D (cz i) (letterAt x i) a * conj (Vn D (cz i) (letterAt x' i) a) with hF
  have hy : ∀ y : Assignment word', (∏ i : Fin word.length,
      Vn D (cz i) (letterAt x i) (letterAt y i) * conj (Vn D (cz i) (letterAt x' i) (letterAt y i))) =
      ∏ i : Fin word'.length, F i (y i).val := by
    intro y
    refine Fintype.prod_equiv (finCongr hlen.symm) _ _ (fun i => ?_)
    have hi : i.val < word'.length := by rw [hlen]; exact i.isLt
    simp only [hF, letterAt, hi, ↓reduceDIte]
    rfl
  simp only [hy]
  rw [← Fintype.prod_sum (fun (i : Fin word'.length) (a : Fin (S'.spin word'[i])) => F i a.val)]
  refine Fintype.prod_equiv (finCongr hlen) _ _ (fun i => ?_)
  simp only [finCongr_apply, Fin.val_cast]
  have hi : i.val < word.length := by rw [← hlen]; exact i.isLt
  obtain ⟨e1, -⟩ := hcz i hi
  rw [← Fin.sum_univ_eq_sum_range (fun a => F i a) (S'.spin (cz i))]
  have e : S'.spin word'[i.val] = S'.spin (cz i) := by rw [e1]
  exact Fintype.sum_equiv (finCongr e) _ _ (fun a => rfl)

/-- **The overlap of the compressed products is `b^* (⊗ r_{c_i}) a`.** -/
theorem compressed_overlap (laws : CornerLaws D conj) (spinors : SpinorList L S)
    {word : List (Fin S.types)} {word' : List (Fin S'.types)} (ket bra : List (Block spinors.size))
    (coverK : BlocksCover spinors word ket) (coverB : BlocksCover spinors word bra)
    (cz : ℕ → Fin S'.types) (hlen : word'.length = word.length)
    (hcz : ∀ (p : ℕ) (hp : p < word.length), word'[p]'(hlen ▸ hp) = cz p ∧ D.base (cz p) = word[p]) :
    ∑ y : Assignment word', conj (compressedProduct D conj spinors cz bra y) *
        compressedProduct D conj spinors cz ket y =
      ∑ x : Assignment word, ∑ x' : Assignment word,
        conj (productValue spinors bra x) * projEntry (D := D) (conj := conj) cz x x' * productValue spinors ket x' := by
  simp only [compressedProduct_eq laws spinors _ coverK cz hlen hcz,
    compressedProduct_eq laws spinors _ coverB cz hlen hcz, map_sum, map_mul, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [← sum_kernel laws cz hlen hcz x x', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

end Compress

end SymPlGH.Evaluation.Odd.Overlap
