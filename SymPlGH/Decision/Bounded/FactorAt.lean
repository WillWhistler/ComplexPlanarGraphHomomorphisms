module

public import SymPlGH.Decision.Bounded.Factor
public import SymPlGH.Decision.Spaces.Pair.Duals
public import SymPlGH.Decision.Bounded.States
public import SymPlGH.Decision.Bounded.Interval

/-!
# The maps `b` at a given stable length (Theorem 43.9)

Theorem 43.9, at a length `m` where the spans `J_{ij}` of the endomorphisms of
`R̄_i R_j` factoring through symmetric words agree at `m` and `G` (the first equality of Lemma 43.8, found by
`exists_stable_interval`): finitely many maps `b` on words of length at most `m` make the spaces `H` all maps at
`|U| + |V| ≤ G` for every symmetry that is all maps at total length `G + m` (`exists_remainderMaps_at`), and
at most `dim End(R̄_i R_j)` maps suffice for each pair (`exists_remainderMaps_at_card`). The
words `dualD V` of the pair criterion have the length of `V` (`wlen_dualD`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile.Bal

universe u v

/-- Dualizing a word over `Bool` keeps its length. -/
theorem wlen_dualD : ∀ V : Word Bool, wlen (dualD V) = wlen V
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by simp only [dualD, wlen, wlen_dualD X, wlen_dualD Y]; omega

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Endomorphisms factoring through words of length at most `m` factor through right-nested words. -/
theorem throughSpan_le_canon (X : C) (m : ℕ) :
    throughSpan (real D) (fun w => wlen w ≤ m) X ≤
      throughSpan (real D) (fun w => ∃ l : List Λ, w = canonL l ∧ l.length ≤ m) X := by
  refine Submodule.span_le.2 ?_
  rintro f ⟨⟨w, hw⟩, h, g, rfl⟩
  refine Submodule.subset_span ⟨⟨canonL (wlistL w), wlistL w, rfl, (length_wlistL w).trans_le hw⟩,
    h ≫ (normI D w).hom, (normI D w).inv ≫ g, ?_⟩
  simp

/-- **The maps `b` at a stable length** (Theorem 43.9), at most `dim End(R̄_i R_j)` of them for
each pair, on right-nested words. -/
theorem exists_remainderMaps_at_card (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (dR : Option κ → C)
    (pairR : ∀ i, ExactPairing (dR i) (rem R i)) (dw : Word Λ → Word Λ)
    (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V)) (hdw : ∀ V, wlen (dw V) = wlen V)
    {m G : ℕ}
    (hst : ∀ i j, throughSpan (real D) (fun w => wlen w ≤ G) (dR i ⊗ rem R j) ≤
      throughSpan (real D) (fun w => wlen w ≤ m) (dR i ⊗ rem R j)) :
    ∃ bs : RemainderMaps κ Λ R D, (∀ i j, Finite (bs.idx i j)) ∧
      (∀ i j, Nat.card (bs.idx i j) ≤ Module.finrank ℂ (dR i ⊗ rem R j ⟶ dR i ⊗ rem R j)) ∧
      (∀ i j (x : bs.idx i j), ∃ l : List Λ, bs.word x = canonL l ∧ l.length ≤ m) ∧
      (∀ i j (x : bs.idx i j), wlen (bs.word x) ≤ m) ∧
      ∀ 𝒮 : SymmetricSpaces D d,
        (∀ U' V' : Word Λ, wlen U' + wlen V' ≤ G + m → 𝒮.S U' V' = ⊤) →
        ∀ i U j V, wlen U + wlen V ≤ G → H 𝒮 bs i U j V = ⊤ := by
  classical
  have fac := fun (i j : Option κ) =>
    haveI := fin (dR i ⊗ rem R j) (dR i ⊗ rem R j)
    exists_factorization_of_le_card (d := d.toComplexDagger) rows (dR i ⊗ rem R j) (real D)
      (fun w => ∃ l : List Λ, w = canonL l ∧ l.length ≤ m) (fun w => wlen w ≤ G)
      ((hst i j).trans (throughSpan_le_canon _ m))
  choose N k h g hN hP hfac using fac
  have hP' : ∀ i j l, wlen (k i j l) ≤ m := fun i j l => by
    obtain ⟨l', e, hl'⟩ := hP i j l
    rw [e, wlen_canonL]; exact hl'
  let bs : RemainderMaps κ Λ R D :=
    { idx := fun i j => Fin (N i j)
      word := fun {i j} l => k i j l
      map := fun {i j} l =>
        letI := pairR i
        (tensorLeftHomEquiv (real D (k i j l)) (dR i) (rem R i) (rem R j)).symm (g i j l) }
  refine ⟨bs, fun i j => inferInstanceAs (Finite (Fin (N i j))),
    fun i j => (Nat.card_eq_fintype_card.trans (Fintype.card_fin _)).trans_le (hN i j), fun i j l => hP i j l, fun i j l => hP' i j l, ?_⟩
  intro 𝒮 h𝒮 i U j V hUV
  refine eq_top_iff.mpr fun f _ => ?_
  let _ := pairR i
  let _ := pairW V
  set f₁ := (tensorRightHomEquiv (rem R i ⊗ real D U) (real D (dw V)) (real D V) (rem R j)).symm f
  set f₂ : rem R i ⊗ real D (.tensor U (dw V)) ⟶ rem R j := (α_ _ _ _).inv ≫ f₁
  set f₃ := tensorLeftHomEquiv (real D (.tensor U (dw V))) (dR i) (rem R i) (rem R j) f₂
  have hw : wlen (Word.tensor U (dw V)) ≤ G := by simp only [wlen, hdw]; exact hUV
  have e1 : f = tensorRightHomEquiv _ _ _ _ f₁ := (Equiv.apply_symm_apply _ f).symm
  have e2 : f₁ = (α_ _ _ _).hom ≫ f₂ := by simp [f₂]
  have e3 : f₂ = ∑ l, rem R i ◁ (f₃ ≫ h i j l) ≫ bs.map l := by
    have e3a : f₂ = (tensorLeftHomEquiv (real D (.tensor U (dw V))) (dR i) (rem R i)
        (rem R j)).symm (∑ l, (f₃ ≫ h i j l) ≫ g i j l) := by
      rw [← hfac i j _ hw f₃]; exact (Equiv.symm_apply_apply _ _).symm
    rw [e3a, tensorLeftHomEquiv_symm_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [tensorLeftHomEquiv_symm_naturality]
  rw [e1, e2, e3, Preadditive.comp_sum, tensorRightHomEquiv_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [unbend_term]
  refine term_mem (𝒮 := 𝒮) (bs := bs) l ?_
  have hlen : wlen U + wlen (Word.tensor (bs.word l) V) ≤ G + m := by
    have h1 : wlen (k i j l) ≤ m := hP' i j l
    show wlen U + (wlen (k i j l) + wlen V) ≤ G + m
    omega
  rw [h𝒮 _ _ hlen]
  exact Submodule.mem_top

end SymPlGH.Decision.Bounded
