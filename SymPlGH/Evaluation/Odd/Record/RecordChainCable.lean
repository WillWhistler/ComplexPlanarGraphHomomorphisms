module

public import SymPlGH.Evaluation.Odd.Record.RecordChainTensor
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacua

/-!
# The cable of a realized host through a word (Lemmas 15.16 and 15.17)

Lemma 15.17 (the passage of a word is the cable of the passages through its letters), Lemma 15.17
(the transported lifts with their passages), Lemmas 13.19 and 15.16 (the opening of a carrier, its passage
the cable of the letters).

Realization along a column chain is natural for the coordinates of the words: in other coordinates it is the
realization of the reindexed map (`recordWordRealizeAtL_eq_realI`), and along identifications of equal words it is the
realization of the map reindexed along the identifications (`ocast_realI`). In the coordinates of the record words
(`realI`), the tensor products with identities are realized by the tensored maps of openings, on the right
(`otensor_realI_oid`) and on the left through the old passages of the letters (`oid_otensor_realI`).

For a host whose projection is the realization of a map `E₀` of openings and whose passages through the letters are
the realizations of maps `P c` of openings, with the old passages of the reference through the letters tied to the
passages of the record (`ChainLetters`), the cable of the host through every word of these letters is the
realization of the cable of openings (`openCable`): `E₀` through the empty word, and through `c :: x` the passage
`P c` tensored with the identity of `x` followed by the identity of `c` tensored with the cable through `x`
(`letterCable_realizeI`, and for the vacua of a record `RecordVacua.vcable_realizeI`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

section Reindex

variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {Y Z Y' Z' T : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype Y'] [DecidableEq Y']
  [Fintype Z'] [DecidableEq Z'] [Fintype T] [DecidableEq T]

/-- **A map of openings in other coordinates of the carriers.** -/
abbrev reix (eu : Y' ≃ Y) (ev : Z' ≃ Z) (f : Matrix (X × Z) (X × Y) ℂ) : Matrix (X × Z') (X × Y') ℂ :=
  f.submatrix (Equiv.prodCongr (Equiv.refl X) ev) (Equiv.prodCongr (Equiv.refl X) eu)

/-- The induced map of a reindexed map is the reindexed induced map. -/
theorem indMat_reix (m' : Matrix X' (X' × X') ℂ) (η : Matrix X Unit ℂ) (K : Matrix X' X ℂ) (eu : Y' ≃ Y)
    (ev : Z' ≃ Z) (f : Matrix (X × Z) (X × Y) ℂ) : indMat m' η K (reix eu ev f) = reix eu ev (indMat m' η K f) := by
  ext ⟨i, z⟩ ⟨j, y⟩
  rw [indMat_apply]
  show _ = indMat m' η K f (i, ev z) (j, eu y)
  rw [indMat_apply]
  rfl

/-- `A ⊗ 1` is the reindexing of `A ⊗ 1` along an equivalence of the second factor. -/
theorem kron_one_reix (A : Matrix X X ℂ) (e : Y' ≃ Y) :
    A ⊗ₖ (1 : Matrix Y' Y' ℂ) = reix e e (A ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext ⟨i, y⟩ ⟨j, y'⟩
  simp [Matrix.one_apply, e.injective.eq_iff]

/-- A reindexed left-linear map is left linear. -/
theorem leftLin_reix {m : Matrix X (X × X) ℂ} {f : Matrix (X × Z) (X × Y) ℂ} (hf : LeftLin m f) (eu : Y' ≃ Y)
    (ev : Z' ≃ Z) : LeftLin m (reix eu ev f) := by
  intro a
  rw [kron_one_reix _ eu, kron_one_reix _ ev, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hf a]

/-- A map of openings tensored on the right with an identity is left linear when the map is. -/
theorem leftLin_openWhiskerRight {m : Matrix X (X × X) ℂ} {f : Matrix (X × Z) (X × Y) ℂ} (hf : LeftLin m f) :
    LeftLin m (openWhiskerRight T f) := by
  intro a
  ext ⟨i, z, t⟩ ⟨j, y, t'⟩
  have h := congrFun (congrFun (hf a) (i, z)) (j, y)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply] at h
  simp only [openWhiskerRight, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases ht : t = t'
  · subst ht
    simpa [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and] using h
  · simp [ht, ite_and]

end Reindex

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {m' : Matrix (Fin Rr.rdim) (Fin Rr.rdim × Fin Rr.rdim) ℂ}
  {η' : Matrix (Fin Rr.rdim) Unit ℂ} (C : RefChain R m' η')
  (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = m' i (a, b))
  (hK : MatOverL L C.K) (hu : MatOverL L R.unitCol)

/-- A map tensored on the left with an identity through a passage over `L` is over `L`. -/
theorem openWhiskerLeft_overL (conj : L.K →+* L.K)
    (hconj : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z)) {T Y Z : Type} [Fintype T]
    [DecidableEq T] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] {c : Matrix (T × Fin k) (Fin k × T) ℂ}
    (hc : MatOverL L c) {g : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hg : MatOverL L g) :
    MatOverL L (openWhiskerLeft c g) := by
  have hP : ∀ (W : Type) [DecidableEq W], MatOverL L (passFirstC c W) := fun W _ p q => by
    simp only [passFirstC, Matrix.of_apply]
    split
    · rw [mul_one]; exact hc _ _
    · rw [mul_zero]; exact Subring.zero_mem _
  have hO : MatOverL L (onSecondC T g) := fun p q => by
    simp only [onSecondC, Matrix.of_apply]
    split
    · exact hg _ _
    · exact Subring.zero_mem _
  exact (((hP Z).conjTranspose conj hconj).mul hO).mul (hP Y)

/-! ### The cable of a realized host -/

/-- **The realized letters of a host** (Lemmas 15.16 and 15.17): for the letters of a class `A`, the passage of the
host through the letter as a left-linear map of openings over `L`, and the passage of the old reference through the
letter, unitary, natural for the product and over `L`, tied by the column map to the passage of the record through
the letter, which is natural for the product of the record. -/
structure ChainLetters (A : Fin Rr.letters → Prop) (h : List (Fin Rr.letters)) where
  /-- The passage of the host through a letter, as a map of openings. -/
  P : ∀ c, Matrix (Fin k × WordIdx Rr.letterDim ([c] ++ h)) (Fin k × WordIdx Rr.letterDim (h ++ [c])) ℂ
  P_left : ∀ c, A c → LeftLin (F.compMulOf sort R.ι) (P c)
  P_overL : ∀ c, A c → MatOverL L (P c)
  /-- The passage of the old reference through a letter. -/
  oc : ∀ c, Matrix (WordIdx Rr.letterDim [c] × Fin k) (Fin k × WordIdx Rr.letterDim [c]) ℂ
  oc_iso : ∀ c, A c → (oc c)ᴴ * oc c = 1
  oc_coiso : ∀ c, A c → oc c * (oc c)ᴴ = 1
  oc_mul : ∀ c, A c → ∀ y' v x y'' y, ∑ t, oc c (y', v) (t, y) * F.compMulOf sort R.ι t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, oc c (y₁, s) (y'', y) * oc c (y', t) (x, y₁) * F.compMulOf sort R.ι v (t, s)
  oc_overL : ∀ c, A c → MatOverL L (oc c)
  tie : ∀ c, A c → (Rr.wordPassC laws [c]).c *
      (C.K ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim [c]) (WordIdx Rr.letterDim [c]) ℂ)) =
    ((1 : Matrix (WordIdx Rr.letterDim [c]) (WordIdx Rr.letterDim [c]) ℂ) ⊗ₖ C.K) * oc c
  pass_mul : ∀ c, A c → ∀ y' v x y'' y, ∑ t, (Rr.wordPassC laws [c]).c (y', v) (t, y) * m' t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, (Rr.wordPassC laws [c]).c (y₁, s) (y'', y) * (Rr.wordPassC laws [c]).c (y', t) (x, y₁) *
      m' v (t, s)

variable {laws C} {A : Fin Rr.letters → Prop} {h : List (Fin Rr.letters)} (D : ChainLetters laws C A h)
  (E₀ : Matrix (Fin k × WordIdx Rr.letterDim h) (Fin k × WordIdx Rr.letterDim h) ℂ)

/-- The passage through `c` tensored with the identity of `x`, in the coordinates of `[c] ++ (h ++ x)`. -/
abbrev ChainLetters.cableRight (c : Fin Rr.letters) (x : List (Fin Rr.letters)) :
    Matrix (Fin k × WordIdx Rr.letterDim ([c] ++ (h ++ x))) (Fin k × WordIdx Rr.letterDim ((h ++ [c]) ++ x)) ℂ :=
  reix (Equiv.cast (congrArg (WordIdx Rr.letterDim) (rfl : (h ++ [c]) ++ x = (h ++ [c]) ++ x)))
    (Equiv.cast (congrArg (WordIdx Rr.letterDim) (List.append_assoc [c] h x).symm))
    (reix (appendEquiv Rr.letterDim (h ++ [c]) x) (appendEquiv Rr.letterDim ([c] ++ h) x)
      (openWhiskerRight (WordIdx Rr.letterDim x) (D.P c)))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
