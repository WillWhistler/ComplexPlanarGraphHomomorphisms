module

public import SymPlGH.Evaluation.Odd.Chains.PairMidPtRead
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellTwoSlot

/-!
# The reading of a cable through a list of letters at the points of a reference (Lemmas 15.17 and 13.19)

Lemma 15.17 (the passage of a word through a word is the cable of the passages through its
letters), Lemma 13.19 (for a word take successive passages; the tensor rules).

For a reading at the points of a reference (`PtRead`) and a base word `V` whose associators with words of the class
are read as the regrouping of the coordinates once absorbed into an adjacent read map (`PtBaseAssoc`; the base word
need not be of the class, its identity need not read as `1`):

* `ptOpRd`: the reading of a passage `V X → X V` with the point moved behind the passed word;
* `ptOpRd2_cableStep`: the reading of the cable `α⁻¹ ≫ (p ▷ W) ≫ α ≫ (L ◁ c) ≫ α⁻¹` through the coherence maps and
  the two tensor rules;
* `ptCableStep_opened`: **the point moved forward across `L W` turns the reading of the cable into the successive
  passage** of the readings of `p` and `c` with the point moved forward across `L` and `W`, when the passage of the
  point past `L` is unitary;
* `ptTreeCab_ofList_opened`: by induction, for the cable of passages through a list of letters of a full monoidal
  subcategory of the class, the point moved forward across the word of the list turns the reading of the cable into the
  successive passage of the opened readings through the letters (`ptListCab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

/-- The coordinates of `X (Y Z)` regrouped as those of `(X Y) Z`. -/
def ptAssocL (X Y Z : C) (x : K.ι (X ⊗ (Y ⊗ Z))) : K.ι ((X ⊗ Y) ⊗ Z) :=
  K.pt (X ⊗ Y) Z (K.pt X Y (K.tens X (Y ⊗ Z) x).1 (K.tens Y Z (K.tens X (Y ⊗ Z) x).2).1)
    (K.tens Y Z (K.tens X (Y ⊗ Z) x).2).2

/-- The coordinates of `(X Y) Z` regrouped as those of `X (Y Z)`. -/
def ptAssocR (X Y Z : C) (x : K.ι ((X ⊗ Y) ⊗ Z)) : K.ι (X ⊗ (Y ⊗ Z)) :=
  K.pt X (Y ⊗ Z) (K.tens X Y (K.tens (X ⊗ Y) Z x).1).1
    (K.pt Y Z (K.tens X Y (K.tens (X ⊗ Y) Z x).1).2 (K.tens (X ⊗ Y) Z x).2)

/-- The left associator of points sends the point of `a` and the point of `b, c` to the point of the
point of `a, b` and `c`. -/
@[simp] theorem ptAssocL_pt (X Y Z : C) (a : K.ι X) (b : K.ι Y) (c : K.ι Z) :
    ptAssocL K X Y Z (K.pt X (Y ⊗ Z) a (K.pt Y Z b c)) = K.pt (X ⊗ Y) Z (K.pt X Y a b) c := by
  simp [ptAssocL]

/-- The right associator of points sends the point of the point of `a, b` and `c` to the point of
`a` and the point of `b, c`. -/
@[simp] theorem ptAssocR_pt (X Y Z : C) (a : K.ι X) (b : K.ι Y) (c : K.ι Z) :
    ptAssocR K X Y Z (K.pt (X ⊗ Y) Z (K.pt X Y a b) c) = K.pt X (Y ⊗ Z) a (K.pt Y Z b c) := by
  simp [ptAssocR]

/-- The point of the two parts of a point of `X ⊗ Y` is the point. -/
@[simp] theorem ptTens_pt (X Y : C) (i : K.ι (X ⊗ Y)) : K.pt X Y (K.tens X Y i).1 (K.tens X Y i).2 = i := by
  simp [PtRead.pt]

/-- **A base word whose associators with words of the class read as regroupings once absorbed** into an adjacent
read map: the associators are read maps, and the reading of an associator composed with a read map is the reading
of the map at the regrouped coordinates. The base word need not be of the class. -/
structure PtBaseAssoc (V : C) : Prop where
  act_a : ∀ {X Y : C}, K.wire X → K.wire Y → K.act (α_ V X Y).inv
  act_b : ∀ {X Y : C}, K.wire X → K.wire Y → K.act (α_ X V Y).hom
  act_c : ∀ {X Y : C}, K.wire X → K.wire Y → K.act (α_ X Y V).inv
  rd_a : ∀ {X Y Z : C} {g : (V ⊗ X) ⊗ Y ⟶ Z}, K.wire X → K.wire Y → K.act g → ∀ r w,
    K.rd ((α_ V X Y).inv ≫ g) r w = K.rd g r (w.1, ptAssocL K V X Y w.2)
  rd_b : ∀ {X Y Z : C} {g : X ⊗ (V ⊗ Y) ⟶ Z}, K.wire X → K.wire Y → K.act g → ∀ r w,
    K.rd ((α_ X V Y).hom ≫ g) r w = K.rd g r (w.1, ptAssocR K X V Y w.2)
  rd_c : ∀ {X Y Z : C} {g : Z ⟶ X ⊗ (Y ⊗ V)}, K.wire X → K.wire Y → K.act g → ∀ r w,
    K.rd (g ≫ (α_ X Y V).inv) r w = K.rd g (r.1, ptAssocR K X Y V r.2) w

/-- The left associator of points undoes the right associator. -/
@[simp] theorem ptAssocL_ptAssocR (X Y Z : C) (x : K.ι ((X ⊗ Y) ⊗ Z)) :
    ptAssocL K X Y Z (ptAssocR K X Y Z x) = x := by
  simp [ptAssocL, ptAssocR, ptTens_pt]

/-- **The matrix of the regrouping of the coordinates** of `(X Y) Z` and `X (Y Z)`, beside the point. -/
def ptAssocMat (X Y Z : C) : Matrix (K.Pt × K.ι ((X ⊗ Y) ⊗ Z)) (K.Pt × K.ι (X ⊗ (Y ⊗ Z))) ℂ :=
  (1 : Matrix (K.Pt × (K.ι X × (K.ι Y × K.ι Z))) (K.Pt × (K.ι X × (K.ι Y × K.ι Z))) ℂ).submatrix
    (Prod.map id fun x => ((K.tens X Y (K.tens (X ⊗ Y) Z x).1).1,
      ((K.tens X Y (K.tens (X ⊗ Y) Z x).1).2, (K.tens (X ⊗ Y) Z x).2)))
    (Prod.map id fun x => ((K.tens X (Y ⊗ Z) x).1, K.tens Y Z (K.tens X (Y ⊗ Z) x).2))

/-- A nonzero entry of the point associator matrix is at the reassociated point. -/
theorem ptAssocMat_apply_eq (X Y Z : C) (r : K.Pt × K.ι ((X ⊗ Y) ⊗ Z)) (m : K.Pt × K.ι (X ⊗ (Y ⊗ Z)))
    (h : ptAssocMat K X Y Z r m ≠ 0) : m = (r.1, ptAssocR K X Y Z r.2) := by
  obtain ⟨r₁, r₂⟩ := r
  obtain ⟨m₁, m₂⟩ := m
  simp only [ptAssocMat, Matrix.submatrix_apply, Prod.map_apply, id, Matrix.one_apply, ne_eq, ite_eq_right_iff,
    one_ne_zero, imp_false, not_not] at h
  have h₁ : r₁ = m₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp only at h₂
  refine Prod.ext h₁.symm ((K.tens X (Y ⊗ Z)).injective (Prod.ext ?_ ((K.tens Y Z).injective ?_)))
  · simpa [ptAssocR] using (congrArg Prod.fst h₂).symm
  · simpa [ptAssocR] using (congrArg Prod.snd h₂).symm

/-- The regrouping matrix after a matrix reads it at the regrouped columns. -/
theorem mul_ptAssocMat_apply (X Y Z : C) {m : Type} (N : Matrix m (K.Pt × K.ι ((X ⊗ Y) ⊗ Z)) ℂ) (r : m)
    (w : K.Pt × K.ι (X ⊗ (Y ⊗ Z))) : (N * ptAssocMat K X Y Z) r w = N r (w.1, ptAssocL K X Y Z w.2) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (w.1, ptAssocL K X Y Z w.2)]
  · have : ptAssocMat K X Y Z (w.1, ptAssocL K X Y Z w.2) w = 1 := by
      obtain ⟨w₁, w₂⟩ := w
      simp [ptAssocMat, ptAssocL, Matrix.one_apply]
    rw [this, mul_one]
  · intro k _ hk
    by_cases h : ptAssocMat K X Y Z k w = 0
    · rw [h, mul_zero]
    · exfalso
      apply hk
      have e := ptAssocMat_apply_eq K X Y Z k w h
      rw [e, ptAssocL_ptAssocR]
  · simp

/-- The regrouping matrix before a matrix reads it at the regrouped rows. -/
theorem ptAssocMat_mul_apply (X Y Z : C) {n : Type} [Fintype n] (N : Matrix (K.Pt × K.ι (X ⊗ (Y ⊗ Z))) n ℂ)
    (r : K.Pt × K.ι ((X ⊗ Y) ⊗ Z)) (w : n) :
    (ptAssocMat K X Y Z * N) r w = N (r.1, ptAssocR K X Y Z r.2) w := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (r.1, ptAssocR K X Y Z r.2)]
  · have : ptAssocMat K X Y Z r (r.1, ptAssocR K X Y Z r.2) = 1 := by
      obtain ⟨r₁, r₂⟩ := r
      simp [ptAssocMat, ptAssocR, Matrix.one_apply]
    rw [this, one_mul]
  · intro k _ hk
    by_cases h : ptAssocMat K X Y Z r k = 0
    · rw [h, zero_mul]
    · exact absurd (ptAssocMat_apply_eq K X Y Z r k h) hk
  · simp

/-- **The reading of a passage `V X → X V`** with the coordinates of the passed word split off: rows the point, the
coordinates of `X` and of `V`; columns the point and the coordinates of `V`, then those of `X`. -/
def ptOpRd {V X : C} (f : V ⊗ X ⟶ X ⊗ V) : Matrix (K.Pt × (K.ι X × K.ι V)) ((K.Pt × K.ι V) × K.ι X) ℂ :=
  Matrix.of fun r s => K.rd f (r.1, K.pt X V r.2.1 r.2.2) (s.1.1, K.pt V X s.1.2 s.2)

/-- The reading of a passage through `L W` with the coordinates of `L` and `W` split off. -/
def ptOpRd2 {V L W : C} (f : V ⊗ (L ⊗ W) ⟶ (L ⊗ W) ⊗ V) :
    Matrix (K.Pt × ((K.ι L × K.ι W) × K.ι V)) ((K.Pt × K.ι V) × (K.ι L × K.ι W)) ℂ :=
  Matrix.of fun r s => K.rd f (r.1, K.pt (L ⊗ W) V (K.pt L W r.2.1.1 r.2.1.2) r.2.2)
    (s.1.1, K.pt V (L ⊗ W) s.1.2 (K.pt L W s.2.1 s.2.2))

/-- **The cable of two passages**: through `L` by `p`, then through `W` by `c`. -/
abbrev ptCableStep {V L W : C} (p : V ⊗ L ⟶ L ⊗ V) (c : V ⊗ W ⟶ W ⊗ V) : V ⊗ (L ⊗ W) ⟶ (L ⊗ W) ⊗ V :=
  (α_ V L W).inv ≫ (p ▷ W) ≫ (α_ L V W).hom ≫ (L ◁ c) ≫ (α_ L W V).inv

/-- The left tensor rule of a matrix, entrywise. -/
theorem ltensorMat_apply' {X Y Y' Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Y']
    [DecidableEq Y'] [Fintype Z] [DecidableEq Z] (c : Matrix (Z × X) (X × Z) ℂ) (g : Matrix (X × Y') (X × Y) ℂ)
    (i : X × (Z × Y')) (j : X × (Z × Y)) :
    ltensorMat c g i j = ∑ z, ∑ s, ∑ s', star (c (z, s) (i.1, i.2.1)) * g (s, i.2.2) (s', j.2.2) *
      c (z, s') (j.1, j.2.1) := by
  obtain ⟨i₁, i₂, i₃⟩ := i
  obtain ⟨j₁, j₂, j₃⟩ := j
  simp only [ltensorMat, passInMat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul', apply_ite, star_one, star_zero,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact Finset.sum_comm

/-- A product after the matrix of a reindexing by an injection with a right inverse. -/
theorem one_submatrix_mul_apply {m n p : Type} [Fintype n] [DecidableEq m] (f : n → m) (g : m → n)
    (hfg : ∀ i, f (g i) = i) (hf : Function.Injective f) (N : Matrix n p ℂ) (i : m) (j : p) :
    ((1 : Matrix m m ℂ).submatrix id f * N) i j = N (g i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (g i)]
  · simp [Matrix.one_apply, hfg]
  · intro k _ hk
    have : i ≠ f k := fun h => hk (hf (by rw [hfg, h]))
    simp [Matrix.one_apply, this]
  · simp

variable {K}

/-- **A reading whose associators of all words are read maps, and absorbed as the regrouping matrix** before a read
map out of `(X Y) Z` and after a read map into `X (Y Z)`, has every word as a base word. -/
theorem PtBaseAssoc.of_all (V : C) (hhom : ∀ X Y Z : C, K.act (α_ X Y Z).hom)
    (hinv : ∀ X Y Z : C, K.act (α_ X Y Z).inv)
    (hsrc : ∀ {X Y Z W : C} {g : (X ⊗ Y) ⊗ Z ⟶ W}, K.act g →
      K.rd ((α_ X Y Z).inv ≫ g) = K.rd g * ptAssocMat K X Y Z)
    (htgt : ∀ {W X Y Z : C} {g : W ⟶ X ⊗ (Y ⊗ Z)}, K.act g →
      K.rd (g ≫ (α_ X Y Z).inv) = ptAssocMat K X Y Z * K.rd g) : PtBaseAssoc K V where
  act_a _ _ := hinv _ _ _
  act_b _ _ := hhom _ _ _
  act_c _ _ := hinv _ _ _
  rd_a _ _ hg r w := by rw [hsrc hg, mul_ptAssocMat_apply]
  rd_b {X Y Z g} _ _ hg r w := by
    have e := hsrc (K.act_comp (hhom X V Y) hg)
    rw [Iso.inv_hom_id_assoc] at e
    rw [e, mul_ptAssocMat_apply, ptAssocL_ptAssocR]
  rd_c _ _ hg r w := by rw [htgt hg, ptAssocMat_mul_apply]

/-- The cable of two read passages is read. -/
theorem ptCableStep_act {V L W : C} (hB : PtBaseAssoc K V) (hL : K.wire L) (hW : K.wire W)
    {p : V ⊗ L ⟶ L ⊗ V} {c : V ⊗ W ⟶ W ⊗ V} (hp : K.act p) (hc : K.act c) : K.act (ptCableStep p c) :=
  K.act_comp (hB.act_a hL hW) (K.act_comp (K.act_whiskerRight hW hp) (K.act_comp (hB.act_b hL hW)
    (K.act_comp (K.act_whiskerLeft hL hc) (hB.act_c hL hW))))

/-- **The reading of the cable through the coherence maps and the two tensor rules**: the left tensor rule of the
reading of `c` through the passage of the point past `L`, after the right tensor rule of the reading of `p`, between
the regroupings of the coordinates. -/
theorem ptOpRd2_cableStep {V L W : C} (hB : PtBaseAssoc K V) (hL : K.wire L) (hW : K.wire W)
    {p : V ⊗ L ⟶ L ⊗ V} {c : V ⊗ W ⟶ W ⊗ V} (hp : K.act p) (hc : K.act c) :
    ptOpRd2 K (ptCableStep p c) =
      (1 : Matrix (K.Pt × ((K.ι L × K.ι W) × K.ι V)) (K.Pt × ((K.ι L × K.ι W) × K.ι V)) ℂ).submatrix id
          (fun r : K.Pt × (K.ι L × (K.ι W × K.ι V)) => (r.1, ((r.2.1, r.2.2.1), r.2.2.2))) *
        ltensorMat (K.pass L) ((ptOpRd K c).submatrix id
          (fun r : K.Pt × (K.ι V × K.ι W) => ((r.1, r.2.1), r.2.2))) *
        (1 : Matrix (K.Pt × (K.ι L × (K.ι V × K.ι W))) (K.Pt × (K.ι L × (K.ι V × K.ι W))) ℂ).submatrix id
          (fun r : K.Pt × ((K.ι L × K.ι V) × K.ι W) => (r.1, (r.2.1.1, (r.2.1.2, r.2.2)))) *
        rtensorMat ((ptOpRd K p).submatrix id
          (fun r : K.Pt × (K.ι V × K.ι L) => ((r.1, r.2.1), r.2.2))) (K.ι W) *
        (1 : Matrix (K.Pt × ((K.ι V × K.ι L) × K.ι W)) (K.Pt × ((K.ι V × K.ι L) × K.ι W)) ℂ).submatrix id
          (fun q : (K.Pt × K.ι V) × (K.ι L × K.ι W) => (q.1.1, ((q.1.2, q.2.1), q.2.2))) := by
  have a₁ := K.act_whiskerRight hW hp
  have a₂ := hB.act_b hL hW (Y := W)
  have a₃ := K.act_whiskerLeft hL hc
  have a₄ := hB.act_c hL hW (Y := W)
  have h₃ : K.act ((α_ L V W).hom ≫ (L ◁ c)) := K.act_comp a₂ a₃
  have h₂ : K.act ((p ▷ W) ≫ (α_ L V W).hom ≫ (L ◁ c)) := K.act_comp a₁ h₃
  have h₁ : K.act ((α_ V L W).inv ≫ (p ▷ W) ≫ (α_ L V W).hom ≫ (L ◁ c)) := K.act_comp (hB.act_a hL hW) h₂
  have e : ptCableStep p c = ((α_ V L W).inv ≫ (p ▷ W) ≫ (α_ L V W).hom ≫ (L ◁ c)) ≫ (α_ L W V).inv := by
    simp only [ptCableStep, Category.assoc]
  ext ⟨t', ⟨x', y'⟩, v'⟩ ⟨⟨t, v⟩, x, y⟩
  have eL : ptOpRd2 K (ptCableStep p c) (t', ((x', y'), v')) ((t, v), (x, y)) =
      ∑ s, ∑ a, ∑ b, ∑ z, ∑ s₁, ∑ s₂, star (K.pass L (z, s₁) (t', x')) *
        K.rd c (s₁, K.pt W V y' v') (s₂, K.pt V W b y) * K.pass L (z, s₂) (s, a) *
          K.rd p (s, K.pt L V a b) (t, K.pt V L v x) := by
    simp only [ptOpRd2, Matrix.of_apply]
    rw [e, hB.rd_c hL hW h₁, hB.rd_a hL hW h₂, K.rd_comp a₁ h₃]
    simp only [ptAssocR_pt, ptAssocL_pt, Matrix.mul_apply, K.sum_pair, K.sum_tens, hB.rd_b hL hW a₃,
      K.rd_whiskerLeft hL hc, K.rd_whiskerRight hW hp, PtRead.tens_pt, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [eL, mul_one_submatrix_id, Matrix.submatrix_apply, Matrix.mul_assoc, Matrix.mul_assoc,
    one_submatrix_mul_apply (fun r : K.Pt × (K.ι L × (K.ι W × K.ι V)) => (r.1, ((r.2.1, r.2.2.1), r.2.2.2)))
      (fun r => (r.1, (r.2.1.1, (r.2.1.2, r.2.2)))) (fun _ => rfl)
      (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simp only [Prod.mk.injEq] at h; simp only [h]),
    Matrix.mul_apply]
  simp only [one_submatrix_mul_apply (fun r : K.Pt × ((K.ι L × K.ι V) × K.ι W) => (r.1, (r.2.1.1, (r.2.1.2, r.2.2))))
      (fun r => (r.1, ((r.2.1, r.2.2.1), r.2.2.2))) (fun _ => rfl)
      (fun ⟨_, ⟨_, _⟩, _⟩ ⟨_, ⟨_, _⟩, _⟩ h => by simp only [Prod.mk.injEq] at h; simp only [h]),
    Fintype.sum_prod_type, ltensorMat_apply', rtensorMat, ptOpRd, Matrix.submatrix_apply, Matrix.of_apply, id,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_mul]

/-- **The point moved forward across `L W` turns the reading of the cable into the successive passage**, in the
split coordinates of `L W`: of the reading of `p` with the point moved forward across `L`, then of the reading of `c`
with the point moved forward across `W` by any passage `Pw`, when the passage of the point past `L` is unitary. -/
theorem ptCableStep_opened2 {V L W : C} (hB : PtBaseAssoc K V) (hL : K.wire L) (hW : K.wire W)
    {p : V ⊗ L ⟶ L ⊗ V} {c : V ⊗ W ⟶ W ⊗ V} (hp : K.act p) (hc : K.act c)
    (hU : K.pass L * (K.pass L)ᴴ = 1) (Pw : Matrix (K.ι W × K.Pt) (K.Pt × K.ι W) ℂ) :
    passInMat (successiveCarrierPassage (K.pass L) Pw) (K.ι V) * ptOpRd2 K (ptCableStep p c) =
      successiveCarrierPassage (passInMat (K.pass L) (K.ι V) * ptOpRd K p) (passInMat Pw (K.ι V) * ptOpRd K c) := by
  rw [ptOpRd2_cableStep hB hL hW hp hc]
  exact cable_tensor_step _ _ hU _ _ _ _ rfl rfl

/-- The point moved forward across a reindexed passage. -/
theorem passInMat_submatrix_tens {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {I : Type} [Fintype I] [DecidableEq I] (M : Matrix (Z × X) (X × Z) ℂ) (E : I ≃ Z) :
    passInMat (M.submatrix (Prod.map E id) (Prod.map id E)) Y =
      (passInMat M Y).submatrix (Prod.map E id) ((Equiv.refl X).prodCongr (E.prodCongr (Equiv.refl Y))) := by
  ext ⟨i, x, y⟩ ⟨x', i', y'⟩
  simp [passInMat]

/-- The reading of a passage through `L W` in the coordinates of `L W` is the reading in the split coordinates. -/
theorem ptOpRd_eq_ptOpRd2 {V L W : C} (f : V ⊗ (L ⊗ W) ⟶ (L ⊗ W) ⊗ V) :
    ptOpRd K f = (ptOpRd2 K f).submatrix ((Equiv.refl K.Pt).prodCongr ((K.tens L W).prodCongr (Equiv.refl _)))
      (Prod.map id (K.tens L W)) := by
  ext ⟨t, i, v⟩ ⟨⟨t', v'⟩, j⟩
  simp only [ptOpRd, ptOpRd2, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_refl, id, ptTens_pt]

/-- **The point moved forward across `L W` turns the reading of the cable into the successive passage**, in the
coordinates of `L W`. -/
theorem ptCableStep_opened {V L W : C} (hB : PtBaseAssoc K V) (hL : K.wire L) (hW : K.wire W)
    {p : V ⊗ L ⟶ L ⊗ V} {c : V ⊗ W ⟶ W ⊗ V} (hp : K.act p) (hc : K.act c)
    (hU : K.pass L * (K.pass L)ᴴ = 1) (Pw : Matrix (K.ι W × K.Pt) (K.Pt × K.ι W) ℂ) :
    passInMat ((successiveCarrierPassage (K.pass L) Pw).submatrix (Prod.map (K.tens L W) id)
        (Prod.map id (K.tens L W))) (K.ι V) * ptOpRd K (ptCableStep p c) =
      (successiveCarrierPassage (passInMat (K.pass L) (K.ι V) * ptOpRd K p)
        (passInMat Pw (K.ι V) * ptOpRd K c)).submatrix (Prod.map (K.tens L W) id) (Prod.map id (K.tens L W)) := by
  rw [passInMat_submatrix_tens, ptOpRd_eq_ptOpRd2, Matrix.submatrix_mul_equiv,
    ptCableStep_opened2 hB hL hW hp hc hU Pw]

section Tree

variable (K) (P : ObjectProperty C) [P.IsMonoidal] (letter : Bool → P.FullSubcategory)

/-- **The cable of passages of a base word through a tree of letters** of a full monoidal subcategory: `c₀` through
the unit, `p b` through a letter, the cable of the two subtrees through a tensor product. -/
def ptTreeCab {V : C} (c₀ : V ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ V) (p : ∀ b, V ⊗ (letter b).obj ⟶ (letter b).obj ⊗ V) :
    ∀ x : WireTree, V ⊗ (WireTree.eval letter x).obj ⟶ (WireTree.eval letter x).obj ⊗ V
  | .unit => c₀
  | .letter b => p b
  | .tensor x y => ptCableStep (ptTreeCab c₀ p x) (ptTreeCab c₀ p y)

/-- **The successive passage of an object through the word of a list of letters**, from its passages through the
letters and through the unit, in the coordinates of the words. -/
def ptListCab {V : C} (A₀ : Matrix (K.ι (𝟙_ C) × (K.Pt × K.ι V)) ((K.Pt × K.ι V) × K.ι (𝟙_ C)) ℂ)
    (A : ∀ b, Matrix (K.ι (letter b).obj × (K.Pt × K.ι V)) ((K.Pt × K.ι V) × K.ι (letter b).obj) ℂ) :
    ∀ l : List Bool, Matrix (K.ι (WireTree.eval letter (WireTree.ofList l)).obj × (K.Pt × K.ι V))
      ((K.Pt × K.ι V) × K.ι (WireTree.eval letter (WireTree.ofList l)).obj) ℂ
  | [] => A₀
  | b :: l => (successiveCarrierPassage (A b) (ptListCab A₀ A l)).submatrix
      (Prod.map (K.tens (letter b).obj (WireTree.eval letter (WireTree.ofList l)).obj) id)
      (Prod.map id (K.tens (letter b).obj (WireTree.eval letter (WireTree.ofList l)).obj))

variable {K P letter}

/-- The cable through a tree of read passages is read. -/
theorem ptTreeCab_act {V : C} (hB : PtBaseAssoc K V) (hwire : ∀ X, P X → K.wire X) {c₀ : V ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ V}
    {p : ∀ b, V ⊗ (letter b).obj ⟶ (letter b).obj ⊗ V} (hc₀ : K.act c₀) (hp : ∀ b, K.act (p b)) :
    ∀ x : WireTree, K.act (ptTreeCab P letter c₀ p x)
  | .unit => hc₀
  | .letter b => hp b
  | .tensor x y => ptCableStep_act hB (hwire _ (WireTree.eval letter x).property)
      (hwire _ (WireTree.eval letter y).property) (ptTreeCab_act hB hwire hc₀ hp x)
      (ptTreeCab_act hB hwire hc₀ hp y)

/-- **The reading of the cable through the word of a list is the successive passage of the opened readings**
(Lemmas 15.17 and 13.19): when the passage of the point past a tensor product of words of the subcategory is the
successive passage and past each letter is unitary, the point moved forward across the word of the list turns the
reading of the cable into the successive passage of the readings of the passages through the letters with the point
moved forward across the letter. -/
theorem ptTreeCab_ofList_opened {V : C} (hB : PtBaseAssoc K V) (hwire : ∀ X, P X → K.wire X)
    (hpass : ∀ X Y : C, P X → P Y → K.pass (X ⊗ Y) =
      (successiveCarrierPassage (K.pass X) (K.pass Y)).submatrix (Prod.map (K.tens X Y) id)
        (Prod.map id (K.tens X Y)))
    (hU : ∀ b, K.pass (letter b).obj * (K.pass (letter b).obj)ᴴ = 1) {c₀ : V ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ V}
    {p : ∀ b, V ⊗ (letter b).obj ⟶ (letter b).obj ⊗ V} (hc₀ : K.act c₀) (hp : ∀ b, K.act (p b))
    (l : List Bool) :
    passInMat (K.pass (WireTree.eval letter (WireTree.ofList l)).obj) (K.ι V) *
        ptOpRd K (ptTreeCab P letter c₀ p (WireTree.ofList l)) =
      ptListCab K P letter (passInMat (K.pass (𝟙_ C)) (K.ι V) * ptOpRd K c₀)
        (fun b => passInMat (K.pass (letter b).obj) (K.ι V) * ptOpRd K (p b)) l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb := (letter b).property
    have hl := (WireTree.eval letter (WireTree.ofList l)).property
    have e := ptCableStep_opened hB (hwire _ hb) (hwire _ hl) (hp b)
      (ptTreeCab_act hB hwire hc₀ hp (WireTree.ofList l)) (hU b)
      (K.pass (WireTree.eval letter (WireTree.ofList l)).obj)
    rw [ih] at e
    rw [← hpass _ _ hb hl] at e
    exact e

end Tree

end SymPlGH.Evaluation.Odd.Record
