module

public import SymPlGH.Paper.Section15CentreInPairsClassState
public import SymPlGH.Paper.Section15PairsOfLoopsLabelsOverPairs
public import SymPlGH.Paper.Section15Lemma1572BundlePairCrossings

@[expose] public section

/-!
# Lemmas 15.58, 15.66, 15.67: the labels of the bundle of `J` over the labels of the bundle of the centre at one point
# of `𝒪`

The map `a = u^♮ u_∅ : 𝒪 → Z̲` (Lemma 15.58, `α ↦ α · u̲`), restricted to the functions of one coarse label wire
(`α ⊗ 1` and `1 ⊗ α`), gives two maps `ι_L, ι_R` from the coarse label wires to the bundle of the centre that keep the
units and the products and are passed by every code of the family (`centreCoarseWord`); with the two insertions of
the centre in `J` they are central maps of the family (`centreCoarseCentral`).

The bundle of the unit object is `𝒪`: `u_∅ u_∅^* = c` and `u_∅^* u_∅` is diagonal (`unitLift_mul_adj`,
`unitLift_adj_mul_diagonal`). So the class state, the unit of the equal-labels part of `Z̲ ⊗ Z̲`, is
`c^{-1} (a ⊗ a) m_𝒪^* 𝟙` (`centreClassCol_eq_coarse`), and on the words it is `c^{-1}` times the state
`(m_Z(ι_L ⊗ ι_R) ⊗ m_Z(ι_R ⊗ ι_L))` of the cup of `𝒞_R` inside the cup of `𝒞_L` (`centreClassState_eq_word`).
In coordinates this state is the indicator of "one point of `𝒪`" (`Coords.read_centralOverOne`), whence
**Lemma 15.66, the bundle form of the count** (`pairLoops_labels_over_coarse`): `|Γ₀|` labels of `J̲` over each pair
of labels of `Z̲` at one point of `𝒪`, none over the other pairs.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Selection SymPlGH.Paper.Section15
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {U : Type} [Fintype U] [DecidableEq U] {C : Fin 2 → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The inclusion of the functions of one slot of a pair, `α ↦ α ⊗ 1` (`j = 0`) or `1 ⊗ α` (`j = 1`). -/
def slotIncl (j : Fin 2) : Matrix (∀ i, C i) (C j) ℂ := Matrix.of fun t l => if t j = l then 1 else 0

theorem cablePass_two_apply (Q : ∀ i, Matrix (U × C i) (C i × U) ℂ) (y x : U) (t' t : ∀ i, C i) :
    cablePass Q (y, t') (t, x) = ∑ z, Q 0 (y, t' 0) (t 0, z) * Q 1 (z, t' 1) (t 1, x) := by
  simp [cablePass, cableBlocks, List.ofFn_succ, Matrix.mul_apply, passageBlock]

theorem sum_pi_two {f : (∀ i, C i) → ℂ} :
    ∑ t, f t = ∑ a : C 0, ∑ b : C 1, f ((piFinTwoEquiv C).symm (a, b)) := by
  rw [← (piFinTwoEquiv C).symm.sum_comp, Fintype.sum_prod_type]

/-- **The inclusion of the first slot intertwines the blocks of the adjoint of a cabled passage of a pair with those
of the first passage**, when the blocks of the second passage sum to `1` down every column. -/
theorem cablePass_adj_slotIncl_zero (Q : ∀ i, Matrix (U × C i) (C i × U) ℂ)
    (hk : ∀ c, ∑ a, passageBlock (Q 1) a c = 1) (x y : U) :
    passageBlock ((cablePass Q)ᴴ) x y * slotIncl 0 = slotIncl 0 * passageBlock ((Q 0)ᴴ) x y := by
  ext t l
  have hk' : ∀ z, ∑ a, Q 1 (z, a) (t 1, x) = if z = x then 1 else 0 := fun z => by
    have e := congrFun (congrFun (hk (t 1)) z) x
    simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply] at e
    exact e
  simp only [Matrix.mul_apply, slotIncl, Matrix.of_apply, passageBlock, Matrix.conjTranspose_apply,
    cablePass_two_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  rw [sum_pi_two]
  simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
  rw [Finset.sum_eq_single l (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp),
    Finset.sum_eq_single (t 0) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [← star_sum, Finset.sum_comm]
  congr 1
  simp only [← Finset.mul_sum, hk', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The same for the second slot. -/
theorem cablePass_adj_slotIncl_one (Q : ∀ i, Matrix (U × C i) (C i × U) ℂ)
    (hk : ∀ c, ∑ a, passageBlock (Q 0) a c = 1) (x y : U) :
    passageBlock ((cablePass Q)ᴴ) x y * slotIncl 1 = slotIncl 1 * passageBlock ((Q 1)ᴴ) x y := by
  ext t l
  have hk' : ∀ z, ∑ a, Q 0 (y, a) (t 0, z) = if y = z then 1 else 0 := fun z => by
    have e := congrFun (congrFun (hk (t 0)) y) z
    simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply] at e
    exact e
  simp only [Matrix.mul_apply, slotIncl, Matrix.of_apply, passageBlock, Matrix.conjTranspose_apply,
    cablePass_two_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  rw [sum_pi_two]
  simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
  rw [Finset.sum_comm, Finset.sum_eq_single l (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp),
    Finset.sum_eq_single (t 1) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [← star_sum]
  congr 1
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hk', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Generic

section GenericWords

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- The copying cup of a code on its words, `m^* η : [] → [s, s]`. -/
def wordCup (s : σ) : Matrix (F.word [s, s]) (F.word []) ℂ := HMul.hMul (F.mulGen s)ᴴ (F.unitGen s)

/-- The cup of `t` inside the cup of `s`: `[] → [s, t, t, s]`. -/
def wordNestedCup (s t : σ) : Matrix (F.word [s, t, t, s]) (F.word []) ℂ :=
  HMul.hMul (id (wordKron (F.projGen s) (wordKron (wordCup F t) (F.projGen s))) :
    Matrix (F.word [s, t, t, s]) (F.word [s, s]) ℂ) (wordCup F s)

variable {F}

section WordLemmas

omit [Fintype σ] [DecidableEq σ]

variable {X : σ → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

theorem sum_wordOf_cons (s : σ) (w : List σ) (f : wordOf X (s :: w) → ℂ) :
    ∑ x, f x = ∑ a : X s, ∑ v : wordOf X w, f (a, v) :=
  Fintype.sum_prod_type f

theorem sum_wordOf_nil (f : wordOf X ([] : List σ) → ℂ) : ∑ x, f x = f () := by
  exact Fintype.sum_unique (ι := Unit) f

theorem sum_wordOf_append (w w' : List σ) (f : wordOf X (w ++ w') → ℂ) :
    ∑ x, f x = ∑ p : wordOf X w × wordOf X w', f ((wordAppend X w w').symm p) :=
  ((wordAppend X w w').symm.sum_comp f).symm

theorem wordAppend_cons_mk (s : σ) (w w' : List σ) (a : X s) (v : wordOf X (w ++ w')) :
    wordAppend X (s :: w) w' (a, v) = ((a, (wordAppend X w w' v).1), (wordAppend X w w' v).2) := rfl

theorem wordAppend_nil_mk (w : List σ) (v : wordOf X w) : wordAppend X [] w v = ((), v) := rfl

theorem wordAppend_symm_cons (s : σ) (w w' : List σ) (a : X s) (u : wordOf X w) (v : wordOf X w') :
    (wordAppend X (s :: w) w').symm ((a, u), v) = (a, (wordAppend X w w').symm (u, v)) := rfl

theorem wordAppend_symm_nil (w : List σ) (u : wordOf X []) (v : wordOf X w) :
    (wordAppend X [] w).symm (u, v) = v := rfl

theorem wordAppend_one_fst (s : σ) (w : List σ) (p : wordOf X ([s] ++ w)) :
    (wordAppend X [s] w p).1 = (p.1, ()) := rfl

theorem wordAppend_one_snd (s : σ) (w : List σ) (p : wordOf X ([s] ++ w)) :
    (wordAppend X [s] w p).2 = p.2 := rfl

theorem wordOne_apply (s : σ) (p : wordOf X [s]) : wordOne X s p = p.1 := rfl

theorem wordTwo_apply (s t : σ) (p : wordOf X [s, t]) : wordTwo X s t p = (p.1, p.2.1) := rfl

end WordLemmas

/-- On a COPY code the cup is the copying column. -/
theorem wordCup_apply {s : σ} (hP : (F.code s).P = 1)
    (hm : (F.code s).m = SymPlGH.Record.Direct.copyProduct (F.code s).H)
    (hη : (F.code s).η = SymPlGH.Record.Direct.unitColumn (F.code s).H) (x y : (F.code s).H) :
    wordCup F s (x, (y, ())) () = if x = y then 1 else 0 := by
  simp only [wordCup, FrobCodeFamily.mulGen, FrobCodeFamily.unitGen, hP, hm, hη, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    sum_wordOf_cons, sum_wordOf_nil, wordOne_apply, wordTwo_apply, id, SymPlGH.Record.Direct.copyProduct,
    SymPlGH.Record.Direct.unitColumn, Matrix.of_apply, mul_one]
  rw [Fintype.sum_eq_single x (fun a ha => by simp [Ne.symm ha])]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

/-- On COPY codes the nested cup is the nested copying column. -/
theorem wordNestedCup_apply {s t : σ} (hPs : (F.code s).P = 1)
    (hms : (F.code s).m = SymPlGH.Record.Direct.copyProduct (F.code s).H)
    (hηs : (F.code s).η = SymPlGH.Record.Direct.unitColumn (F.code s).H) (hPt : (F.code t).P = 1)
    (hmt : (F.code t).m = SymPlGH.Record.Direct.copyProduct (F.code t).H)
    (hηt : (F.code t).η = SymPlGH.Record.Direct.unitColumn (F.code t).H)
    (x : (F.code s).H) (y y' : (F.code t).H) (x' : (F.code s).H) :
    wordNestedCup F s t (x, (y, (y', (x', ())))) () = if x = x' ∧ y = y' then 1 else 0 := by
  have hp : F.projGen s = 1 := by rw [FrobCodeFamily.projGen, hPs, Matrix.submatrix_one_equiv]
  simp only [wordNestedCup, id, hp, wordKron, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [sum_wordOf_append, Fintype.sum_prod_type]
  rw [show wordAppend (fun s => (F.code s).H) [s] [t, t, s] (x, (y, (y', (x', ())))) =
      ((x, ()), (y, (y', (x', ())))) from rfl,
    show wordAppend (fun s => (F.code s).H) [t, t] [s] (y, (y', (x', ()))) = ((y, (y', ())), (x', ())) from rfl]
  have hw : ∀ a b : (F.code s).H, wordAppend (fun s => (F.code s).H) [s] [s] (a, (b, ())) = ((a, ()), (b, ())) :=
    fun _ _ => rfl
  simp only [Equiv.apply_symm_apply, sum_wordOf_cons, sum_wordOf_nil, wordAppend_cons_mk, wordAppend_nil_mk, hw,
    wordAppend_symm_cons, wordAppend_symm_nil, Matrix.one_apply, Prod.mk.injEq, and_true, ite_mul, one_mul,
    zero_mul, mul_ite, mul_zero]
  simp only [wordAppend_one_fst, wordAppend_one_snd]
  rw [Fintype.sum_eq_single x (fun a ha => Finset.sum_eq_zero fun b _ => by
    split_ifs with h1 h2 <;> first | rfl | exact absurd (congrArg Prod.fst h2).symm ha)]
  rw [Fintype.sum_eq_single x' (fun b hb => by
    split_ifs with h1 h2 <;> first | rfl | exact absurd (congrArg Prod.fst h1).symm hb)]
  rw [if_pos rfl, if_pos rfl]
  erw [wordCup_apply hPs hms hηs, wordCup_apply hPt hmt hηt]
  by_cases h1 : x = x' <;> by_cases h2 : y = y' <;> simp [h1, h2]

/-- The nested copying column on `(s ⊗ t) ⊗ (t ⊗ s)`. -/
def nestedCol (s t : σ) : Matrix (((F.code s).H × (F.code t).H) × ((F.code t).H × (F.code s).H)) Unit ℂ :=
  Matrix.of fun p _ => if p.1.1 = p.2.2 ∧ p.1.2 = p.2.1 then 1 else 0

set_option maxHeartbeats 1000000 in
/-- **Two maps from pairs of COPY codes, joined by the nested cup**: `(A ⊗ A′)(nested cup)` on the words is the
same on the codes. -/
theorem wordKron_nestedCup {z s t : σ} (hPs : (F.code s).P = 1)
    (hms : (F.code s).m = SymPlGH.Record.Direct.copyProduct (F.code s).H)
    (hηs : (F.code s).η = SymPlGH.Record.Direct.unitColumn (F.code s).H) (hPt : (F.code t).P = 1)
    (hmt : (F.code t).m = SymPlGH.Record.Direct.copyProduct (F.code t).H)
    (hηt : (F.code t).η = SymPlGH.Record.Direct.unitColumn (F.code t).H)
    (A : Matrix (F.code z).H ((F.code s).H × (F.code t).H) ℂ)
    (A' : Matrix (F.code z).H ((F.code t).H × (F.code s).H) ℂ) :
    HMul.hMul (id (wordKron (A.submatrix (wordOne (fun s => (F.code s).H) z) (wordTwo (fun s => (F.code s).H) s t))
        (A'.submatrix (wordOne (fun s => (F.code s).H) z) (wordTwo (fun s => (F.code s).H) t s))) :
          Matrix (F.word [z, z]) (F.word [s, t, t, s]) ℂ)
        (wordNestedCup F s t) =
      ((A ⊗ₖ A') * nestedCol s t).submatrix (wordTwo (fun s => (F.code s).H) z z) (fun _ => ()) := by
  ext w u
  obtain ⟨z1, z2, ⟨⟩⟩ := w
  simp only [id, wordKron, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [sum_wordOf_append, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, sum_wordOf_cons, sum_wordOf_nil, Fintype.sum_prod_type]
  simp only [wordAppend_one_fst, wordAppend_one_snd, wordOne_apply, wordTwo_apply, nestedCol, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨⟩ := u
  congr 1
  exact wordNestedCup_apply hPs hms hηs hPt hmt hηt a b c e

section Abstract

omit [Fintype σ] [DecidableEq σ]

variable {X : σ → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- The nested copying column on `(s ⊗ t) ⊗ (t ⊗ s)`, for any coordinates. -/
def nestedColOf (s t : σ) : Matrix ((X s × X t) × (X t × X s)) Unit ℂ :=
  Matrix.of fun p _ => if p.1.1 = p.2.2 ∧ p.1.2 = p.2.1 then 1 else 0

set_option maxHeartbeats 1000000 in
/-- **Two maps from pairs, joined by a nested cup**, for any coordinates in which the cups are the copying columns and
the identity of `s` is `1`. -/
theorem wordKron_nestedCup_of {z s t : σ} (cupS : Matrix (wordOf X [s, s]) (wordOf X []) ℂ)
    (cupT : Matrix (wordOf X [t, t]) (wordOf X []) ℂ) (pS : Matrix (wordOf X [s]) (wordOf X [s]) ℂ)
    (hS : ∀ x y, cupS (x, (y, ())) () = if x = y then 1 else 0)
    (hT : ∀ x y, cupT (x, (y, ())) () = if x = y then 1 else 0) (hp : pS = 1)
    (A : Matrix (X z) (X s × X t) ℂ) (A' : Matrix (X z) (X t × X s) ℂ) :
    HMul.hMul (id (wordKron (A.submatrix (wordOne X z) (wordTwo X s t)) (A'.submatrix (wordOne X z) (wordTwo X t s))) :
          Matrix (wordOf X [z, z]) (wordOf X [s, t, t, s]) ℂ)
        (HMul.hMul (id (wordKron pS (wordKron cupT pS)) : Matrix (wordOf X [s, t, t, s]) (wordOf X [s, s]) ℂ) cupS) =
      ((A ⊗ₖ A') * nestedColOf s t).submatrix (wordTwo X z z) (fun _ => ()) := by
  have hN : ∀ (x : X s) (y y' : X t) (x' : X s),
      (HMul.hMul (id (wordKron pS (wordKron cupT pS)) : Matrix (wordOf X [s, t, t, s]) (wordOf X [s, s]) ℂ) cupS)
        (x, (y, (y', (x', ())))) () = if x = x' ∧ y = y' then 1 else 0 := by
    intro x y y' x'
    simp only [id, hp, wordKron, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rw [sum_wordOf_append, Fintype.sum_prod_type]
    rw [show wordAppend X [s] [t, t, s] (x, (y, (y', (x', ())))) = ((x, ()), (y, (y', (x', ())))) from rfl,
      show wordAppend X [t, t] [s] (y, (y', (x', ()))) = ((y, (y', ())), (x', ())) from rfl]
    simp only [Equiv.apply_symm_apply, sum_wordOf_cons, sum_wordOf_nil, wordAppend_cons_mk, wordAppend_nil_mk,
      wordAppend_symm_cons, wordAppend_symm_nil, Matrix.one_apply, Prod.mk.injEq, and_true, ite_mul, one_mul,
      zero_mul, mul_ite, mul_zero]
    simp only [wordAppend_one_fst, wordAppend_one_snd]
    rw [Fintype.sum_eq_single x (fun a ha => Finset.sum_eq_zero fun b _ => by
      split_ifs with h1 h2 <;> first | rfl | exact absurd (congrArg Prod.fst h2).symm ha)]
    rw [Fintype.sum_eq_single x' (fun b hb => by
      split_ifs with h1 h2 <;> first | rfl | exact absurd (congrArg Prod.fst h1).symm hb)]
    rw [if_pos rfl, if_pos rfl]
    erw [hS, hT]
    by_cases h1 : x = x' <;> by_cases h2 : y = y' <;> simp [h1, h2]
  ext w u
  obtain ⟨z1, z2, ⟨⟩⟩ := w
  simp only [id, wordKron, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [sum_wordOf_append, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, sum_wordOf_cons, sum_wordOf_nil, Fintype.sum_prod_type]
  simp only [wordAppend_one_fst, wordAppend_one_snd, wordOne_apply, wordTwo_apply, nestedColOf, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨⟩ := u
  congr 1
  exact hN a b c e

end Abstract

end GenericWords

section GenericReading

open CategoryTheory MonoidalCategory FrobCodeFamily.CentralMaps
open SymPlGH.Record.Direct (copyProduct unitColumn)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {E : F.CentralMaps}

/-- The copying cup of a code, as a diagram. -/
def centralCup (E : F.CentralMaps) (b : σ) : 𝟙_ E.Diag ⟶ E.letter b ⊗ E.letter b :=
  E.unit b ≫ (FrobCodeFamily.CentralMaps.Diag.monoidalDagger E).adjoint (E.mul b)

/-- The product of the images of two maps into one code. -/
def centralPairMap (E : F.CentralMaps) {l r z : σ} (φ : E.letter l ⟶ E.letter z) (ψ : E.letter r ⟶ E.letter z) :
    E.letter l ⊗ E.letter r ⟶ E.letter z :=
  (φ ⊗ₘ ψ) ≫ E.mul z

/-- The nested cup `[] → [l, r, r, l]`. -/
def centralNested (E : F.CentralMaps) (l r : σ) :
    𝟙_ E.Diag ⟶ E.letter l ⊗ ((E.letter r ⊗ E.letter r) ⊗ E.letter l) :=
  centralCup E l ≫ (𝟙 (E.letter l) ⊗ₘ (centralCup E r ⊗ₘ 𝟙 (E.letter l)))

/-- **The state of the pairs of labels over one pair of labels of `l ⊗ r`**: `(φψ ⊗ ψφ)` of the nested cup. -/
def centralOverOne (E : F.CentralMaps) {l r z : σ} (φ : E.letter l ⟶ E.letter z) (ψ : E.letter r ⟶ E.letter z) :
    (⟨[]⟩ : E.Diag) ⟶ ⟨[z, z]⟩ :=
  (show (⟨[]⟩ : E.Diag) ⟶ ⟨[l, r, r, l]⟩ from centralNested E l r) ≫
    (show (⟨[l, r, r, l]⟩ : E.Diag) ⟶ ⟨[z, z]⟩ from centralPairMap E φ ψ ⊗ₘ centralPairMap E ψ φ)

theorem centralOverOne_val {l r z : σ} (φ : E.letter l ⟶ E.letter z) (ψ : E.letter r ⟶ E.letter z) :
    (centralOverOne E φ ψ).1 =
      HMul.hMul (id (wordKron (HMul.hMul (F.mulGen z) (id (wordKron φ.1 ψ.1) :
            Matrix (F.word [z, z]) (F.word [l, r]) ℂ))
          (HMul.hMul (F.mulGen z) (id (wordKron ψ.1 φ.1) : Matrix (F.word [z, z]) (F.word [r, l]) ℂ))) :
          Matrix (F.word [z, z]) (F.word [l, r, r, l]) ℂ)
        (HMul.hMul (id (wordKron (F.wordProj [l]) (wordKron (HMul.hMul (F.mulGen r)ᴴ (F.unitGen r))
          (F.wordProj [l]))) : Matrix (F.word [l, r, r, l]) (F.word [l, l]) ℂ)
          (HMul.hMul (F.mulGen l)ᴴ (F.unitGen l))) := rfl

variable (C : E.Coords)

/-- The cup reads as the copying column. -/
theorem Coords.read_centralCup (b : σ) (x y : C.X b) :
    C.read [] [b, b] (centralCup E b) (x, (y, ())) () = if x = y then 1 else 0 := by
  rw [show C.read [] [b, b] (centralCup E b) =
      C.read [b] ([b] ++ [b]) ((FrobCodeFamily.CentralMaps.Diag.monoidalDagger E).adjoint (E.mul b)) *
        C.read [] [b] (E.unit b) from C.read_comp _ _, C.read_adjoint]
  rw [show C.read ([b] ++ [b]) [b] (E.mul b) = C.read [b, b] [b] (E.mul b) from rfl, C.read_mul, C.read_unit]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, sum_wordOf_cons,
    sum_wordOf_nil, wordOne_apply, wordTwo_apply, SymPlGH.Record.Direct.copyProduct,
    SymPlGH.Record.Direct.unitColumn, Matrix.of_apply, mul_one]
  rw [Fintype.sum_eq_single x (fun a ha => by simp [Ne.symm ha])]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The product of two indicator maps reads as the indicator of the pair. -/
theorem Coords.read_centralPairMap {l r z : σ} (φ : E.letter l ⟶ E.letter z) (ψ : E.letter r ⟶ E.letter z)
    {πl : C.X z → C.X l} {πr : C.X z → C.X r} (hφ : ∀ x i, C.entry φ x i = if πl x = i then 1 else 0)
    (hψ : ∀ x i, C.entry ψ x i = if πr x = i then 1 else 0) (x : C.X z) (i : C.X l) (j : C.X r) :
    C.read [l, r] [z] (centralPairMap E φ ψ) (x, ()) (i, (j, ())) = if πl x = i ∧ πr x = j then 1 else 0 := by
  rw [show C.read [l, r] [z] (centralPairMap E φ ψ) = C.read ([z] ++ [z]) [z] (E.mul z) *
      C.read ([l] ++ [r]) ([z] ++ [z]) (φ ⊗ₘ ψ) from C.read_comp _ _, C.read_kron,
    show C.read ([z] ++ [z]) [z] (E.mul z) = C.read [z, z] [z] (E.mul z) from rfl, C.read_mul]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, sum_wordOf_append,
    Fintype.sum_prod_type, sum_wordOf_cons, sum_wordOf_nil, Equiv.apply_symm_apply, wordOne_apply, wordTwo_apply,
    SymPlGH.Record.Direct.copyProduct, ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_eq_single x (fun a ha => Finset.sum_eq_zero fun b _ => by simp [ha])]
  rw [Fintype.sum_eq_single x (fun b hb => by simp [hb])]
  have e1 := hφ x i
  have e2 := hψ x j
  simp only [FrobCodeFamily.CentralMaps.Coords.entry] at e1 e2
  simp only [and_self, if_true]
  erw [e1, e2]
  by_cases h1 : πl x = i <;> by_cases h2 : πr x = j <;> simp [h1, h2]

set_option maxHeartbeats 1000000 in
/-- **The state over one pair reads as "one pair of labels"**: in coordinates, with `φ` and `ψ` read as the
indicators of `π_l` and `π_r`, the state `(φψ ⊗ ψφ)(nested cup)` is the indicator of `π i = π j`, `π = (π_l, π_r)`. -/
theorem Coords.read_centralOverOne {l r z : σ} (φ : E.letter l ⟶ E.letter z) (ψ : E.letter r ⟶ E.letter z)
    {πl : C.X z → C.X l} {πr : C.X z → C.X r} (hφ : ∀ x i, C.entry φ x i = if πl x = i then 1 else 0)
    (hψ : ∀ x i, C.entry ψ x i = if πr x = i then 1 else 0) (i j : C.X z) :
    C.read [] [z, z] (centralOverOne E φ ψ) (i, (j, ())) () = if πl i = πl j ∧ πr i = πr j then 1 else 0 := by
  have hrd : C.read [] [z, z] (centralOverOne E φ ψ) =
      HMul.hMul (id (wordKron (C.read [l, r] [z] (centralPairMap E φ ψ)) (C.read [r, l] [z] (centralPairMap E ψ φ))) :
          Matrix (wordOf C.X [z, z]) (wordOf C.X [l, r, r, l]) ℂ)
        (HMul.hMul (id (wordKron (1 : Matrix (wordOf C.X [l]) (wordOf C.X [l]) ℂ)
            (wordKron (C.read [] [r, r] (centralCup E r)) (1 : Matrix (wordOf C.X [l]) (wordOf C.X [l]) ℂ))) :
            Matrix (wordOf C.X [l, r, r, l]) (wordOf C.X [l, l]) ℂ)
          (C.read [] [l, l] (centralCup E l))) := by
    unfold centralOverOne centralNested
    rw [C.read_comp, C.read_comp]
    rw [show C.read [l, r, r, l] [z, z] (centralPairMap E φ ψ ⊗ₘ centralPairMap E ψ φ) =
        C.read ([l, r] ++ [r, l]) ([z] ++ [z]) (centralPairMap E φ ψ ⊗ₘ centralPairMap E ψ φ) from rfl, C.read_kron]
    rw [show C.read ((E.letter l).word ++ (E.letter l).word) [l, r, r, l]
        (𝟙 (E.letter l) ⊗ₘ (centralCup E r ⊗ₘ 𝟙 (E.letter l))) =
        C.read ([l] ++ ([] ++ [l])) ([l] ++ ([r, r] ++ [l])) (𝟙 (E.letter l) ⊗ₘ (centralCup E r ⊗ₘ 𝟙 (E.letter l)))
        from rfl, C.read_kron, C.read_kron]
    rw [show C.read [l] [l] (𝟙 (E.letter l)) = 1 from C.read_id [l]]
    rfl
  set A := (C.read [l, r] [z] (centralPairMap E φ ψ)).submatrix (wordOne C.X z).symm (wordTwo C.X l r).symm with hA
  set A' := (C.read [r, l] [z] (centralPairMap E ψ φ)).submatrix (wordOne C.X z).symm (wordTwo C.X r l).symm with hA'
  have eA : C.read [l, r] [z] (centralPairMap E φ ψ) = A.submatrix (wordOne C.X z) (wordTwo C.X l r) := by
    rw [hA, Matrix.submatrix_submatrix]; simp
  have eA' : C.read [r, l] [z] (centralPairMap E ψ φ) = A'.submatrix (wordOne C.X z) (wordTwo C.X r l) := by
    rw [hA', Matrix.submatrix_submatrix]; simp
  rw [hrd, eA, eA', wordKron_nestedCup_of _ _ _ (Coords.read_centralCup C l) (Coords.read_centralCup C r) rfl]
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, nestedColOf, Matrix.of_apply,
    Fintype.sum_prod_type, wordTwo_apply]
  simp only [hA, hA', Matrix.submatrix_apply]
  have k1 : ∀ a b, C.read [l, r] [z] (centralPairMap E φ ψ) ((wordOne C.X z).symm i) ((wordTwo C.X l r).symm (a, b)) =
      if πl i = a ∧ πr i = b then 1 else 0 := fun a b => Coords.read_centralPairMap C φ ψ hφ hψ i a b
  have k2 : ∀ c e, C.read [r, l] [z] (centralPairMap E ψ φ) ((wordOne C.X z).symm j) ((wordTwo C.X r l).symm (c, e)) =
      if πr j = c ∧ πl j = e then 1 else 0 := fun c e => Coords.read_centralPairMap C ψ φ hψ hφ j c e
  simp only [k1, k2]
  rw [Fintype.sum_eq_single (πl i) (fun a ha => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
    Finset.sum_eq_zero fun e _ => by simp [Ne.symm ha])]
  rw [Fintype.sum_eq_single (πr i) (fun b hb => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => by
    simp [Ne.symm hb])]
  rw [Fintype.sum_eq_single (πr i) (fun c hc => Finset.sum_eq_zero fun e _ => by simp [Ne.symm hc])]
  rw [Fintype.sum_eq_single (πl i) (fun e he => by simp [Ne.symm he])]
  by_cases h1 : πl i = πl j <;> by_cases h2 : πr i = πr j <;> simp [h1, h2, eq_comm]

set_option maxHeartbeats 1000000 in
/-- **The count over one point of the coarse classes, from identities of matrices**: two maps `φ_L, φ_R : a → b` and
two maps `ι_l : l → a`, `ι_r : r → a`, all keeping the units and the products; a state `p` of `a ⊗ a` with
`η_b^* m_b (φ_L ⊗ φ_R) = κ p^*` (`κ ≠ 0`), idempotent under the product of the pair, and a multiple `c^{-1}` of the
state over one pair of labels of `l ⊗ r` read through `ι_l, ι_r`. Then in coordinates the labels of `b` lie over the
pairs `(π_L x, π_R x)` of labels of `a`, with `κ` of them over each pair at one point `π₀ = (π_l, π_r)` and none over
the other pairs. -/
theorem Coords.read_pairCount_overOne {a b l r : σ} (φL φR : E.letter a ⟶ E.letter b)
    (huL : φL.1 * F.unitGen a = F.unitGen b)
    (hmL : φL.1 * F.mulGen a = F.mulGen b * (id (wordKron φL.1 φL.1) : Matrix (F.word [b, b]) (F.word [a, a]) ℂ))
    (huR : φR.1 * F.unitGen a = F.unitGen b)
    (hmR : φR.1 * F.mulGen a = F.mulGen b * (id (wordKron φR.1 φR.1) : Matrix (F.word [b, b]) (F.word [a, a]) ℂ))
    (ιl : E.letter l ⟶ E.letter a) (ιr : E.letter r ⟶ E.letter a)
    (hul : ιl.1 * F.unitGen l = F.unitGen a)
    (hml : ιl.1 * F.mulGen l = F.mulGen a * (id (wordKron ιl.1 ιl.1) : Matrix (F.word [a, a]) (F.word [l, l]) ℂ))
    (hur : ιr.1 * F.unitGen r = F.unitGen a)
    (hmr : ιr.1 * F.mulGen r = F.mulGen a * (id (wordKron ιr.1 ιr.1) : Matrix (F.word [a, a]) (F.word [r, r]) ℂ))
    {κ : ℂ} (hκ : κ ≠ 0) (p : Matrix (F.word [a, a]) (F.word []) ℂ)
    (hD : (F.unitGen b)ᴴ * F.mulGen b * (id (wordKron φL.1 φR.1) : Matrix (F.word [b, b]) (F.word [a, a]) ℂ) =
      κ • pᴴ)
    (hp : (id (wordKron (F.mulGen a) (F.mulGen a)) : Matrix (F.word [a, a]) (F.word [a, a, a, a]) ℂ) *
        (id (wordKron (F.wordProj [a]) (wordKron (F.crossGen a a) (F.wordProj [a]))) :
          Matrix (F.word [a, a, a, a]) (F.word [a, a, a, a]) ℂ) *
        (id (wordKron p p) : Matrix (F.word [a, a, a, a]) (F.word []) ℂ) = p)
    {c : ℂ} (hc : c ≠ 0)
    (hpc : p = c⁻¹ • HMul.hMul (id (wordKron (HMul.hMul (F.mulGen a) (id (wordKron ιl.1 ιr.1) :
            Matrix (F.word [a, a]) (F.word [l, r]) ℂ))
          (HMul.hMul (F.mulGen a) (id (wordKron ιr.1 ιl.1) : Matrix (F.word [a, a]) (F.word [r, l]) ℂ))) :
          Matrix (F.word [a, a]) (F.word [l, r, r, l]) ℂ) (wordNestedCup F l r)) :
    ∃ (πL πR : C.X b → C.X a) (π₀ : C.X a → C.X l × C.X r),
      (∀ x i, C.entry φL x i = if πL x = i then 1 else 0) ∧
      (∀ x i, C.entry φR x i = if πR x = i then 1 else 0) ∧
      (∀ x i, C.entry ιl x i = if (π₀ x).1 = i then 1 else 0) ∧
      (∀ x i, C.entry ιr x i = if (π₀ x).2 = i then 1 else 0) ∧
      ∀ i j, ((Finset.univ.filter fun x => πL x = i ∧ πR x = j).card : ℂ) = if π₀ i = π₀ j then κ else 0 := by
  classical
  obtain ⟨πl, hπl⟩ := C.read_algebraMap ιl (Diag.hom_ext hul) (Diag.hom_ext hml)
  obtain ⟨πr, hπr⟩ := C.read_algebraMap ιr (Diag.hom_ext hur) (Diag.hom_ext hmr)
  have hpv : (countState φL φR κ).1 = p := by
    rw [countState_val, hD, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, smul_smul,
      inv_mul_cancel₀ (star_ne_zero.mpr hκ), one_smul]
  have hp' : (λ_ (𝟙_ E.Diag)).inv ≫ (countState φL φR κ ⊗ₘ countState φL φR κ) ≫ E.pairProduct a =
      countState φL φR κ := by
    rw [leftUnitor_inv_unit, Category.id_comp]
    refine Diag.hom_ext ?_
    show (id (wordKron (F.mulGen a) (F.mulGen a)) : Matrix (F.word [a, a]) (F.word [a, a, a, a]) ℂ) *
        (id (wordKron (F.wordProj [a]) (wordKron (F.crossGen a a) (F.wordProj [a]))) :
          Matrix (F.word [a, a, a, a]) (F.word [a, a, a, a]) ℂ) *
        (id (wordKron (countState φL φR κ).1 (countState φL φR κ).1) :
          Matrix (F.word [a, a, a, a]) (F.word []) ℂ) = (countState φL φR κ).1
    rw [hpv]
    exact hp
  have hcs : countState φL φR κ = c⁻¹ • centralOverOne E ιl ιr := Diag.hom_ext (by
    rw [hpv, hpc, Diag.smul_val, centralOverOne_val, FrobCodeFamily.wordProj_single]
    rfl)
  obtain ⟨πL, πR, hL, hR, hcnt⟩ := C.read_pairCount_state φL φR (Diag.hom_ext huL) (Diag.hom_ext hmL)
    (Diag.hom_ext huR) (Diag.hom_ext hmR) κ (countState φL φR κ) (count_eq_smul_countState φL φR hκ)
  have hread : ∀ i j, C.read [] [a, a] (countState φL φR κ) ((wordTwo C.X a a).symm (i, j)) () =
      c⁻¹ * if πl i = πl j ∧ πr i = πr j then 1 else 0 := by
    intro i j
    rw [hcs, map_smul, Matrix.smul_apply, smul_eq_mul]
    exact congrArg _ (Coords.read_centralOverOne C ιl ιr hπl hπr i j)
  refine ⟨πL, πR, fun x => (πl x, πr x), hL, hR, hπl, hπr, fun i j => ?_⟩
  have hc1 : c⁻¹ = 1 := by
    rcases C.read_idempotentState (countState φL φR κ) hp' i i with h0 | h1
    · rw [hread i i, if_pos ⟨rfl, rfl⟩, mul_one] at h0
      exact absurd h0 (inv_ne_zero hc)
    · rw [hread i i, if_pos ⟨rfl, rfl⟩, mul_one] at h1
      exact h1
  rw [hcnt i j, hread i j, hc1, one_mul]
  by_cases h : πl i = πl j ∧ πr i = πr j
  · rw [if_pos h, if_pos (Prod.ext h.1 h.2), star_one, mul_one]
  · rw [if_neg h, if_neg (fun e => h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩), star_zero, mul_zero]

end GenericReading

section Coarse

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)

set_option quotPrecheck false

set_option hygiene false in
local notation "Zw" => centreWithProduct M xfer roots conj keep positive d hpc

set_option hygiene false in
local notation "Fj" => pairLoopsFamily M xfer roots conj keep positive d hpc lxfer

/-- The index of the centre in the family of the bundles of Lemma 15.67(a). -/
abbrev centreIdx : PartCIndex := Sum.inr (Sum.inl ())

/-- **The map `a = u^♮ u_∅ : 𝒪 → Z̲`** of the bundle of the centre (Lemma 15.58). -/
abbrev centreUnitMap : Matrix (Zw).B.L ((shoreFamily M).Tup bundleSort) ℂ :=
  (Zw).fl * unitBundleLift M xfer roots conj keep positive d hpc

/-- The inclusion of the functions of a coarse label wire in those of `𝒪`: `α ↦ α ⊗ 1` (`false`), `α ↦ 1 ⊗ α`
(`true`). -/
def coarseSlot : (b : Bool) → Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).X b) ℂ
  | false => slotIncl (C := fun i => (shoreFamily M).X (bundleSort i)) 0
  | true => slotIncl (C := fun i => (shoreFamily M).X (bundleSort i)) 1

/-- **The map from a coarse label wire to the bundle of the centre**: `a` on `α ⊗ 1` (`false`) or `1 ⊗ α` (`true`). -/
def centreCoarseLift (b : Bool) : Matrix (Zw).B.L ((shoreFamily M).X b) ℂ :=
  centreUnitMap M xfer roots conj keep positive d hpc * coarseSlot M b

include lxfer in
/-- The coarse label wires pass `a`, as maps of carriers (Lemma 15.58). -/
theorem centreUnitMap_hom :
    CodeFamily.Carrier.Hom (tupCarrier (shoreFamily M) bundleSort)
      (bundleCodeCarrier M xfer roots conj keep positive d (Zw).B)
      (centreUnitMap M xfer roots conj keep positive d hpc) :=
  bundleUnitMap_hom M xfer roots conj keep positive d lxfer (Zw)

include lxfer in
set_option maxHeartbeats 1000000 in
/-- **(A3) for the coarse label wires**: every coarse label wire passes the map from a coarse label wire. -/
theorem centreCoarseLift_natural_coarse (b s : Bool) (x y : (shoreFamily M).X s) :
    passageBlock ((bundleCodeCarrier M xfer roots conj keep positive d (Zw).B).pass s) x y *
        centreCoarseLift M xfer roots conj keep positive d hpc b =
      centreCoarseLift M xfer roots conj keep positive d hpc b * passageBlock ((shoreFamily M).cross s b) x y := by
  have h1 := centreUnitMap_hom M xfer roots conj keep positive d hpc lxfer s x y
  have ht : (tupCarrier (shoreFamily M) bundleSort).pass s =
      (cablePass fun i => (shoreFamily M).cross (bundleSort i) s)ᴴ := rfl
  rw [ht] at h1
  unfold centreCoarseLift
  cases b
  · have h2 := cablePass_adj_slotIncl_zero (fun i => (shoreFamily M).cross (bundleSort i) s)
      (fun c => ((shoreFamily M).magic (bundleSort 1) s).columnSum c) x y
    have ho : ((shoreFamily M).cross (bundleSort 0) s)ᴴ = (shoreFamily M).cross s false :=
      ((shoreFamily M).opposite false s).symm
    rw [ho] at h2
    show _ * (_ * _) = (_ * _) * _
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc]
    erw [h2]
    simp only [Matrix.mul_assoc]
    rfl
  · have h2 := cablePass_adj_slotIncl_one (fun i => (shoreFamily M).cross (bundleSort i) s)
      (fun c => ((shoreFamily M).magic (bundleSort 0) s).columnSum c) x y
    have ho : ((shoreFamily M).cross (bundleSort 1) s)ᴴ = (shoreFamily M).cross s true :=
      ((shoreFamily M).opposite true s).symm
    rw [ho] at h2
    show _ * (_ * _) = (_ * _) * _
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc]
    erw [h2]
    simp only [Matrix.mul_assoc]
    rfl

include lxfer in
set_option maxHeartbeats 1000000 in
/-- **(A3) for the bundles**: every bundle passes the map from a coarse label wire. -/
theorem centreCoarseLift_natural_bundle (b : Bool) (t : PartCIndex)
    (x y : (partCFamily M xfer roots conj keep positive d hpc t).B.L) :
    passageBlock (bundleCross M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc t).B
        (Zw).B) x y * centreCoarseLift M xfer roots conj keep positive d hpc b =
      centreCoarseLift M xfer roots conj keep positive d hpc b *
        passageBlock ((bundleCodeCarrier M xfer roots conj keep positive d
          (partCFamily M xfer roots conj keep positive d hpc t).B).pass b)ᴴ x y := by
  have hX := bundleCross_unitMap M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) centreIdx t
  have hTu := (Corner.bundleCross_unitary M xfer roots conj keep positive d (Zw).B
    (partCFamily M xfer roots conj keep positive d hpc t).B lxfer).1
  have hτu : bundleTauPair M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc t).B *
      (bundleTauPair M xfer roots conj keep positive d
        (partCFamily M xfer roots conj keep positive d hpc t).B)ᴴ = 1 := by
    rw [bundleTauPair_eq M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc) t]
    exact framePassage_mul_adj _
  have hXi := adj_of_intertwine _ _ _ _ hX hTu hτu
  rw [← bundleCross_opposite M xfer roots conj keep positive d hpc lxfer] at hXi
  have hb := passageBlock_natural_of hXi x y
  rw [bundleTauPair_eq M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc) t] at hb
  unfold centreCoarseLift
  cases b
  · have h2 := cablePass_adj_slotIncl_zero
      (fun i => (bundleCodeCarrier M xfer roots conj keep positive d
        (partCFamily M xfer roots conj keep positive d hpc t).B).pass (bundleSort i))
      (fun c => ((bundleCodeCarrier M xfer roots conj keep positive d
        (partCFamily M xfer roots conj keep positive d hpc t).B).magic (bundleSort 1)).columnSum c) x y
    show _ * (_ * _) = (_ * _) * _
    rw [← Matrix.mul_assoc]
    erw [hb]
    rw [Matrix.mul_assoc]
    erw [h2]
    simp only [Matrix.mul_assoc]
    rfl
  · have h2 := cablePass_adj_slotIncl_one
      (fun i => (bundleCodeCarrier M xfer roots conj keep positive d
        (partCFamily M xfer roots conj keep positive d hpc t).B).pass (bundleSort i))
      (fun c => ((bundleCodeCarrier M xfer roots conj keep positive d
        (partCFamily M xfer roots conj keep positive d hpc t).B).magic (bundleSort 0)).columnSum c) x y
    show _ * (_ * _) = (_ * _) * _
    rw [← Matrix.mul_assoc]
    erw [hb]
    rw [Matrix.mul_assoc]
    erw [h2]
    simp only [Matrix.mul_assoc]
    rfl

/-- The column of the map from a coarse label wire at a label. -/
theorem centreCoarseLift_col (b : Bool) (x : (shoreFamily M).X b) :
    (fun h => centreCoarseLift M xfer roots conj keep positive d hpc b h x) =
      centreUnitMap M xfer roots conj keep positive d hpc *ᵥ (fun t => coarseSlot M b t x) := by
  funext h
  simp only [centreCoarseLift, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- The slot inclusion keeps the constant function. -/
theorem coarseSlot_ones (b : Bool) (t : (shoreFamily M).Tup bundleSort) : ∑ l, coarseSlot M b t l = 1 := by
  cases b <;> simp [coarseSlot, slotIncl]

/-- **(A1) The map from a coarse label wire keeps the units.** -/
theorem centreCoarseLift_unit (b : Bool) :
    centreCoarseLift M xfer roots conj keep positive d hpc b *
      SymPlGH.Record.Direct.unitColumn ((shoreFamily M).X b) = (Zw).code.η := by
  ext h u
  simp only [centreCoarseLift, BundleWithProduct.code, bundleUnitVec, SymPlGH.Record.Direct.unitColumn,
    Matrix.mul_apply, Matrix.of_apply,
    Matrix.mulVec, dotProduct, mul_one, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, coarseSlot_ones, mul_one]

/-- `a` is a map of right modules over `𝒪`: `a (α · β) = a(α) · β` (Lemma 15.58). -/
theorem centreUnitMap_listRight (β : (shoreFamily M).Tup bundleSort → ℂ) :
    centreUnitMap M xfer roots conj keep positive d hpc * listRight (shoreFamily M) bundleSort β =
      HMul.hMul (α := Matrix (Zw).B.L (Zw).B.L ℂ) (β := Matrix (Zw).B.L ((shoreFamily M).Tup bundleSort) ℂ)
        (γ := Matrix (Zw).B.L ((shoreFamily M).Tup bundleSort) ℂ) ((Zw).B.base.Λ.bim.r β)
        (centreUnitMap M xfer roots conj keep positive d hpc) := by
  have hu0 : IsLiftedVector (unitBundle M xfer roots conj keep positive d hpc).base
      ((unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => 1)
      (unitBundleLift M xfer roots conj keep positive d hpc) :=
    (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  rw [unitRange_incl_ones M xfer roots conj keep positive d hpc] at hu0
  exact ((liftedVector_of_lift (Zw).hfl hu0).1 β).2

/-- The product of two slot indicators. -/
theorem coarseSlot_mul (b : Bool) (x y : (shoreFamily M).X b) :
    (fun t => coarseSlot M b t x * coarseSlot M b t y) = if x = y then (fun t => coarseSlot M b t x) else 0 := by
  funext t
  cases b <;> by_cases h : x = y <;> simp [coarseSlot, slotIncl, h] <;> grind

set_option maxHeartbeats 1000000 in
/-- **(A2) The map from a coarse label wire is a homomorphism of the products.** -/
theorem centreCoarseLift_mul (b : Bool) :
    centreCoarseLift M xfer roots conj keep positive d hpc b * SymPlGH.Record.Direct.copyProduct ((shoreFamily M).X b) =
      (show Matrix (Zw).B.L ((Zw).B.L × (Zw).B.L) ℂ from (Zw).code.m) *
        (centreCoarseLift M xfer roots conj keep positive d hpc b ⊗ₖ
          centreCoarseLift M xfer roots conj keep positive d hpc b) := by
  set φ := centreCoarseLift M xfer roots conj keep positive d hpc b with hφ
  set a := centreUnitMap M xfer roots conj keep positive d hpc with ha
  have hM := shoreFamily_mixedLiteral (M := M)
  have key : ∀ x y : (shoreFamily M).X b,
      (show Matrix (Zw).B.L ((Zw).B.L × (Zw).B.L) ℂ from (Zw).code.m) *ᵥ (fun p => φ p.1 x * φ p.2 y) =
      if x = y then (fun h => φ h x) else 0 := by
    intro x y
    have hx := centreCoarseLift_col M xfer roots conj keep positive d hpc b x
    have hy := centreCoarseLift_col M xfer roots conj keep positive d hpc b y
    have e : (fun p : (Zw).B.L × (Zw).B.L => φ p.1 x * φ p.2 y) =
        fun p => (a *ᵥ fun t => coarseSlot M b t x) p.1 * (a *ᵥ fun t => coarseSlot M b t y) p.2 := by
      rw [← hx, ← hy]
    have hact := (bundle_unitMap_actions M xfer roots conj keep positive d
      (partCFamily M xfer roots conj keep positive d hpc) centreIdx (fun t => coarseSlot M b t y)
      (a *ᵥ fun t => coarseSlot M b t x)).2
    rw [e]
    erw [hact]
    rw [Matrix.mulVec_mulVec]
    have hl := centreUnitMap_listRight M xfer roots conj keep positive d hpc (fun t => coarseSlot M b t y)
    erw [← hl]
    rw [← Matrix.mulVec_mulVec, listRight_mulVec_copy hM, coarseSlot_mul]
    split_ifs
    · exact hx.symm
    · exact Matrix.mulVec_zero _
  ext h ⟨x, y⟩
  have k := congrFun (key x y) h
  simp only [Matrix.mulVec, dotProduct] at k
  simp only [Matrix.mul_apply, SymPlGH.Record.Direct.copyProduct, Matrix.kroneckerMap_apply, mul_ite, mul_one,
    mul_zero, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
  simp only [true_and]
  rw [Fintype.sum_prod_type] at k
  simp only at k
  refine Eq.trans ?_ k.symm
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

/-- **The map from a coarse label wire to the bundle of the centre, on the words of the family.** -/
def centreCoarseWord (b : Bool) :
    Matrix ((Fj).word [centreSort]) ((Fj).word [Sum.inl b]) ℂ :=
  oneWordMap (Fj) (s := Sum.inl b) (s' := centreSort) (centreCoarseLift M xfer roots conj keep positive d hpc b)

theorem pairLoopsFamily_P_coarse (b : Bool) : ((Fj).code (Sum.inl b)).P = 1 := rfl

/-- **(A0) The map from a coarse label wire is cut by the identities of its words.** -/
theorem centreCoarseWord_cut (b : Bool) :
    HMul.hMul ((Fj).wordProj [centreSort]) (centreCoarseWord M xfer roots conj keep positive d hpc lxfer b) =
        centreCoarseWord M xfer roots conj keep positive d hpc lxfer b ∧
      HMul.hMul (centreCoarseWord M xfer roots conj keep positive d hpc lxfer b) ((Fj).wordProj [Sum.inl b]) =
        centreCoarseWord M xfer roots conj keep positive d hpc lxfer b := by
  rw [wordProj_single_of_one _ (pairLoopsFamily_P_centre M xfer roots conj keep positive d hpc lxfer),
    wordProj_single_of_one _ (pairLoopsFamily_P_coarse M xfer roots conj keep positive d hpc lxfer b)]
  exact ⟨Matrix.one_mul _, Matrix.mul_one _⟩

/-- **(A1) The map from a coarse label wire keeps the units, on the words.** -/
theorem centreCoarseWord_unit (b : Bool) :
    HMul.hMul (centreCoarseWord M xfer roots conj keep positive d hpc lxfer b) ((Fj).unitGen (Sum.inl b)) =
      (Fj).unitGen centreSort :=
  oneWordMap_mul_unitGen _ (pairLoopsFamily_P_coarse M xfer roots conj keep positive d hpc lxfer b)
    (pairLoopsFamily_P_centre M xfer roots conj keep positive d hpc lxfer) _
    (centreCoarseLift_unit M xfer roots conj keep positive d hpc b)

/-- **(A2) The map from a coarse label wire is a homomorphism of the products, on the words.** -/
theorem centreCoarseWord_mul (b : Bool) :
    HMul.hMul (centreCoarseWord M xfer roots conj keep positive d hpc lxfer b) ((Fj).mulGen (Sum.inl b)) =
      HMul.hMul ((Fj).mulGen centreSort)
        (id (wordKron (centreCoarseWord M xfer roots conj keep positive d hpc lxfer b)
          (centreCoarseWord M xfer roots conj keep positive d hpc lxfer b)) :
          Matrix ((Fj).word [centreSort, centreSort]) ((Fj).word [Sum.inl b, Sum.inl b]) ℂ) :=
  oneWordMap_mul_mulGen _ (pairLoopsFamily_P_coarse M xfer roots conj keep positive d hpc lxfer b)
    (pairLoopsFamily_P_centre M xfer roots conj keep positive d hpc lxfer) _
    (centreCoarseLift_mul M xfer roots conj keep positive d hpc b)

set_option maxHeartbeats 2000000 in
/-- **(A3) Every code of the family passes the map from a coarse label wire.** -/
theorem centreCoarseWord_natural (b : Bool) (a : Bool ⊕ PartCIndex) :
    (Fj).crossWord a [centreSort] *
        (id (wordKron ((Fj).projGen a) (centreCoarseWord M xfer roots conj keep positive d hpc lxfer b)) :
          Matrix ((Fj).word (a :: [centreSort])) ((Fj).word (a :: [Sum.inl b])) ℂ) =
      wordKron (centreCoarseWord M xfer roots conj keep positive d hpc lxfer b) ((Fj).projGen a) *
        (Fj).crossWord a [Sum.inl b] :=
  oneWordMap_natural _ (pairLoopsFamily_P_coarse M xfer roots conj keep positive d hpc lxfer b)
    (pairLoopsFamily_P_centre M xfer roots conj keep positive d hpc lxfer) _
    (fun a' x y => match a' with
      | Sum.inl s => centreCoarseLift_natural_coarse M xfer roots conj keep positive d hpc lxfer b s x y
      | Sum.inr t => centreCoarseLift_natural_bundle M xfer roots conj keep positive d hpc lxfer b t x y) a

/-- **The insertions of the centre in `J` and the maps from the coarse label wires to the bundle of the centre, as
central maps of the family** (`inl true`, `inl false`: the left and right insertions; `inr b`: the coarse label wire
`b`). -/
def centreCoarseCentral : (Fj).CentralMaps where
  ι := Bool ⊕ Bool
  src g := match g with
    | Sum.inl _ => [centreSort]
    | Sum.inr b => [Sum.inl b]
  tgt g := match g with
    | Sum.inl _ => [pairLoopsSort true]
    | Sum.inr _ => [centreSort]
  mat g := match g with
    | Sum.inl true => centreLeftWord M xfer roots conj keep positive d hpc lxfer
    | Sum.inl false => centreRightWord M xfer roots conj keep positive d hpc lxfer
    | Sum.inr b => centreCoarseWord M xfer roots conj keep positive d hpc lxfer b
  cut_left g := match g with
    | Sum.inl true => (centreLeftWord_cut M xfer roots conj keep positive d hpc lxfer).1
    | Sum.inl false => (centreRightWord_cut M xfer roots conj keep positive d hpc lxfer).1
    | Sum.inr b => (centreCoarseWord_cut M xfer roots conj keep positive d hpc lxfer b).1
  cut_right g := match g with
    | Sum.inl true => (centreLeftWord_cut M xfer roots conj keep positive d hpc lxfer).2
    | Sum.inl false => (centreRightWord_cut M xfer roots conj keep positive d hpc lxfer).2
    | Sum.inr b => (centreCoarseWord_cut M xfer roots conj keep positive d hpc lxfer b).2
  natural a g := match g with
    | Sum.inl true => centreLeftWord_natural M xfer roots conj keep positive d hpc lxfer a
    | Sum.inl false => centreRightWord_natural M xfer roots conj keep positive d hpc lxfer a
    | Sum.inr b => centreCoarseWord_natural M xfer roots conj keep positive d hpc lxfer b a

/-! ### The map `a = u^♮ u_∅` of a bundle with a product -/

/-- `a = u^♮ u_∅` of a bundle is a map of right modules over `𝒪`. -/
theorem bundleUnitMap_listRight (W : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc) (β : (shoreFamily M).Tup bundleSort → ℂ) :
    W.fl * unitBundleLift M xfer roots conj keep positive d hpc * listRight (shoreFamily M) bundleSort β =
      HMul.hMul (α := Matrix W.B.L W.B.L ℂ) (β := Matrix W.B.L ((shoreFamily M).Tup bundleSort) ℂ)
        (γ := Matrix W.B.L ((shoreFamily M).Tup bundleSort) ℂ) (W.B.base.Λ.bim.r β)
        (W.fl * unitBundleLift M xfer roots conj keep positive d hpc) := by
  have hu0 : IsLiftedVector (unitBundle M xfer roots conj keep positive d hpc).base
      ((unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => 1)
      (unitBundleLift M xfer roots conj keep positive d hpc) :=
    (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  rw [unitRange_incl_ones M xfer roots conj keep positive d hpc] at hu0
  exact ((liftedVector_of_lift W.hfl hu0).1 β).2

/-- **`a = u^♮ u_∅` of a bundle is multiplicative** (Lemma 15.58): `m̲ (a(α) ⊗ a(β)) = a(α β)`. -/
theorem bundleUnitMap_mulVec (W : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc) (α β : (shoreFamily M).Tup bundleSort → ℂ) :
    (W.ml * W.Uᴴ) *ᵥ (fun p => ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 *
        ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ β) p.2) =
      (W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun t => α t * β t := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hact := (bundle_unitMap_actions M xfer roots conj keep positive d (fun _ : Unit => W) () β
    ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α)).2
  erw [hact]
  rw [Matrix.mulVec_mulVec]
  have hl := bundleUnitMap_listRight M xfer roots conj keep positive d hpc W β
  erw [← hl]
  rw [← Matrix.mulVec_mulVec, listRight_mulVec_copy hM]

/-- **`a = u^♮ u_∅` of a bundle is multiplicative**, as matrices: `m̲ (a ⊗ a) = a m_𝒪`. -/
theorem bundleUnitMap_mul (W : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc) :
    (W.ml * W.Uᴴ) * ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) ⊗ₖ
        (W.fl * unitBundleLift M xfer roots conj keep positive d hpc)) =
      (W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *
        SymPlGH.Record.Direct.copyProduct ((shoreFamily M).Tup bundleSort) := by
  set a := W.fl * unitBundleLift M xfer roots conj keep positive d hpc with ha
  ext h ⟨t, t'⟩
  have k := congrFun (bundleUnitMap_mulVec M xfer roots conj keep positive d hpc W (Pi.single t 1)
    (Pi.single t' 1)) h
  simp only [Matrix.mulVec_single_one] at k
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at k
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    SymPlGH.Record.Direct.copyProduct]
  refine (Eq.trans ?_ k).trans ?_
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.col_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, ha]
  · by_cases htt : t = t'
    · subst htt
      simp [Pi.single_apply, ha]
    · rw [Finset.sum_eq_zero fun z _ => by simp [Pi.single_apply]; grind]
      rw [Finset.sum_eq_zero fun z _ => by simp; grind]

/-! ### The bundle of the unit object is `𝒪` -/

set_option hygiene false in
local notation "U₁" => unitBundle M xfer roots conj keep positive d hpc

set_option hygiene false in
local notation "u₀" => unitBundleLift M xfer roots conj keep positive d hpc

set_option hygiene false in
local notation "W₀" => unitWithProduct M xfer roots conj keep positive d hpc

include lxfer in
/-- **The lift `u_∅ : 𝒪 → X̲_∅` is a multiple of a coisometry**: `u_∅ u_∅^* = c`, `c ≥ 0` real (`u_∅ = κ ρ^*` with
`ρ^* ρ = ν`). -/
theorem unitLift_mul_adj : ∃ c : ℝ, u₀ * (u₀)ᴴ = (c : ℂ) • 1 := by
  obtain ⟨κ, hκ⟩ := unitLift_eq M xfer roots conj keep positive d hpc lxfer
  have hU := ((bundles_lemma M xfer roots conj keep positive d hpc lxfer).1 (U₁)).1.1
  obtain ⟨hreal, -⟩ := hU
  have hg := hreal.2.1
  have hR : realUnitPow M bundleSort pc (wordLen (U₁).X.word) *
      (realUnitPow M bundleSort pc (wordLen (U₁).X.word))ᴴ = 1 := by
    show realUnitPow M bundleSort pc 0 * (realUnitPow M bundleSort pc 0)ᴴ = 1
    ext ⟨a, u⟩ ⟨a', u'⟩
    cases u; cases u'
    simp [realUnitPow, Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply]
  refine ⟨Complex.normSq κ * placeScale pair (U₁).X.word, ?_⟩
  rw [hκ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (bundleReal _ _ _ _ _ _ _ _ _ _ _ _),
    hR, Matrix.one_mul, hg, smul_smul, smul_smul]
  congr 1
  rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, mul_comm (starRingEnd ℂ κ)]
  rfl

/-- The unit of the unit bundle has the identity as its lift. -/
theorem unitWithProduct_fl : (W₀).fl = (1 : Matrix (U₁).L (U₁).L ℂ) :=
  isLiftOf_unique hpc (W₀).hfl (isLiftOf_one_lift _)

/-- With the copying product, the right multiplication by `β` on `𝒪` is the diagonal matrix of `β`. -/
theorem listRight_eq_diagonal (β : (shoreFamily M).Tup bundleSort → ℂ) :
    listRight (shoreFamily M) bundleSort β = Matrix.diagonal β := by
  have hM := shoreFamily_mixedLiteral (M := M)
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [listRight_mulVec_copy hM, Matrix.mulVec_single_one]
  funext g
  simp [Matrix.diagonal_apply, Pi.single_apply]

/-- A matrix commuting with every diagonal matrix is diagonal. -/
theorem eq_diagonal_of_comm {T : Type} [Fintype T] [DecidableEq T] (Q : Matrix T T ℂ)
    (h : ∀ β : T → ℂ, Q * Matrix.diagonal β = Matrix.diagonal β * Q) : Q = Matrix.diagonal fun t => Q t t := by
  ext t t'
  have e := congrFun (congrFun (h (Pi.single t' 1)) t) t'
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.single_apply] at e
  by_cases htt : t = t'
  · subst htt; simp
  · simp [htt] at e
    simp [Matrix.diagonal_apply, htt, e]

include lxfer in
/-- **`u_∅^* u_∅` is diagonal on `𝒪`**: it commutes with the multiplications. -/
theorem unitLift_adj_mul_diagonal {c : ℝ} (hc : (c : ℂ) ≠ 0) (h : u₀ * (u₀)ᴴ = (c : ℂ) • 1) :
    (u₀)ᴴ * u₀ = Matrix.diagonal fun t => ((u₀)ᴴ * u₀) t t := by
  have hu0 : IsLiftedVector (U₁).base ((U₁).X.inclᴴ *ᵥ fun _ => 1) (u₀) :=
    (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  set r : ((shoreFamily M).Tup bundleSort → ℂ) → Matrix (U₁).L (U₁).L ℂ := (U₁).base.Λ.bim.r with hrdef
  have hr : ∀ β, u₀ * Matrix.diagonal β = r β * u₀ := fun β => by
    rw [← listRight_eq_diagonal]; exact (hu0.1 β).2
  have hr' : ∀ β, r β = (c : ℂ)⁻¹ • (u₀ * Matrix.diagonal β * (u₀)ᴴ) := fun β => by
    rw [hr β, Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine eq_diagonal_of_comm _ fun β => ?_
  have e1 : Matrix.diagonal β = (Matrix.diagonal (star β))ᴴ := by
    rw [Matrix.diagonal_conjTranspose, star_star]
  calc (u₀)ᴴ * u₀ * Matrix.diagonal β = (u₀)ᴴ * (r β * u₀) := by rw [Matrix.mul_assoc, hr]
    _ = (u₀)ᴴ * ((r (star β))ᴴ * u₀) := by
        rw [hr' β, hr' (star β), Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, ← e1, star_inv₀, Complex.star_def, Complex.conj_ofReal,
          Matrix.mul_assoc]
    _ = Matrix.diagonal β * ((u₀)ᴴ * u₀) := by
        rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, ← hr, Matrix.conjTranspose_mul, ← e1,
          Matrix.mul_assoc]

/-- The copying column of `𝒪 ⊗ 𝒪`, `m_𝒪^* 𝟙 = Σ_t e_t ⊗ e_t`. -/
def coarseDiag : Matrix ((shoreFamily M).Tup bundleSort × (shoreFamily M).Tup bundleSort) Unit ℂ :=
  Matrix.of fun p _ => if p.1 = p.2 then 1 else 0

theorem copyProduct_adj_diagonal (q' : (shoreFamily M).Tup bundleSort → ℂ) :
    (SymPlGH.Record.Direct.copyProduct ((shoreFamily M).Tup bundleSort))ᴴ * Matrix.diagonal q' *
        (Matrix.of fun (_ : (shoreFamily M).Tup bundleSort) (_ : Unit) => (1 : ℂ)) =
      (Matrix.diagonal q' ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) *
        coarseDiag M := by
  ext ⟨t, t'⟩ u
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, SymPlGH.Record.Direct.copyProduct, Matrix.diagonal_apply,
    Matrix.of_apply, coarseDiag, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases h : t = t'
  · subst h; simp
  · have hx : ∀ x, ¬ (t = x ∧ t' = x) := fun x hx => h (hx.1.trans hx.2.symm)
    simp [h, hx]

set_option hygiene false in
local notation "aZ" => centreUnitMap M xfer roots conj keep positive d hpc

set_option hygiene false in
local notation "m0" => unitMulL M xfer roots conj keep positive d hpc

set_option hygiene false in
local notation "one𝒪" => (Matrix.of fun (_ : (shoreFamily M).Tup bundleSort) (_ : Unit) => (1 : ℂ))

set_option hygiene false in
local notation "Q₀" => (unitBundleLift M xfer roots conj keep positive d hpc)ᴴ *
  unitBundleLift M xfer roots conj keep positive d hpc

/-- The unit of the unit bundle, on `𝒪`: `u̲₀ = u_∅ 𝟙`. -/
theorem unitEtaL_eq : unitEtaL M xfer roots conj keep positive d hpc = u₀ * one𝒪 := by
  unfold unitEtaL
  rw [code_eta_eq, unitWithProduct_fl, Matrix.one_mul]
  ext l u
  simp [unitLiftCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- `u_∅` is multiplicative into the bundled product of the unit bundle. -/
theorem unitMulL_mul : (m0) * (u₀ ⊗ₖ u₀) = u₀ * SymPlGH.Record.Direct.copyProduct ((shoreFamily M).Tup bundleSort) := by
  have k := bundleUnitMap_mul M xfer roots conj keep positive d hpc (W₀)
  rw [unitWithProduct_fl, Matrix.one_mul] at k
  exact k

set_option maxHeartbeats 2000000 in
include lxfer in
/-- **The class state through `a`**: if `u_∅ u_∅^* = c ≠ 0`, the unit of the equal-labels part of `Z̲ ⊗ Z̲` is
`c^{-1} (a ⊗ a) m_𝒪^* 𝟙`, `a = u^♮ u_∅ : 𝒪 → Z̲`: the two pairs of labels lie over one point of `𝒪`. -/
theorem centreClassCol_eq_coarse {c : ℝ} (hc : (c : ℂ) ≠ 0) (h : u₀ * (u₀)ᴴ = (c : ℂ) • 1) :
    centreClassCol M xfer roots conj keep positive d hpc = (c : ℂ)⁻¹ • ((aZ ⊗ₖ aZ) * coarseDiag M) := by
  have hm := unitMulL_mul M xfer roots conj keep positive d hpc
  have hfl : (Zw).fl = (c : ℂ)⁻¹ • (aZ * (u₀)ᴴ) := by
    rw [Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hQ := unitLift_adj_mul_diagonal M xfer roots conj keep positive d hpc lxfer hc h
  have haQ : aZ * (Q₀) = (c : ℂ) • aZ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc u₀, h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  have s1 : (Zw).fl ⊗ₖ (Zw).fl = ((c : ℂ)⁻¹ * (c : ℂ)⁻¹) • ((aZ ⊗ₖ aZ) * ((u₀)ᴴ ⊗ₖ (u₀)ᴴ)) := by
    rw [hfl, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.mul_kronecker_mul]
  have s2 : ((u₀)ᴴ ⊗ₖ (u₀)ᴴ) * (m0)ᴴ =
      (SymPlGH.Record.Direct.copyProduct ((shoreFamily M).Tup bundleSort))ᴴ * (u₀)ᴴ := by
    rw [← Matrix.conjTranspose_kronecker, ← Matrix.conjTranspose_mul, hm, Matrix.conjTranspose_mul]
  have s3 : (SymPlGH.Record.Direct.copyProduct ((shoreFamily M).Tup bundleSort))ᴴ * (u₀)ᴴ * (u₀ * one𝒪) =
      ((Q₀) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) * coarseDiag M := by
    rw [show (SymPlGH.Record.Direct.copyProduct ((shoreFamily M).Tup bundleSort))ᴴ * (u₀)ᴴ * (u₀ * one𝒪) =
        (SymPlGH.Record.Direct.copyProduct ((shoreFamily M).Tup bundleSort))ᴴ * (Q₀) * one𝒪 by
      simp only [Matrix.mul_assoc]]
    have e := copyProduct_adj_diagonal M (fun t => (Q₀) t t)
    rw [← hQ] at e
    exact e
  have s4 : (aZ ⊗ₖ aZ) * ((Q₀) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) =
      (c : ℂ) • (aZ ⊗ₖ aZ) := by
    rw [← Matrix.mul_kronecker_mul aZ (Q₀) aZ (1 : Matrix ((shoreFamily M).Tup bundleSort)
      ((shoreFamily M).Tup bundleSort) ℂ), haQ, Matrix.mul_one, Matrix.smul_kronecker]
  have hgoal : centreFrobCol M xfer roots conj keep positive d hpc =
      (c : ℂ)⁻¹ • ((aZ ⊗ₖ aZ) * coarseDiag M) := by
    unfold centreFrobCol
    rw [show unitFrobElement M xfer roots conj keep positive d hpc =
      (m0)ᴴ * unitEtaL M xfer roots conj keep positive d hpc from rfl, unitEtaL_eq, s1, Matrix.smul_mul]
    rw [Matrix.mul_assoc (aZ ⊗ₖ aZ), ← Matrix.mul_assoc ((u₀)ᴴ ⊗ₖ (u₀)ᴴ), s2, s3,
      ← Matrix.mul_assoc, s4, Matrix.smul_mul, smul_smul]
    congr 1
    field_simp
  rw [centreClassCol_eq_frob]
  exact hgoal

/-! ### The two coarse readings together -/

/-- The point of `𝒪` of a pair of coarse classes, as a column: `J t (l, r) = [t = (l, r)]`. -/
def coarsePairCol : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).X false × (shoreFamily M).X true) ℂ :=
  Matrix.of fun t p => if (t 0 = p.1 ∧ t 1 = p.2) then 1 else 0

/-- The same with the two coarse classes in the other order. -/
def coarsePairCol' : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).X true × (shoreFamily M).X false) ℂ :=
  Matrix.of fun t p => if (t 1 = p.1 ∧ t 0 = p.2) then 1 else 0

/-- The nested copying column on `(𝒞_L ⊗ 𝒞_R) ⊗ (𝒞_R ⊗ 𝒞_L)`. -/
def coarseNested :
    Matrix (((shoreFamily M).X false × (shoreFamily M).X true) × ((shoreFamily M).X true × (shoreFamily M).X false))
      Unit ℂ :=
  Matrix.of fun p _ => if (p.1.1 = p.2.2 ∧ p.1.2 = p.2.1) then 1 else 0

theorem tup_eq_iff (t t' : (shoreFamily M).Tup bundleSort) : t = t' ↔ t 0 = t' 0 ∧ t 1 = t' 1 :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun e => funext fun i => by fin_cases i; exacts [e.1, e.2]⟩

theorem coarsePair_nested : (coarsePairCol M ⊗ₖ coarsePairCol' M) * coarseNested M = coarseDiag M := by
  ext ⟨t, t'⟩ u
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, coarsePairCol, coarsePairCol', coarseNested, coarseDiag,
    Matrix.of_apply, Fintype.sum_prod_type, tup_eq_iff M t t', ite_and, mul_ite, ite_mul, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero,
    Finset.sum_ite_irrel]

/-- **The product of the two coarse readings is `a` on the points of `𝒪`**: `m_Z (ι_L ⊗ ι_R) = a J`. -/
theorem centreCoarse_pair :
    (show Matrix (Zw).B.L ((Zw).B.L × (Zw).B.L) ℂ from (Zw).ml * (Zw).Uᴴ) *
        (centreCoarseLift M xfer roots conj keep positive d hpc false ⊗ₖ
          centreCoarseLift M xfer roots conj keep positive d hpc true) =
      centreUnitMap M xfer roots conj keep positive d hpc * coarsePairCol M := by
  have k := bundleUnitMap_mul M xfer roots conj keep positive d hpc (Zw)
  unfold centreCoarseLift
  rw [Matrix.mul_kronecker_mul, ← Matrix.mul_assoc]
  erw [k]
  rw [Matrix.mul_assoc]
  congr 1
  ext t ⟨l, r⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, SymPlGH.Record.Direct.copyProduct, coarseSlot, slotIncl,
    coarsePairCol, Matrix.of_apply, Fintype.sum_prod_type, ite_and, mul_ite, ite_mul, one_mul, mul_one, zero_mul,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero,
    Finset.sum_ite_irrel]
  rw [Fintype.sum_eq_single t (fun x hx => Finset.sum_eq_zero fun y _ => by simp [hx])]
  rw [Fintype.sum_eq_single t (fun y hy => by simp [hy])]
  by_cases e1 : t 0 = l <;> by_cases e2 : t 1 = r <;> simp [e1, e2]

/-- The same in the other order: `m_Z (ι_R ⊗ ι_L) = a J′`. -/
theorem centreCoarse_pair' :
    (show Matrix (Zw).B.L ((Zw).B.L × (Zw).B.L) ℂ from (Zw).ml * (Zw).Uᴴ) *
        (centreCoarseLift M xfer roots conj keep positive d hpc true ⊗ₖ
          centreCoarseLift M xfer roots conj keep positive d hpc false) =
      centreUnitMap M xfer roots conj keep positive d hpc * coarsePairCol' M := by
  have k := bundleUnitMap_mul M xfer roots conj keep positive d hpc (Zw)
  unfold centreCoarseLift
  rw [Matrix.mul_kronecker_mul, ← Matrix.mul_assoc]
  erw [k]
  rw [Matrix.mul_assoc]
  congr 1
  ext t ⟨r, l⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, SymPlGH.Record.Direct.copyProduct, coarseSlot, slotIncl,
    coarsePairCol', Matrix.of_apply, Fintype.sum_prod_type, ite_and, mul_ite, ite_mul, one_mul, mul_one, zero_mul,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero,
    Finset.sum_ite_irrel]
  rw [Fintype.sum_eq_single t (fun x hx => Finset.sum_eq_zero fun y _ => by simp [hx])]
  rw [Fintype.sum_eq_single t (fun y hy => by simp [hy])]
  by_cases e1 : t 0 = l <;> by_cases e2 : t 1 = r <;> simp [e1, e2]

set_option hygiene false in
local notation "mZ" => (show Matrix (Zw).B.L ((Zw).B.L × (Zw).B.L) ℂ from (Zw).ml * (Zw).Uᴴ)

set_option hygiene false in
local notation "Aco" => (mZ) * (centreCoarseLift M xfer roots conj keep positive d hpc false ⊗ₖ
    centreCoarseLift M xfer roots conj keep positive d hpc true)

set_option hygiene false in
local notation "Aco'" => (mZ) * (centreCoarseLift M xfer roots conj keep positive d hpc true ⊗ₖ
    centreCoarseLift M xfer roots conj keep positive d hpc false)

set_option maxHeartbeats 1000000 in
include lxfer in
/-- **The class state through the two coarse readings**, on the codes: `p = c^{-1} (A ⊗ A′) N`, `N` the nested copying
column on `(𝒞_L ⊗ 𝒞_R) ⊗ (𝒞_R ⊗ 𝒞_L)`. -/
theorem centreClassCol_eq_nested {c : ℝ} (hc : (c : ℂ) ≠ 0) (h : u₀ * (u₀)ᴴ = (c : ℂ) • 1) :
    centreClassCol M xfer roots conj keep positive d hpc =
      (c : ℂ)⁻¹ • (((Aco) ⊗ₖ (Aco')) * coarseNested M) := by
  rw [centreClassCol_eq_coarse M xfer roots conj keep positive d hpc lxfer hc h,
    centreCoarse_pair, centreCoarse_pair']
  conv_rhs => rw [Matrix.mul_kronecker_mul, Matrix.mul_assoc, coarsePair_nested]

/-! ### The class state on the words of the family -/

/-- **`m_Z (ι_L ⊗ ι_R)` on the words**: `[𝒞_L, 𝒞_R] → [Z]`. -/
def coarseWordA : Matrix ((Fj).word [centreSort]) ((Fj).word [Sum.inl false, Sum.inl true]) ℂ :=
  HMul.hMul ((Fj).mulGen centreSort)
    (id (wordKron (centreCoarseWord M xfer roots conj keep positive d hpc lxfer false)
      (centreCoarseWord M xfer roots conj keep positive d hpc lxfer true)) :
      Matrix ((Fj).word [centreSort, centreSort]) ((Fj).word [Sum.inl false, Sum.inl true]) ℂ)

/-- **`m_Z (ι_R ⊗ ι_L)` on the words**: `[𝒞_R, 𝒞_L] → [Z]`. -/
def coarseWordA' : Matrix ((Fj).word [centreSort]) ((Fj).word [Sum.inl true, Sum.inl false]) ℂ :=
  HMul.hMul ((Fj).mulGen centreSort)
    (id (wordKron (centreCoarseWord M xfer roots conj keep positive d hpc lxfer true)
      (centreCoarseWord M xfer roots conj keep positive d hpc lxfer false)) :
      Matrix ((Fj).word [centreSort, centreSort]) ((Fj).word [Sum.inl true, Sum.inl false]) ℂ)

theorem coarseWordA_eq : coarseWordA M xfer roots conj keep positive d hpc lxfer =
    (Aco).submatrix (wordOne (fun s => ((Fj).code s).H) centreSort)
      (wordTwo (fun s => ((Fj).code s).H) (Sum.inl false) (Sum.inl true)) := by
  have e : (id (wordKron (centreCoarseWord M xfer roots conj keep positive d hpc lxfer false)
      (centreCoarseWord M xfer roots conj keep positive d hpc lxfer true)) :
      Matrix ((Fj).word [centreSort, centreSort]) ((Fj).word [Sum.inl false, Sum.inl true]) ℂ) =
      (centreCoarseLift M xfer roots conj keep positive d hpc false ⊗ₖ
        centreCoarseLift M xfer roots conj keep positive d hpc true).submatrix
        (wordTwo (fun s => ((Fj).code s).H) centreSort centreSort)
        (wordTwo (fun s => ((Fj).code s).H) (Sum.inl false) (Sum.inl true)) := rfl
  unfold coarseWordA
  rw [e, FrobCodeFamily.mulGen, pairLoopsFamily_P_centre, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one,
    Matrix.submatrix_mul_equiv]
  rfl

theorem coarseWordA'_eq : coarseWordA' M xfer roots conj keep positive d hpc lxfer =
    (Aco').submatrix (wordOne (fun s => ((Fj).code s).H) centreSort)
      (wordTwo (fun s => ((Fj).code s).H) (Sum.inl true) (Sum.inl false)) := by
  have e : (id (wordKron (centreCoarseWord M xfer roots conj keep positive d hpc lxfer true)
      (centreCoarseWord M xfer roots conj keep positive d hpc lxfer false)) :
      Matrix ((Fj).word [centreSort, centreSort]) ((Fj).word [Sum.inl true, Sum.inl false]) ℂ) =
      (centreCoarseLift M xfer roots conj keep positive d hpc true ⊗ₖ
        centreCoarseLift M xfer roots conj keep positive d hpc false).submatrix
        (wordTwo (fun s => ((Fj).code s).H) centreSort centreSort)
        (wordTwo (fun s => ((Fj).code s).H) (Sum.inl true) (Sum.inl false)) := rfl
  unfold coarseWordA'
  rw [e, FrobCodeFamily.mulGen, pairLoopsFamily_P_centre, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one,
    Matrix.submatrix_mul_equiv]
  rfl

theorem coarse_code_m (b : Bool) :
    ((Fj).code (Sum.inl b)).m = SymPlGH.Record.Direct.copyProduct ((shoreFamily M).X b) := rfl

theorem coarse_code_eta (b : Bool) :
    ((Fj).code (Sum.inl b)).η = SymPlGH.Record.Direct.unitColumn ((shoreFamily M).X b) := rfl

set_option maxHeartbeats 400000 in
theorem coarse_code_m' (b : Bool) :
    ((Fj).code (Sum.inl b)).m = SymPlGH.Record.Direct.copyProduct ((Fj).code (Sum.inl b)).H := rfl

set_option maxHeartbeats 400000 in
theorem coarse_code_eta' (b : Bool) :
    ((Fj).code (Sum.inl b)).η = SymPlGH.Record.Direct.unitColumn ((Fj).code (Sum.inl b)).H := rfl

theorem coarseNested_eq_nestedCol :
    coarseNested M = nestedCol (F := Fj) (Sum.inl false) (Sum.inl true) := by
  ext p u
  simp only [coarseNested, nestedCol, Matrix.of_apply]

set_option maxHeartbeats 2000000 in
include lxfer in
/-- **The class state on the words**: `p = c^{-1} (A ⊗ A′) N` with `A = m_Z (ι_L ⊗ ι_R)`, `A′ = m_Z (ι_R ⊗ ι_L)` and
`N` the cup of `𝒞_R` inside the cup of `𝒞_L`. -/
theorem centreClassState_eq_word {c : ℝ} (hc : (c : ℂ) ≠ 0) (h : u₀ * (u₀)ᴴ = (c : ℂ) • 1) :
    centreClassState M xfer roots conj keep positive d hpc lxfer = (c : ℂ)⁻¹ •
      HMul.hMul (id (wordKron (coarseWordA M xfer roots conj keep positive d hpc lxfer)
          (coarseWordA' M xfer roots conj keep positive d hpc lxfer)) :
          Matrix ((Fj).word [centreSort, centreSort])
            ((Fj).word [Sum.inl false, Sum.inl true, Sum.inl true, Sum.inl false]) ℂ)
        (wordNestedCup (Fj) (Sum.inl false) (Sum.inl true)) := by
  rw [coarseWordA_eq, coarseWordA'_eq]
  unfold centreClassState
  rw [centreClassCol_eq_nested M xfer roots conj keep positive d hpc lxfer hc h, coarseNested_eq_nestedCol]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  exact (congrFun (congrFun (wordKron_nestedCup (F := Fj) (z := centreSort)
    (pairLoopsFamily_P_coarse M xfer roots conj keep positive d hpc lxfer false)
    (coarse_code_m' M xfer roots conj keep positive d hpc lxfer false)
    (coarse_code_eta' M xfer roots conj keep positive d hpc lxfer false)
    (pairLoopsFamily_P_coarse M xfer roots conj keep positive d hpc lxfer true)
    (coarse_code_m' M xfer roots conj keep positive d hpc lxfer true)
    (coarse_code_eta' M xfer roots conj keep positive d hpc lxfer true) _ _) i) j).symm

/-! ### Lemma 15.66, the bundle form: the labels of `J̲` over the labels of `Z̲` at one point of `𝒪` -/

set_option hygiene false in
local notation "Ec" => centreCoarseCentral M xfer roots conj keep positive d hpc lxfer

set_option hygiene false in
local notation "fLd" => FrobCodeFamily.CentralMaps.Diag.ofDiagram (E := Ec)
  (X := (Ec).letter centreSort) (Y := (Ec).letter (pairLoopsSort true))
  (centreLeftWord M xfer roots conj keep positive d hpc lxfer)
  (FrobCodeFamily.CentralMaps.IsDiag.gen (E := Ec) (Sum.inl true))

set_option hygiene false in
local notation "fRd" => FrobCodeFamily.CentralMaps.Diag.ofDiagram (E := Ec)
  (X := (Ec).letter centreSort) (Y := (Ec).letter (pairLoopsSort true))
  (centreRightWord M xfer roots conj keep positive d hpc lxfer)
  (FrobCodeFamily.CentralMaps.IsDiag.gen (E := Ec) (Sum.inl false))

set_option hygiene false in
local notation "ιd" b => FrobCodeFamily.CentralMaps.Diag.ofDiagram (E := Ec)
  (X := (Ec).letter (Sum.inl b)) (Y := (Ec).letter centreSort)
  (centreCoarseWord M xfer roots conj keep positive d hpc lxfer b)
  (FrobCodeFamily.CentralMaps.IsDiag.gen (E := Ec) (Sum.inr b))

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.66, the bundle form of the count** (Lemmas 15.58, 15.67): in every coordinates of the diagrams with
the insertions `f, g` of the bundle of the centre in the bundle of `J` and the maps `ι_L, ι_R` from the coarse label
wires to the bundle of the centre (`α ↦ α · u̲`), the labels of `J̲` lie over the pairs `(π_L x, π_R x)` of labels of
`Z̲`, every label of `Z̲` lies over one point `π₀ = (π_{0,L}, π_{0,R})` of `𝒪 = 𝒞_L ⊗ 𝒞_R`, and over a pair `(i, j)`
there are `|Γ₀|` labels of `J̲` if `i` and `j` lie over one point of `𝒪`, and none otherwise. -/
theorem pairLoops_labels_over_coarse (Cd : FrobCodeFamily.CentralMaps.Coords (Ec)) (c : FineCut d)
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt c)).r) :
    ∃ (πL πR : Cd.X (pairLoopsSort true) → Cd.X centreSort)
      (π₀ : Cd.X centreSort → Cd.X (Sum.inl false) × Cd.X (Sum.inl true)),
      (∀ x i, Cd.entry (fLd) x i = if πL x = i then 1 else 0) ∧
      (∀ x i, Cd.entry (fRd) x i = if πR x = i then 1 else 0) ∧
      (∀ x l, Cd.entry (ιd false) x l = if (π₀ x).1 = l then 1 else 0) ∧
      (∀ x r, Cd.entry (ιd true) x r = if (π₀ x).2 = r then 1 else 0) ∧
      ∀ i j, (Finset.univ.filter fun x => πL x = i ∧ πR x = j).card =
        if π₀ i = π₀ j then Nat.card (gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt c))
          (centreCut_fullLoops (FineCut.centreCutCopiesAt c)) a) else 0 := by
  classical
  obtain ⟨c0, hc0⟩ := unitLift_mul_adj M xfer roots conj keep positive d hpc lxfer
  have hκ := centreInsertScale_ne_zero M xfer roots conj keep positive d hpc
  have hκc := centreInsertScale_eq_card M xfer roots conj keep positive d hpc c a
  by_cases hz : (c0 : ℂ) = 0
  · -- the bundle of the centre has no labels
    have hu0 : u₀ = 0 := by
      refine eq_zero_of_mul_conjTranspose_self ?_
      rw [hc0, hz, zero_smul]
    have hη : ((Fj).code centreSort).η = 0 := by
      show bundleUnitVec M xfer roots conj keep positive d hpc (Zw).B (Zw).fl = 0
      ext x u
      simp [bundleUnitVec, hu0]
    have hcard := Cd.card_eq centreSort
    rw [hη, Matrix.mul_zero, Matrix.zero_apply] at hcard
    have hE : IsEmpty (Cd.X centreSort) := by
      rw [← Fintype.card_eq_zero_iff]
      exact Nat.cast_eq_zero.mp hcard
    obtain ⟨πL, hL⟩ := Cd.read_algebraMap (fLd)
      (FrobCodeFamily.CentralMaps.Diag.hom_ext (centreLeftWord_unit M xfer roots conj keep positive d hpc lxfer))
      (FrobCodeFamily.CentralMaps.Diag.hom_ext (centreLeftWord_mul M xfer roots conj keep positive d hpc lxfer))
    obtain ⟨πR, hR⟩ := Cd.read_algebraMap (fRd)
      (FrobCodeFamily.CentralMaps.Diag.hom_ext (centreRightWord_unit M xfer roots conj keep positive d hpc lxfer))
      (FrobCodeFamily.CentralMaps.Diag.hom_ext (centreRightWord_mul M xfer roots conj keep positive d hpc lxfer))
    obtain ⟨πl, hl⟩ := Cd.read_algebraMap (ιd false)
      (FrobCodeFamily.CentralMaps.Diag.hom_ext
        (centreCoarseWord_unit M xfer roots conj keep positive d hpc lxfer false))
      (FrobCodeFamily.CentralMaps.Diag.hom_ext (centreCoarseWord_mul M xfer roots conj keep positive d hpc lxfer false))
    obtain ⟨πr, hr⟩ := Cd.read_algebraMap (ιd true)
      (FrobCodeFamily.CentralMaps.Diag.hom_ext (centreCoarseWord_unit M xfer roots conj keep positive d hpc lxfer true))
      (FrobCodeFamily.CentralMaps.Diag.hom_ext (centreCoarseWord_mul M xfer roots conj keep positive d hpc lxfer true))
    exact ⟨πL, πR, fun x => (πl x, πr x), hL, hR, hl, hr, fun i => (hE.false i).elim⟩
  · have hpc' := centreClassState_eq_word M xfer roots conj keep positive d hpc lxfer hz hc0
    obtain ⟨πL, πR, π₀, hL, hR, hl, hr, hcnt⟩ := Coords.read_pairCount_overOne Cd (fLd) (fRd)
      (centreLeftWord_unit M xfer roots conj keep positive d hpc lxfer)
      (centreLeftWord_mul M xfer roots conj keep positive d hpc lxfer)
      (centreRightWord_unit M xfer roots conj keep positive d hpc lxfer)
      (centreRightWord_mul M xfer roots conj keep positive d hpc lxfer) (ιd false) (ιd true)
      (centreCoarseWord_unit M xfer roots conj keep positive d hpc lxfer false)
      (centreCoarseWord_mul M xfer roots conj keep positive d hpc lxfer false)
      (centreCoarseWord_unit M xfer roots conj keep positive d hpc lxfer true)
      (centreCoarseWord_mul M xfer roots conj keep positive d hpc lxfer true) hκ
      (centreClassState M xfer roots conj keep positive d hpc lxfer)
      (centreClassState_count (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) (hpc := hpc) lxfer)
      (centreClassState_idem M xfer roots conj keep positive d hpc lxfer) hz hpc'
    refine ⟨πL, πR, π₀, hL, hR, hl, hr, fun i j => ?_⟩
    have k := hcnt i j
    rw [hκc] at k
    by_cases h : π₀ i = π₀ j
    · rw [if_pos h] at k ⊢
      exact Nat.cast_injective (R := ℂ) k
    · rw [if_neg h] at k ⊢
      exact Nat.cast_eq_zero.mp k

end Coarse

end SymPlGH.Paper.Section15Steps
