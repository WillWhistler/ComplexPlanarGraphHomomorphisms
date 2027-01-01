module

public import SymPlGH.Paper.Section15StepsStringPassages
public import SymPlGH.Paper.Section15DualLegStringFlip
public import SymPlGH.Paper.Section15DualLegSeed

/-!
# Lemma 15.38 (7g) for the dual leg: the statements for the strings of `K′`

At the charts `K′ = dualLegCharts M` of the shore with the dual leg in the place of the leg, a string `T` of `K′` is
the string `T.map not` of the shore read in the coordinates of `T`. The statements of Lemma 15.38 for the passages
`c T` of the fine classes of rows through the strings `T^p` of `K′` are those of the shore with `K′` in the place of
`shoreKindCharts M`, and the seed of `K′` (`w̃̄` on the leg `Vᵛ`, `w̃` on its dual `V`). Every family of passages
satisfying a statement at the strings of the shore satisfies it at the strings of `K′`, read through the
exchange of the letters:

* `StringPassagesLawsK'`, `StringPassagesSeedsK'`, `StringPassagesJunctionK'`: the statements at `K′`, and
  `stringPassagesLaws_dual`, `stringPassagesSeeds_dual`, `stringPassagesJunction_dual`, `stringPassagesLetters_dual`:
  they hold for the family `passRelabel (strListEquiv _ T) (c (T.map not))` when they hold for `c`.

Paper: Lemma 15.17(a); Lemma 15.38.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "S" => pair.rightSupport

/-- The family of passages through the strings of `K′` read from a family through the strings of the shore: at `T`,
the passage through `T.map not` read in the coordinates of `T`. -/
def dualFamily (c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ)
    (T : List Bool) : Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ :=
  passRelabel (strListEquiv (listR k) T) (c (T.map not))

/-- The passages of the fine classes of rows through the strings of `K′` are the family read from the passages
through the strings of the shore. -/
theorem stringPassK'_eq_dualFamily : stringPassK' M k r = dualFamily M k (stringPass M k r) := rfl

/-- **The seed `w̃_T = p ⊗ w̃̄ ⊗ ⋯` of a string of `K′` returning to the place.** -/
def stringSeedK' (T : List Bool) : ListTup M k × strType q T → ℂ :=
  fun z => placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass z.1 * strSeedK' M T z.2

/-- **7g (i) at `K′`**: the passages `c T` of the fine classes of rows through the strings `T^p` of `K′` are
realisable, passages on the range of `l(p) r(p)`, and commute with the two actions of the list algebra. -/
def StringPassagesLawsK' (d : FineCodeData M.X charts.right charts.left)
    (c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ) : Prop :=
  ∀ T : List Bool,
    ((((dualLegCharts M).listChart (listR k)).tensor ((dualLegCharts M).legString T)).tensor
        (fineRowsWord M d)).Realisable
      ((fineRowsWord M d).tensor (((dualLegCharts M).listChart (listR k)).tensor
        ((dualLegCharts M).legString T))) (c T)ᴴ ∧
    PassageOnRange (returning (dualLegCharts M) (listR k)
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) T) (c T) ∧
    ∀ (η : ListTup M k → ℂ) (a b : S),
      passageBlock (c T) a b * adjLeft (outerCodeFamily _ _ M.hL M.hR) (listR k) η =
          adjLeft (outerCodeFamily _ _ M.hL M.hR) (listR k) η * passageBlock (c T) a b ∧
      passageBlock (c T) a b * adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) ((dualLegCharts M).strCarrier T) η =
        adjRight (outerCodeFamily _ _ M.hL M.hR) (listR k) ((dualLegCharts M).strCarrier T) η * passageBlock (c T) a b

/-- **The seeds at `K′`** (7g): every seed `w̃_T` of `K′` lies in `T^p`, is not zero, and is transparent for
`c T`. -/
def StringPassagesSeedsK'
    (c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ) : Prop :=
  ∀ T : List Bool,
    returning (dualLegCharts M) (listR k)
        (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) T *ᵥ
        stringSeedK' M k r T = stringSeedK' M k r T ∧
      stringSeedK' M k r T ≠ 0 ∧ Transparent (c T) (stringSeedK' M k r T)

/-- **A junction at the place, at `K′`** (7g): on the part of `(S T)^p` cut by `p` at the junction, the passage
through `(S T)^p` is the passage through `S^p` followed by that through `T^p`. -/
def StringPassagesJunctionK'
    (c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ) : Prop :=
  ∀ T T' : List Bool,
    let p := placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass
    let J := strConcat (dualLegCharts M) (listR k) T T' *
      (returning (dualLegCharts M) (listR k) p T ⊗ₖ returning (dualLegCharts M) (listR k) p T')
    c (T ++ T') * ((1 : Matrix S S ℂ) ⊗ₖ J) = (J ⊗ₖ (1 : Matrix S S ℂ)) * successiveCarrierPassage (c T) (c T')

/-! ### The statements at `K′` from the statements at the shore -/

variable {M k r}

/-- The seed of a string of `K′` is the seed of the string of the shore with the letters exchanged. -/
theorem strSeedK'_eq_strSeed : ∀ T : List Bool, strSeedK' M T = strSeed M (T.map not) ∘ strMapEquiv not T
  | [] => rfl
  | b :: T => by
    funext y
    change legSeedK' M b y.1 * strSeedK' M T y.2 =
      (if !b then legSeed M y.1 else star (legSeed M y.1)) * strSeed M (T.map not) (strMapEquiv not T y.2)
    rw [strSeedK'_eq_strSeed T, legSeedK'_eq]
    rfl

/-- The seed of a string of `K′` returning to the place is the seed of the string of the shore with the letters
exchanged. -/
theorem stringSeedK'_eq (T : List Bool) :
    stringSeedK' M k r T = stringSeed M k r (T.map not) ∘ strListEquiv (listR k) T := by
  funext z
  change _ * strSeedK' M T z.2 = _ * strSeed M (T.map not) (strMapEquiv not T z.2)
  rw [strSeedK'_eq_strSeed]
  rfl

/-- **7g (i) at `K′`** from 7g (i) at the shore. -/
theorem stringPassagesLaws_dual {d : FineCodeData M.X charts.right charts.left}
    {c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ}
    (h : StringPassagesLaws M k r d c) : StringPassagesLawsK' M k r d (dualFamily M k c) := by
  intro T
  obtain ⟨hreal, hrange, hact⟩ := h (T.map not)
  set e := strListEquiv (F := outerCodeFamily _ _ M.hL M.hR) (q := q) (listR k) T
  refine ⟨?_, ?_, fun η a b => ?_⟩
  · have h1 := hreal.reindex (e.prodCongr (Equiv.refl S)) ((Equiv.refl S).prodCongr e)
    have hw : (((dualLegCharts M).listChart (listR k)).tensor ((dualLegCharts M).legString T)).tensor
        (fineRowsWord M d) = ((((shoreKindCharts M).listChart (listR k)).tensor
          ((shoreKindCharts M).legString (T.map not))).tensor (fineRowsWord M d)).reindex
          (e.prodCongr (Equiv.refl S)) := by
      rw [dualLegCharts, (shoreKindCharts M).swapLegs_listString (listR k) T]
      rfl
    have hw' : (fineRowsWord M d).tensor (((dualLegCharts M).listChart (listR k)).tensor
        ((dualLegCharts M).legString T)) = ((fineRowsWord M d).tensor (((shoreKindCharts M).listChart (listR k)).tensor
          ((shoreKindCharts M).legString (T.map not)))).reindex ((Equiv.refl S).prodCongr e) := by
      rw [dualLegCharts, (shoreKindCharts M).swapLegs_listString (listR k) T]
      rfl
    rw [hw, hw', dualFamily]
    exact h1
  · rw [dualFamily, dualLegCharts, (shoreKindCharts M).swapLegs_returning (listR k)]
    exact hrange.passRelabel e
  · rw [dualFamily, passageBlock_passRelabel, adjLeft_relabel (listR k) (strMapEquiv not T),
      dualLegCharts, (shoreKindCharts M).swapLegs_adjRight (listR k) T]
    obtain ⟨h1, h2⟩ := hact η a b
    refine ⟨?_, ?_⟩
    · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h1]
    · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h2]

/-- **The seeds at `K′`** from the seeds at the shore. -/
theorem stringPassagesSeeds_dual
    {c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ}
    (h : StringPassagesSeeds M k r c) : StringPassagesSeedsK' M k r (dualFamily M k c) := by
  intro T
  obtain ⟨h1, h2, h3⟩ := h (T.map not)
  set e := strListEquiv (F := outerCodeFamily _ _ M.hL M.hR) (q := q) (listR k) T
  rw [stringSeedK'_eq]
  refine ⟨?_, ?_, h3.passRelabel e⟩
  · rw [dualLegCharts, (shoreKindCharts M).swapLegs_returning (listR k), Matrix.submatrix_mulVec_equiv]
    have hv : (stringSeed M k r (T.map not) ∘ ⇑e) ∘ ⇑e.symm = stringSeed M k r (T.map not) := by
      funext x; simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [hv, h1]
  · intro h0
    apply h2
    funext x
    have h0x := congrFun h0 (e.symm x)
    change stringSeed M k r _ (e (e.symm x)) = 0 at h0x
    rwa [Equiv.apply_symm_apply] at h0x

/-- **The junction at `K′`** from the junction at the shore. -/
theorem stringPassagesJunction_dual
    {c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ}
    (h : StringPassagesJunction M k r c) : StringPassagesJunctionK' M k r (dualFamily M k c) := by
  intro T T'
  have hmap := List.map_append (f := not) (l₁ := T) (l₂ := T')
  set eA := strListEquiv (F := outerCodeFamily _ _ M.hL M.hR) (q := q) (listR k) T
  set eB := strListEquiv (F := outerCodeFamily _ _ M.hL M.hR) (q := q) (listR k) T'
  set E := (strListEquiv (F := outerCodeFamily _ _ M.hL M.hR) (q := q) (listR k) (T ++ T')).trans
    (strListCastEquiv (F := outerCodeFamily _ _ M.hL M.hR) (listR k) hmap)
  have hK : CommutesPass (successiveCarrierPassage (c (T.map not)) (c (T'.map not))) (c (T.map not ++ T'.map not))
      (strConcat (shoreKindCharts M) (listR k) (T.map not) (T'.map not) *
        (returning (shoreKindCharts M) (listR k)
            (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) (T.map not) ⊗ₖ
          returning (shoreKindCharts M) (listR k)
            (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) (T'.map not))) :=
    h (T.map not) (T'.map not)
  have h2 := hK.passRelabel (eA.prodCongr eB) E
  rw [← successiveCarrierPassage_passRelabel] at h2
  have hc : dualFamily M k c (T ++ T') = passRelabel E (c (T.map not ++ T'.map not)) := by
    rw [dualFamily, passFamily_strCast (listR k) c hmap]
    rfl
  have hJ : strConcat (dualLegCharts M) (listR k) T T' *
        (returning (dualLegCharts M) (listR k)
            (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) T ⊗ₖ
          returning (dualLegCharts M) (listR k)
            (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) T') =
      (strConcat (shoreKindCharts M) (listR k) (T.map not) (T'.map not) *
        (returning (shoreKindCharts M) (listR k)
            (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) (T.map not) ⊗ₖ
          returning (shoreKindCharts M) (listR k)
            (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) (T'.map not))).submatrix
        E (eA.prodCongr eB) := by
    rw [dualLegCharts, (shoreKindCharts M).swapLegs_strConcat' (listR k) T T',
      (shoreKindCharts M).swapLegs_returning (listR k), (shoreKindCharts M).swapLegs_returning (listR k),
      kronecker_submatrix_equiv, Matrix.submatrix_mul_equiv]
  show dualFamily M k c (T ++ T') * ((1 : Matrix S S ℂ) ⊗ₖ _) = _
  rw [hc, hJ]
  exact h2

/-- The action of the fine classes of rows on the first letter of a string of `K′` is that on the first letter of
the string of the shore with the letters exchanged. -/
theorem firstLetterAction_dual (b : Bool) (T : List Bool) :
    firstLetterAction M k b T =
      (firstLetterAction M k (!b) (T.map not)).submatrix (strListEquiv (listR k) (b :: T))
        ((Equiv.refl S).prodCongr (strListEquiv (listR k) (b :: T))) := by
  ext z w
  simp only [firstLetterAction, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.coe_refl, id]
  change _ = _ * _ * (if strMapEquiv not T z.2.2 = strMapEquiv not T w.2.2.2 then 1 else 0)
  simp only [EmbeddingLike.apply_eq_iff_eq]
  rfl

/-- The coordinates of a string of `K′` with a last letter, read in those of the string of the shore with the
letters exchanged. -/
abbrev lastEquivK' (T : List Bool) (b : Bool) :
    ListTup M k × strType q (T ++ [b]) ≃ ListTup M k × strType q (T.map not ++ [!b]) :=
  (strListEquiv (F := outerCodeFamily _ _ M.hL M.hR) (listR k) (T ++ [b])).trans
    (strListCastEquiv (F := outerCodeFamily _ _ M.hL M.hR) (listR k) (List.map_append (f := not) (l₁ := T) (l₂ := [b])))

/-- The action of the fine classes of rows on the last letter of a string of `K′` is that on the last letter of
the string of the shore with the letters exchanged. -/
theorem lastLetterAction_dual (T : List Bool) (b : Bool) :
    lastLetterAction M k T b =
      (lastLetterAction M k (T.map not) (!b)).submatrix (lastEquivK' (M := M) (k := k) T b)
        ((lastEquivK' (M := M) (k := k) T b).prodCongr (Equiv.refl S)) := by
  ext z w
  simp only [lastLetterAction, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.coe_refl, id, Equiv.trans_apply]
  have hz := strAppendEquiv_mapNot (q := q) T [b] z.2
  have hw := strAppendEquiv_mapNot (q := q) T [b] w.1.2
  change _ = (if z.1 = w.1.1 then 1 else 0) *
      (if (strAppendEquiv (T.map not) ([b].map not) (Equiv.cast _ (strMapEquiv not (T ++ [b]) z.2))).1 =
        (strAppendEquiv (T.map not) ([b].map not) (Equiv.cast _ (strMapEquiv not (T ++ [b]) w.1.2))).1 then 1 else 0) *
      legRowAction (charts := charts) w.2
        (strAppendEquiv (T.map not) ([b].map not) (Equiv.cast _ (strMapEquiv not (T ++ [b]) z.2))).2.1
        (strAppendEquiv (T.map not) ([b].map not) (Equiv.cast _ (strMapEquiv not (T ++ [b]) w.1.2))).2.1
  rw [hz, hw]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  rfl

/-- **7g (ii) at `K′`** from 7g (ii) at the shore: the statement does not depend on the charts. -/
theorem stringPassagesLetters_dual
    {c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ}
    (h : StringPassagesLetters M k c) : StringPassagesLetters M k (dualFamily M k c) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun b T => ?_, fun T b => ?_⟩
  · have hK : CommutesPass (successiveCarrierPassage (fineSelf M) (c ((!b) :: T.map not))) (c ((!b) :: T.map not))
        (firstLetterAction M k (!b) (T.map not)) := h1 (!b) (T.map not)
    have h3 := hK.passRelabel ((Equiv.refl S).prodCongr (strListEquiv (listR k) (b :: T)))
      (strListEquiv (F := outerCodeFamily _ _ M.hL M.hR) (listR k) (b :: T))
    rw [← successiveCarrierPassage_passRelabel_right, ← firstLetterAction_dual] at h3
    exact h3
  · have hK : CommutesPass (successiveCarrierPassage (c (T.map not ++ [!b])) (fineSelf M)) (c (T.map not ++ [!b]))
        (lastLetterAction M k (T.map not) (!b)) := h2 (T.map not) (!b)
    have h3 := hK.passRelabel ((lastEquivK' (M := M) (k := k) T b).prodCongr (Equiv.refl S))
      (lastEquivK' (M := M) (k := k) T b)
    rw [← successiveCarrierPassage_passRelabel_left, ← lastLetterAction_dual] at h3
    have hc : dualFamily M k c (T ++ [b]) = passRelabel (lastEquivK' (M := M) (k := k) T b) (c (T.map not ++ [!b])) := by
      rw [dualFamily, passFamily_strCast (listR k) c (List.map_append (f := not) (l₁ := T) (l₂ := [b]))]
      rfl
    show CommutesPass _ _ _
    rw [hc]
    exact h3

/-! ### The gluing maps at `K′` -/

variable (M k r)

/-- **The gluing map at `K′`** `Θ_{S,S'} : S^p ⊗_𝒩 𝒥 ⊗_𝒩 S'^p → (S S')^p` (7f), for the strings of `K′`. -/
def stringGluingK' (r : Fin k) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    Matrix (ListTup M k × strType q ((S₀ ++ [b]) ++ (b' :: S₁)))
      (((ListTup M k × strType q (S₀ ++ [b])) × (ListTup M k × (Fin q × Fin q))) ×
        (ListTup M k × strType q (b' :: S₁))) ℂ :=
  let K := dualLegCharts M
  let p := placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass
  returning K (listR k) p ((S₀ ++ [b]) ++ (b' :: S₁)) *
    ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ thetaContract (q := q) S₀ b b' S₁) *
    listConcat M k ((K.strCarrier (S₀ ++ [b])).tensor (M.AL.tensor M.AL)) (Y := strType q (b' :: S₁)) *
    (listConcat M k (K.strCarrier (S₀ ++ [b])) (Y := Fin q × Fin q) ⊗ₖ
      (1 : Matrix (ListTup M k × strType q (b' :: S₁)) _ ℂ)) *
    ((returning K (listR k) p (S₀ ++ [b]) ⊗ₖ transferProj M k r) ⊗ₖ returning K (listR k) p (b' :: S₁))

/-- **7g (iii) at `K′`**: for every splitting `T = S S'` into nonempty strings of `K′`, `Θ_{S,S'}` commutes with the
passages. -/
def StringPassagesGluingK' (cJ : Matrix ((ListTup M k × (Fin q × Fin q)) × S) (S × (ListTup M k × (Fin q × Fin q))) ℂ)
    (c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ) :
    Prop :=
  ∀ (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool),
    c ((S₀ ++ [b]) ++ (b' :: S₁)) * ((1 : Matrix S S ℂ) ⊗ₖ stringGluingK' M k r S₀ b b' S₁) =
      (stringGluingK' M k r S₀ b b' S₁ ⊗ₖ (1 : Matrix S S ℂ)) *
        successiveCarrierPassage (successiveCarrierPassage (c (S₀ ++ [b])) cJ) (c (b' :: S₁))

variable {M k r}

/-- The coordinates of a string read in those of an equal string of the shore with the letters exchanged. -/
abbrev dualStrEquiv {T U : List Bool} (h : T.map not = U) : strType q T ≃ strType q U :=
  (strMapEquiv not T).trans (Equiv.cast (congrArg (strType q) h))

/-- The same, with the lists adjoined. -/
abbrev dualListEquiv {T U : List Bool} (h : T.map not = U) : ListTup M k × strType q T ≃ ListTup M k × strType q U :=
  (Equiv.refl (ListTup M k)).prodCongr (dualStrEquiv h)

/-- The family read at `K′`, at a string of the shore equal to the string with the letters exchanged. -/
theorem dualFamily_to
    (c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ)
    {T U : List Bool} (h : T.map not = U) : dualFamily M k c T = passRelabel (dualListEquiv (M := M) (k := k) h) (c U) := by
  subst h
  rfl

/-- The projection of a string of `K′` returning to the place, at a string of the shore equal to the string with the
letters exchanged. -/
theorem dual_returning_to (pc : ListTup M k → ℂ) {T U : List Bool} (h : T.map not = U) :
    returning (dualLegCharts M) (listR k) pc T =
      (returning (shoreKindCharts M) (listR k) pc U).submatrix (dualListEquiv (M := M) (k := k) h)
        (dualListEquiv (M := M) (k := k) h) := by
  subst h
  exact (shoreKindCharts M).swapLegs_returning (listR k) pc T

/-- The passage of the coarse label wires through a string of `K′`, at a string of the shore equal to the string
with the letters exchanged. -/
theorem dual_strCarrier_to (s : Bool) {T U : List Bool} (h : T.map not = U) :
    ((dualLegCharts M).strCarrier T).pass s =
      passRelabel (dualStrEquiv (q := q) h) (((shoreKindCharts M).strCarrier U).pass s) := by
  subst h
  exact (shoreKindCharts M).swapLegs_strCarrier_pass T s

/-- **The coordinates of a concatenation, the letters exchanged**, at strings of the shore equal to the strings with
the letters exchanged. -/
theorem strAppendEquiv_dual {A B A' B' : List Bool} (hA : A.map not = A') (hB : B.map not = B')
    (hX : (A ++ B).map not = A' ++ B') (y : strType q (A ++ B)) :
    strAppendEquiv A' B' (dualStrEquiv hX y) =
      (dualStrEquiv hA (strAppendEquiv A B y).1, dualStrEquiv hB (strAppendEquiv A B y).2) := by
  subst hA hB
  exact strAppendEquiv_mapNot A B y

/-- The multiplication of the letters at the gluing, the letters exchanged. -/
theorem thetaContract_dual (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)
    (hA : (S₀ ++ [b]).map not = S₀.map not ++ [!b])
    (hX : ((S₀ ++ [b]) ++ (b' :: S₁)).map not = (S₀.map not ++ [!b]) ++ ((!b') :: S₁.map not)) :
    thetaContract (q := q) S₀ b b' S₁ =
      (thetaContract (q := q) (S₀.map not) (!b) (!b') (S₁.map not)).submatrix (dualStrEquiv hX)
        (((dualStrEquiv hA).prodCongr (Equiv.refl (Fin q × Fin q))).prodCongr
          (dualStrEquiv (T := b' :: S₁) (U := (!b') :: S₁.map not) rfl)) := by
  have hB : (b' :: S₁).map not = (!b') :: S₁.map not := rfl
  have hb : [b].map not = [!b] := rfl
  ext y x
  have hu := strAppendEquiv_dual hA hB hX y
  have hv := strAppendEquiv_dual (rfl : S₀.map not = S₀.map not) hb hA
    (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).1
  simp only [thetaContract, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.coe_refl, id, hu, hv, EmbeddingLike.apply_eq_iff_eq]
  rfl

/-- **The concatenation of the lists across a carrier read in other coordinates.** -/
theorem listConcat_relabel {X Y X' Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y'] (e : X' ≃ X) (eY : Y' ≃ Y)
    (Pc : (outerCodeFamily _ _ M.hL M.hR).Carrier X) (Pc' : (outerCodeFamily _ _ M.hL M.hR).Carrier X')
    (hP : ∀ s, Pc'.pass s = passRelabel e (Pc.pass s)) :
    listConcat M k Pc' (Y := Y') =
      (listConcat M k Pc (Y := Y)).submatrix ((Equiv.refl (ListTup M k)).prodCongr (e.prodCongr eY))
        (((Equiv.refl (ListTup M k)).prodCongr e).prodCongr ((Equiv.refl (ListTup M k)).prodCongr eY)) := by
  ext z w
  simp only [listConcat, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.coe_refl, id, framePassage_relabel (listR k) e Pc Pc' hP, passRelabel_conjTranspose,
    EmbeddingLike.apply_eq_iff_eq]

/-- **The gluing map at `K′` is the gluing map at the shore**, the letters exchanged. -/
theorem stringGluingK'_eq (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)
    (hA : (S₀ ++ [b]).map not = S₀.map not ++ [!b])
    (hX : ((S₀ ++ [b]) ++ (b' :: S₁)).map not = (S₀.map not ++ [!b]) ++ ((!b') :: S₁.map not)) :
    stringGluingK' M k r S₀ b b' S₁ =
      (gluing M k r (S₀.map not) (!b) (!b') (S₁.map not)).submatrix (dualListEquiv (M := M) (k := k) hX)
        (((dualListEquiv (M := M) (k := k) hA).prodCongr
            ((Equiv.refl (ListTup M k)).prodCongr (Equiv.refl (Fin q × Fin q)))).prodCongr
          (dualListEquiv (M := M) (k := k) (T := b' :: S₁) (U := (!b') :: S₁.map not) rfl)) := by
  have hB : (b' :: S₁).map not = (!b') :: S₁.map not := rfl
  have h1 : (1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ thetaContract (q := q) S₀ b b' S₁ =
      ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ
        thetaContract (q := q) (S₀.map not) (!b) (!b') (S₁.map not)).submatrix (dualListEquiv (M := M) (k := k) hX)
        ((Equiv.refl (ListTup M k)).prodCongr
          (((dualStrEquiv hA).prodCongr (Equiv.refl (Fin q × Fin q))).prodCongr (dualStrEquiv hB))) := by
    rw [thetaContract_dual S₀ b b' S₁ hA hX, one_kronecker_submatrix_equiv]
  have h2 : listConcat M k (((dualLegCharts M).strCarrier (S₀ ++ [b])).tensor (M.AL.tensor M.AL))
        (Y := strType q (b' :: S₁)) =
      (listConcat M k (((shoreKindCharts M).strCarrier (S₀.map not ++ [!b])).tensor (M.AL.tensor M.AL))
        (Y := strType q ((!b') :: S₁.map not))).submatrix
        ((Equiv.refl (ListTup M k)).prodCongr
          (((dualStrEquiv hA).prodCongr (Equiv.refl (Fin q × Fin q))).prodCongr (dualStrEquiv hB)))
        (((Equiv.refl (ListTup M k)).prodCongr ((dualStrEquiv hA).prodCongr (Equiv.refl (Fin q × Fin q)))).prodCongr
          (dualListEquiv (M := M) (k := k) hB)) := by
    refine listConcat_relabel _ _ _ _ fun s => ?_
    change successiveCarrierPassage _ _ = _
    rw [dual_strCarrier_to s hA, successiveCarrierPassage_passRelabel_left]
    rfl
  have h3 : listConcat M k ((dualLegCharts M).strCarrier (S₀ ++ [b])) (Y := Fin q × Fin q) ⊗ₖ
        (1 : Matrix (ListTup M k × strType q (b' :: S₁)) _ ℂ) =
      (listConcat M k ((shoreKindCharts M).strCarrier (S₀.map not ++ [!b])) (Y := Fin q × Fin q) ⊗ₖ
        (1 : Matrix (ListTup M k × strType q ((!b') :: S₁.map not)) _ ℂ)).submatrix
        (((Equiv.refl (ListTup M k)).prodCongr ((dualStrEquiv hA).prodCongr (Equiv.refl (Fin q × Fin q)))).prodCongr
          (dualListEquiv (M := M) (k := k) hB))
        ((((dualListEquiv (M := M) (k := k) hA)).prodCongr
            ((Equiv.refl (ListTup M k)).prodCongr (Equiv.refl (Fin q × Fin q)))).prodCongr
          (dualListEquiv (M := M) (k := k) hB)) := by
    rw [listConcat_relabel (dualStrEquiv hA) (Equiv.refl (Fin q × Fin q))
      ((shoreKindCharts M).strCarrier (S₀.map not ++ [!b])) ((dualLegCharts M).strCarrier (S₀ ++ [b]))
      (fun s => dual_strCarrier_to s hA)]
    rw [← Matrix.submatrix_one_equiv (dualListEquiv (M := M) (k := k) hB), kronecker_submatrix_equiv]
  have h4 : (returning (dualLegCharts M) (listR k)
          (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) (S₀ ++ [b]) ⊗ₖ
        transferProj M k r) ⊗ₖ returning (dualLegCharts M) (listR k)
          (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) (b' :: S₁) =
      ((returning (shoreKindCharts M) (listR k)
          (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) (S₀.map not ++ [!b]) ⊗ₖ
        transferProj M k r) ⊗ₖ returning (shoreKindCharts M) (listR k)
          (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass)
          ((!b') :: S₁.map not)).submatrix
        ((((dualListEquiv (M := M) (k := k) hA)).prodCongr
            ((Equiv.refl (ListTup M k)).prodCongr (Equiv.refl (Fin q × Fin q)))).prodCongr
          (dualListEquiv (M := M) (k := k) hB))
        ((((dualListEquiv (M := M) (k := k) hA)).prodCongr
            ((Equiv.refl (ListTup M k)).prodCongr (Equiv.refl (Fin q × Fin q)))).prodCongr
          (dualListEquiv (M := M) (k := k) hB)) := by
    have ht : transferProj M k r = (transferProj M k r).submatrix
        ((Equiv.refl (ListTup M k)).prodCongr (Equiv.refl (Fin q × Fin q)))
        ((Equiv.refl (ListTup M k)).prodCongr (Equiv.refl (Fin q × Fin q))) := by
      ext ⟨a, x⟩ ⟨a', x'⟩; rfl
    rw [dual_returning_to _ hA, dual_returning_to _ hB, ht, kronecker_submatrix_equiv, kronecker_submatrix_equiv,
      ← ht]
  have h0 := dual_returning_to (M := M) (k := k)
    (placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass) hX
  dsimp only [stringGluingK', gluing]
  rw [h0, h1, h2, h3, h4, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  rfl

/-- **7g (iii) at `K′`** from 7g (iii) at the shore. -/
theorem stringPassagesGluing_dual
    {cJ : Matrix ((ListTup M k × (Fin q × Fin q)) × S) (S × (ListTup M k × (Fin q × Fin q))) ℂ}
    {c : ∀ T : List Bool, Matrix ((ListTup M k × strType q T) × S) (S × (ListTup M k × strType q T)) ℂ}
    (h : StringPassagesGluing M k r cJ c) : StringPassagesGluingK' M k r cJ (dualFamily M k c) := by
  intro S₀ b b' S₁
  have hA : (S₀ ++ [b]).map not = S₀.map not ++ [!b] := List.map_append
  have hB : (b' :: S₁).map not = (!b') :: S₁.map not := rfl
  have hX : ((S₀ ++ [b]) ++ (b' :: S₁)).map not = (S₀.map not ++ [!b]) ++ ((!b') :: S₁.map not) := by
    rw [List.map_append, hA, hB]
  have hK : CommutesPass
      (successiveCarrierPassage (successiveCarrierPassage (c (S₀.map not ++ [!b])) cJ) (c ((!b') :: S₁.map not)))
      (c ((S₀.map not ++ [!b]) ++ ((!b') :: S₁.map not))) (gluing M k r (S₀.map not) (!b) (!b') (S₁.map not)) :=
    h (S₀.map not) (!b) (!b') (S₁.map not)
  have h2 := hK.passRelabel
    (((dualListEquiv (M := M) (k := k) hA).prodCongr
        ((Equiv.refl (ListTup M k)).prodCongr (Equiv.refl (Fin q × Fin q)))).prodCongr
      (dualListEquiv (M := M) (k := k) hB)) (dualListEquiv (M := M) (k := k) hX)
  rw [← stringGluingK'_eq S₀ b b' S₁ hA hX, ← successiveCarrierPassage_passRelabel, ← successiveCarrierPassage_passRelabel,
    ← dualFamily_to c hX, ← dualFamily_to c hA, ← dualFamily_to c hB] at h2
  exact h2

end SymPlGH.Paper.Section15Steps.Corner
