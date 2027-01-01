module

public import SymPlGH.Paper.Section15StepsLiftsRealisableProjectionsProductRealisable
public import SymPlGH.Paper.Section15StepsLiftsStringRealisations
public import SymPlGH.Paper.Section15StepsLiftsRealisationRealisable
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyKeepsBank

/-!
# Section 15.11, Lemma 15.46: the realisations of the lifts of the strings are realisable

At a place, with the charts of the charged supports, the readouts of the strings built letter by letter
(`placeReadout`) are realisable, from `H ⊗ W ⊗ M` to `𝒩 ⊗ (Vᵛ V Vᵛ V)^n`, and the passages of the lift of every string,
read through its realisation `ρ_W = J_W A_W`, are realisable.

* `successiveCablePassage_eq_regroup`: the passage of a string `U S` through `Y` is the passage of `S`, then that of
  `U`, between regroupings.
* `stringWC_wire`, `stringWC_split_realisable`: the identity of a string, and `l W → [l] ⊗ W`.
* `stringPass_realisable_of`, `stringThrough_realisable`, `cutStringThrough_realisable`: the passages of the strings
  through the padded strings, letter by letter.
* `capRow_realisable`: the readout of the empty string, the normalised cap of the leg.
* `stringJ_realisable`: every readout `J_W` is realisable.
* `placeScale_field`: the scales `ν_W` are nonzero numbers of the field.
* `string_passagesRealised`: **the realisation of the lift of a string is realisable** (`PassagesRealised`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open WordChart SymPlGH.Evaluation.Odd.Record

section Generic

/-- **The passage of a string `U S` through `Y`, letter by letter**: the passage of `S`, then that of `U`, between
the regroupings `(U S) Y → U (S Y)`, `U (Y S) → (U Y) S` and `(Y U) S → Y (U S)`. -/
theorem successiveCablePassage_eq_regroup {Y U V : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (left : Matrix (Y × U) (U × Y) ℂ) (right : Matrix (Y × V) (V × Y) ℂ) :
    successiveCablePassage left right =
      coordRelabel (Equiv.prodAssoc Y U V).symm * (left ⊗ₖ (1 : Matrix V V ℂ)) *
        coordRelabel (Equiv.prodAssoc U Y V) * ((1 : Matrix U U ℂ) ⊗ₖ right) *
        coordRelabel (Equiv.prodAssoc U V Y).symm := by
  ext ⟨y, u, s⟩ ⟨⟨v, t⟩, y'⟩
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, coordRelabel_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]

end Generic

section Charged

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (d : FineCodeData M.X S.charts.right S.charts.left)
  {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "K" => shoreKindCharts M
local notation "LC" => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

include xfer in
/-- **The identity of a string of fine classes is realisable.** -/
theorem stringWC_wire (L : List FineLetter) : (stringWC M (d := d) L).Realisable (stringWC M (d := d) L) 1 :=
  fineToLocal_zero xfer (stringWire_one_mem d L)

include xfer conj keep in
/-- **The passage of a string of fine classes through a wire is realisable** when those of the fine classes are,
with self-adjoint blocks (so that a dual letter passes as the letter). -/
theorem stringPass_realisable_of {Tw : Type} [Fintype Tw] [DecidableEq Tw] {Yc : WordChart LP Tw}
    (hY : Yc.Realisable Yc 1) (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ)
    (hh : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (c b) a a')ᴴ = passageBlock (c b) a a')
    (hc : ∀ b : Bool, ((fineWordAt M d b).tensor Yc).Realisable (Yc.tensor (fineWordAt M d b)) (c b)) :
    ∀ L : List FineLetter,
      ((stringWC M (d := d) L).tensor Yc).Realisable (Yc.tensor (stringWC M (d := d) L)) (stringPass d c L)
  | [] => by
    rw [stringWC_nil M d]
    refine (hY.unitLeft_symm.comp (hY.unitRight C conj keep)).of_eq ?_
    ext ⟨t, ⟨⟩⟩ ⟨⟨⟩, t'⟩
    simp [stringPass, Matrix.mul_apply, coordRelabel_apply, Matrix.one_apply, eq_comm]
  | l :: L => by
    have ih := stringPass_realisable_of hY c hh hc L
    have hU := fineWordAt_wire M xfer (d := d) l.1
    have hS := stringWC_wire M xfer d L
    rw [stringWC_cons M d]
    have r1 := Realisable.assocR hU hS hY
    have r2 := hU.tensor ih
    have r3 := Realisable.assocL hU hY hS
    have r4 := (hc l.1).tensor hS
    have r5 := Realisable.assocR hY hU hS
    refine ((((r1.comp r2).comp r3).comp r4).comp r5).of_eq ?_
    show _ = successiveCablePassage (letterPass d c l) (stringPass d c L)
    rw [letterPass_eq_of_herm d c hh, successiveCablePassage_eq_regroup]
    simp only [Matrix.mul_assoc]

variable {M} in
/-- The empty string beside a wire is the wire. -/
def nilProdEquiv (X : Type) : stringWire d [] × X ≃ X := Equiv.punitProd X

variable {M} in
/-- The cap of the leg, onto the realised string of the empty string. -/
def nilCap : Matrix (G × strType q (realPow (wordLen ([] : List FineLetter)))) (G × strType q [false, true]) ℂ :=
  cap M sort

include xfer roots conj keep in
/-- **The readout of the empty string is realisable**: `λ⁻¹ ev`, for `λ` a nonzero number of the field. -/
theorem capRow_realisable (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc) (lam : ℂ) (hlam : lam ≠ 0)
    (hK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = lam) :
    (((LC).tensor (Ls [false])).tensor ((stringWC M (d := d) []).tensor ((LC).tensor (Ls [true])))).Realisable
      ((LC).tensor (Ls (realPow (wordLen ([] : List FineLetter))))) (capRow M d sort pc lam) := by
  obtain ⟨t, ht⟩ := hK
  have ht0 : t⁻¹ ≠ 0 := inv_ne_zero fun h => hlam (by rw [← ht, h, map_zero])
  have hti : D.presentation.field.complexEmbedding t⁻¹ = lam⁻¹ := by rw [map_inv₀, ht]
  have hper : 0 < period := Nat.pos_of_ne_zero (NeZero.ne period)
  have hLC := listChart_wire (M := M) xfer positive sort
  have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have s1 : (((LC).tensor (Ls [false])).tensor ((stringWC M (d := d) []).tensor ((LC).tensor (Ls [true])))).Realisable
      (((LC).tensor (Ls [false])).tensor ((LC).tensor (Ls [true])))
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
        coordRelabel (nilProdEquiv d (G × strType q [true])).symm) := by
    rw [stringWC_nil M d]
    exact hH.tensor hM.unitLeft_symm
  have s2 := (legHs_realisable M xfer roots conj keep sort positive hpc).tensor
    (legMs_realisable M xfer roots conj keep sort positive hpc)
  have s3 : (((LC).tensor (Ls [false])).tensor ((LC).tensor (Ls [true]))).Realisable ((LC).tensor (Ls [false, true]))
      (strConcatTo (K) sort [false] [true] [false, true] rfl) :=
    concatsRealisable_kinds M xfer roots conj keep sort positive [false] [true]
  have s4 : ((LC).tensor (Ls [false, true])).Realisable ((LC).tensor (Ls (realPow (wordLen ([] : List FineLetter)))))
      (nilCap (M := M) sort) := (capRealisable (M := M) sort hl hr xfer positive hper conj keep).1
  have h := (((s1.comp s2).comp s3).comp s4).smul ht0
  rw [hti] at h
  refine h.of_eq ?_
  have e1 : nilCap (M := M) sort * (strConcatTo (K) sort [false] [true] [false, true] rfl *
      (legHs (K) sort pc ⊗ₖ legMs (q := q) sort pc)) =
      (legCap (K) sort pc).submatrix (Prod.fst : G × strType q (realPow (wordLen ([] : List FineLetter))) → G) id := by
    ext z p
    show ((cupMap (shoreFamily M) (q := q) sort)ᴴ * (strConcatTo (K) sort [false] [true] [false, true] rfl *
      (legHs (K) sort pc ⊗ₖ legMs (q := q) sort pc))) z.1 p = legCap (K) sort pc z.1 p
    unfold legCap
    rw [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (strConcatTo (K) sort [false] [true] [false, true] rfl), ← Matrix.mul_assoc, e1]
  ext z ⟨h, u, m⟩
  simp only [capRow, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, id, smul_eq_mul,
    Matrix.kroneckerMap_apply]
  congr 1
  have key : ∀ m', (nilProdEquiv d (G × strType q [true])).symm m' = (u, m) ↔ m' = m :=
    fun m' => ⟨fun e => congrArg Prod.snd e, fun e => by subst e; rfl⟩
  rw [Finset.sum_eq_single (h, m)]
  · simp [coordRelabel_apply, key, Matrix.one_apply]
  · rintro ⟨h', m'⟩ - hne
    have : ¬ (h' = h ∧ m' = m) := fun e => hne (by rw [e.1, e.2])
    by_cases e1 : h' = h
    · have e2 : ¬ m' = m := fun e2 => this ⟨e1, e2⟩
      simp [coordRelabel_apply, key, Matrix.one_apply, e2]
    · simp [Matrix.one_apply, e1]
  · simp

include xfer conj keep in
/-- **The passages of a string of fine classes through the padded strings are realisable**, letter by letter. -/
theorem stringThrough_realisable (positive : 0 < q) {pc : G → ℂ}
    (FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T))
    (T : List Bool) (L : List FineLetter) :
    ((stringWC M (d := d) L).tensor ((LC).tensor (Ls (padded T)))).Realisable
      (((LC).tensor (Ls (padded T))).tensor (stringWC M (d := d) L)) (stringThrough M d sort pc FP T L) :=
  stringPass_realisable_of M xfer conj keep d
    (Realisable.one_tensor_one (listChart_wire (M := M) xfer positive sort) (legString_wire (M := M) C positive (padded T)))
    (paddedFinePass M d sort pc FP T) (finePassOf_blocks_herm M d sort pc (FP T))
    (finePassOf_realisable M conj keep d sort (FP T)) L

include xfer roots conj keep in
/-- **The passages of a string of fine classes through the padded strings, cut to the strings returning to the
place, are realisable**: `c_{W, T⁺} (1 ⊗ (T⁺)^c)`. -/
theorem cutStringThrough_realisable (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (T : List Bool) (L : List FineLetter) :
    ((stringWC M (d := d) L).tensor ((LC).tensor (Ls (padded T)))).Realisable
      (((LC).tensor (Ls (padded T))).tensor (stringWC M (d := d) L))
      (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L) := by
  have ret := (stringWC_wire M xfer d L).tensor
    (kindList_returning_realisable M xfer roots conj keep sort positive hpc (padded T))
  exact (ret.comp (stringThrough_realisable M xfer conj keep d sort positive FP T L)).of_eq rfl

include xfer conj keep in
/-- **A string `l W` is the string of one letter beside `W`**: `l W → [l] ⊗ W` is realisable. -/
theorem stringWC_split_realisable (l : FineLetter) (L : List FineLetter) :
    (stringWC M (d := d) (l :: L)).Realisable ((stringWC M (d := d) [l]).tensor (stringWC M (d := d) L))
      (coordRelabel (stringAppendEquiv d [l] L).symm) := by
  have h := ((fineWordAt_wire M xfer (d := d) l.1).unitRight C conj keep).tensor (stringWC_wire M xfer d L)
  rw [stringWC_cons M d l L, stringWC_cons M d l [], stringWC_nil M d]
  refine h.of_eq ?_
  ext ⟨⟨x, u⟩, w⟩ ⟨x', w'⟩
  obtain ⟨⟩ := u
  simp only [coordRelabel_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodPUnit_apply]
  show _ = if ((x, w) : fineWire d l.1 × stringWire d L) = (x', w') then (1 : ℂ) else 0
  by_cases h1 : x = x' <;> by_cases h2 : w = w' <;> simp [h1, h2]

include conj keep in
/-- **A concatenation of strings with lists adjoined, onto any reading of the concatenated string, is realisable.** -/
theorem strConcatTo_realisable (hconc : ConcatsRealisable (M := M) (sort := sort)) (S₁ S₂ S₁₂ : List Bool)
    (h : S₁ ++ S₂ = S₁₂) :
    (((LC).tensor (Ls S₁)).tensor ((LC).tensor (Ls S₂))).Realisable ((LC).tensor (Ls S₁₂))
      (strConcatTo (K) sort S₁ S₂ S₁₂ h) := by
  subst h
  exact hconc S₁ S₂

include xfer roots conj keep in
/-- **Every readout of a string built letter by letter is realisable**, from `H ⊗ W ⊗ M` to
`𝒩 ⊗ (Vᵛ V Vᵛ V)^n`: the cap for `∅`, the readout of the letter for `[l]`, and the planar composite
`ε (J_{[l]} ⊗ J_W)(1 ⊗ F_W)` for `l W`. -/
theorem stringJ_realisable (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    (FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T))
    (lam : ℂ) (hlam : lam ≠ 0) (hK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = lam) :
    ∀ L : List FineLetter,
      (((LC).tensor (Ls [false])).tensor ((stringWC M (d := d) L).tensor ((LC).tensor (Ls [true])))).Realisable
        ((LC).tensor (Ls (realPow (wordLen L)))) (stringJ M d sort pc FP lam L)
  | [] => capRow_realisable M xfer roots conj keep d sort positive hpc lam hlam hK
  | [(b, false)] => letterString_realisable M xfer roots conj keep d sort positive hpc b
  | [(b, true)] => letterString_realisable M xfer roots conj keep d sort positive hpc b
  | l :: l' :: L => by
    have ih := stringJ_realisable positive hpc FP lam hlam hK (l' :: L)
    have hLC := listChart_wire (M := M) xfer positive sort
    have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
    have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
    have hX1 := stringWC_wire M xfer d [l]
    have hX2 := stringWC_wire M xfer d (l' :: L)
    have hunit := unitRealisable_kinds M xfer roots sort
    have hconc := concatsRealisable_kinds M xfer roots conj keep sort positive
    have hΩ := capVec_realisable M xfer conj keep sort hunit hconc positive pc
      (legHs_realisable M xfer roots conj keep sort positive hpc) (legMs_realisable M xfer roots conj keep sort positive hpc)
    have hD := liftHostPass_realisable M xfer conj keep sort hconc positive (pc := pc) hX2
      (cX := fun T => stringThrough M d sort pc FP T (l' :: L))
      (stringThrough_realisable M xfer conj keep d sort positive FP [] (l' :: L))
    have hF := hostSplitMap_realisable C conj keep hH hX2 hM _ _ hΩ hD
    have js := juxtSplit_realisable hH hM hX1 hX2 (stringAppendEquiv d [l] (l' :: L))
      (stringWC_split_realisable M xfer conj keep d l (l' :: L)) _ hF
    have hJ : (((LC).tensor (Ls [false])).tensor ((stringWC M (d := d) [l]).tensor ((LC).tensor (Ls [true])))).Realisable
        ((LC).tensor (Ls (realPow (wordLen [l])))) (letterString M d sort pc l) := by
      obtain ⟨b, dual⟩ := l
      cases dual
      · exact letterString_realisable M xfer roots conj keep d sort positive hpc b
      · exact letterString_realisable M xfer roots conj keep d sort positive hpc b
    have jj := hJ.tensor ih
    have cc := strConcatTo_realisable M conj keep sort hconc (realPow (wordLen [l])) (realPow (wordLen (l' :: L)))
      (realPow (wordLen ([l] ++ l' :: L))) (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append])
    refine ((js.comp jj).comp cc).of_eq ?_
    rw [stringJ_cons_cons, readout_juxt_eq (juxtMat M d sort pc FP [l] (l' :: L) (letterString M d sort pc l)
      (stringJ M d sort pc FP lam (l' :: L)))
      (strConcatTo (shoreKindCharts M) sort (realPow (wordLen [l])) (realPow (wordLen (l' :: L)))
        (realPow (wordLen ([l] ++ l' :: L))) (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]))
      (letterString M d sort pc l) (stringJ M d sort pc FP lam (l' :: L)) (hostSplitter FP (l' :: L))
      (stringAppendEquiv d [l] (l' :: L)) (fun z h w m => rfl)]
    rfl

include M in
/-- **The scales of the strings at a place are nonzero numbers of the field.** -/
theorem placeScale_field : ∀ L : List FineLetter,
    placeScale pair L ≠ 0 ∧ ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = (placeScale pair L : ℂ)
  | [] => ⟨by simp [placeScale, stringNu], 1, by simp [placeScale, stringNu]⟩
  | l :: L => by
    obtain ⟨h1, t1, ht1⟩ := letterNu_field M (fineSize pair l.1) (fineSize_pos (M := M) l.1)
    obtain ⟨h2, t2, ht2⟩ := placeScale_field L
    have e : placeScale pair (l :: L) =
        ((fineSize pair l.1 : ℕ) : ℝ) * ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) *
          placeScale pair L := rfl
    refine ⟨by rw [e]; exact mul_ne_zero h1 h2, t1 * t2, ?_⟩
    rw [map_mul, ht1, ht2, e]
    push_cast
    ring

include xfer roots conj keep in
/-- **Lemma 15.46: the realisation of the lift of a string is realisable** (`PassagesRealised`): at a place, for every
string `W` and every lift of `W`, the passages of the lift read through `ρ_W = J_W A_W` are realisable. -/
theorem string_passagesRealised (positive : 0 < q) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T} (L : List FineLetter)
    (Yw : LiftedString (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) L) :
    PassagesRealised Yw (wordLen L) (realOfString (placeReadout M d sort pc FPc) Yw) (placeScale pair L) := by
  obtain ⟨hP, hPh, hQ, lam, hlam, hgram, hlamK⟩ := place_leg_facts M sort hpc
  obtain ⟨hν, hνK⟩ := placeScale_field M L
  obtain ⟨-, hlam0⟩ := place_legCap_gram hpc
  have hl0 : ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast hlam0.ne'
  have hl0K : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t =
      ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) :=
    ⟨(pair.rightSupport.card : D.presentation.field.K) * pair.leftSupport.card * (q : D.presentation.field.K)⁻¹, by
      rw [map_mul, map_mul, map_inv₀, map_natCast, map_natCast, map_natCast]; push_cast; rfl⟩
  exact passagesRealised_of_readout M xfer conj keep sort (unitRealisable_kinds M xfer roots sort)
    (concatsRealisable_kinds M xfer roots conj keep sort positive) positive (stringWC_wire M xfer d L) Yw (wordLen L)
    (placeReadout M d sort pc FPc L)
    (stringJ_realisable M xfer roots conj keep d sort positive hpc _ _ hl0 hl0K L)
    (legHs_realisable M xfer roots conj keep sort positive hpc) (legMs_realisable M xfer roots conj keep sort positive hpc)
    (fun T => cutStringThrough_realisable M xfer roots conj keep d sort positive hpc T L)
    lam hlam hgram hP hQ _ hν hνK hlamK

end Charged

end SymPlGH.Paper.Section15Steps
