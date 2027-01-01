module

public import SymPlGH.Evaluation.Odd.Record.CompReaderRef

/-!
# The action of a comparison code in the middle of a pair (Section 15)

See Section 15.

A code `J` realized in an opened word by an isometry `emb` acts in the middle of a pair `Y₁ ⊗ Y₂` through an action
`Act_w` of the coordinates `w` of the opened word: the point `x` acts by `Σ_w emb_(w x) Act_w` (`middleAction`). When
the action of the coordinates is natural for a code `t` passing the first letter, the opened word and the second
letter (the action square), the passage of `t` through the opened word keeps the range of `J`, and the crossing of
`t` into `J` sends the reference copy into itself, the action of the reference points is natural in the middle with the
crossing read at the reference copy (`middleAction_natural`), the field `natural` of `PairReaderParts`.

The crossing sends the reference copy into itself when the passage through the opened word does
(`KeepsCol`, `restrict_keepCol`). The pins pass the copied points literally in both directions, by the point flips and
the unitarity of the crossings for an outer code (`keepsCol_of_pointFlips`, `oldCable_keepsCol`), and by the mixed
point flips and the unitarity of the passages for a new code (`keepsCol_adjoint_of_flip`, `cable_keepsCol`), so the
crossings of all the codes into a comparison code keep its reference copy as columns too (`openedNewCodes_col`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Keep

variable {X Y U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- A passage **keeps the columns of a set of coordinates** when its blocks send no coordinate of the set out of the
set. -/
def KeepsCol (C : Matrix (X × U) (U × X) ℂ) (g : X → Prop) : Prop :=
  ∀ u i x x', g x' → ¬ g x → passageBlock C u i x x' = 0

/-- Keeping a column is invariant under an equivalent predicate. -/
theorem KeepsCol.of_iff {C : Matrix (X × U) (U × X) ℂ} {g g' : X → Prop} (h : KeepsCol C g) (e : ∀ x, g x ↔ g' x) :
    KeepsCol C g' :=
  fun u i x x' hx' hx => h u i x x' ((e x').2 hx') (fun h' => hx ((e x).1 h'))

/-- The successive passage keeps the columns of the first factor kept by the first passage. -/
theorem keepsCol_successive_left {A : Matrix (X × U) (U × X) ℂ} (B : Matrix (Y × U) (U × Y) ℂ) {g : X → Prop}
    (h : KeepsCol A g) : KeepsCol (successiveCarrierPassage A B) (fun p => g p.1) := by
  intro u i x x' hx' hx
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.kroneckerMap_apply, h k i x.1 x'.1 hx' hx, zero_mul]

/-- The successive passage keeps the products of the columns kept by the two passages. -/
theorem keepsCol_successive {A : Matrix (X × U) (U × X) ℂ} {B : Matrix (Y × U) (U × Y) ℂ} {g : X → Prop}
    {g' : Y → Prop} (h : KeepsCol A g) (h' : KeepsCol B g') :
    KeepsCol (successiveCarrierPassage A B) (fun p => g p.1 ∧ g' p.2) := by
  intro u i x x' hx' hx
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.kroneckerMap_apply]
  by_cases h₁ : g x.1
  · have h₂ : ¬ g' x.2 := fun h₂ => hx ⟨h₁, h₂⟩
    rw [h' u k x.2 x'.2 hx'.2 h₂, mul_zero]
  · rw [h k i x.1 x'.1 hx'.1 h₁, zero_mul]

/-- **A unitary matrix with a literal row has the literal column**: if the row `r` of `C` is the coordinate row of
`c`, then the column `c` of `C` is the coordinate column of `r`. -/
theorem col_of_row_literal {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {C : Matrix I J ℂ} (hC : C * Cᴴ = 1) {r : I} {c : J} (hrow : ∀ z, C r z = if z = c then 1 else 0) (x : I) :
    C x c = if x = r then 1 else 0 := by
  have e := congrFun (congrFun hC x) r
  rw [Matrix.mul_apply] at e
  have hz : ∀ z, C x z * Cᴴ z r = if z = c then C x z else 0 := by
    intro z
    rw [Matrix.conjTranspose_apply, hrow]
    by_cases hz : z = c
    · simp [hz]
    · simp [hz]
  simp only [hz, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e
  rw [e, Matrix.one_apply]

/-- **A point carrying the point flips is kept by the crossings into its line**, as columns: by the unitarity of the
crossings. -/
theorem keepsCol_of_pointFlips {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {s : σ} {p : F.X s}
    (flips : F.PointFlips s p) (t : σ) : KeepsCol (F.cross t s) (· = p) := by
  intro u i x x' hx' hx
  subst hx'
  change F.cross t s (x, u) (i, x') = 0
  have h := col_of_row_literal (F.unitary t s).2 (r := (x', i)) (c := (i, x')) (fun z => flips t i z) (x, u)
  rw [h]
  have hne : ¬ (x, u) = (x', i) := fun h' => hx (Prod.ext_iff.mp h').1
  exact ite_eq_right_iff.mpr fun h' => absurd h' hne

/-- **The inverse of a unitary passage crossed literally by a point keeps that point as columns.** -/
theorem keepsCol_adjoint_of_flip {K Z : Type} [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z]
    {C : Matrix (K × Z) (Z × K) ℂ} (hiso : Cᴴ * C = 1) {r : Z}
    (hflip : ∀ x, passageBlock C x r = if x = r then 1 else 0) : KeepsCol Cᴴ (· = r) := by
  intro u i x x' hx' hx
  subst hx'
  change star (C (i, x') (x, u)) = 0
  -- the column `(x', i)` of `C` is literal, so its row `(i, x')` is literal
  have hcol : ∀ z, Cᴴ (x', i) z = if z = (i, x') then 1 else 0 := by
    intro z
    rw [Matrix.conjTranspose_apply]
    have e := congrFun (congrFun (hflip z.2) z.1) i
    change C (z.1, z.2) (x', i) = _ at e
    rw [e]
    obtain ⟨z₁, z₂⟩ := z
    by_cases h₁ : z₂ = x' <;> by_cases h₂ : z₁ = i <;> simp [h₁, h₂, Matrix.one_apply]
  have hC : Cᴴ * Cᴴᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hiso
  have h := col_of_row_literal hC hcol (x, u)
  change star (C (i, x') (x, u)) = 0
  have e : star (C (i, x') (x, u)) = Cᴴ (x, u) (i, x') := (Matrix.conjTranspose_apply _ _ _).symm
  rw [e, h]
  have hne : ¬ (x, u) = (x', i) := fun h' => hx (Prod.ext_iff.mp h').1
  exact ite_eq_right_iff.mpr fun h' => absurd h' hne

end Keep

section Restrict

variable {A W H Λ : Type} [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H]
  [Fintype Λ] [DecidableEq Λ]

/-- **A restriction of a matrix keeping the columns of a pin keeps the points of that pin as columns.** -/
theorem restrict_keepCol (J : Matrix (A × W) H ℂ) (e : H ≃ A × Λ) (hA : ∀ a w x, a ≠ (e x).1 → J (a, w) x = 0)
    (r : A) (B : Matrix (A × W) (A × W) ℂ) (hB : ∀ x x', x'.1 = r → x.1 ≠ r → B x x' = 0) (x y : H)
    (hy : (e y).1 = r) (hx : (e x).1 ≠ r) : (Jᴴ * B * J) x y = 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun w' _ => Finset.sum_eq_zero fun w _ => ?_
  by_cases hw' : w'.1 = r
  · by_cases hw : w.1 = r
    · have hJ : J w x = 0 := by
        obtain ⟨a, v⟩ := w
        exact hA a v x (fun h => hx (h ▸ hw))
      rw [hJ, star_zero, zero_mul, zero_mul]
    · rw [hB w w' hw' hw, mul_zero, zero_mul]
  · have hJ : J w' y = 0 := by
      obtain ⟨a, v⟩ := w'
      exact hA a v y (fun h => hw' (h.trans hy))
    rw [hJ, mul_zero]

/-- A sum over the points vanishing off the image of an injective map is the sum over the image. -/
theorem sum_eq_sum_image_of_vanish {M : Type} [AddCommMonoid M] {ι : Λ → H} (hinj : Function.Injective ι)
    (f : H → M) (hf : ∀ x, (∀ l, x ≠ ι l) → f x = 0) : ∑ x, f x = ∑ l, f (ι l) := by
  rw [← Finset.sum_image (fun a _ b _ h => hinj h)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hf x fun l h => hx ?_
  rw [h]
  exact Finset.mem_image_of_mem ι (Finset.mem_univ l)

end Restrict

section Middle

variable {X H Λ U Y₁ Y₂ : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H] [Fintype Λ] [DecidableEq Λ]
  [Fintype U] [DecidableEq U] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- **The action of a point of a code in the middle of a pair**: `Σ_w emb_(w x) Act_w`. -/
def middleAction (emb : Matrix X H ℂ) (Act : X → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (x : H) :
    Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ :=
  ∑ w, emb w x • Act w

/-- **The action of the reference points in the middle is natural** (Lemma 15.17, the action square): from the
naturality of the action of the coordinates of the opened word, the range of the code kept by the passage, and the
crossing read at the reference copy. -/
theorem middleAction_natural {R₁ : Matrix (Y₁ × U) (U × Y₁) ℂ} {R₂ : Matrix (Y₂ × U) (U × Y₂) ℂ}
    {Ct : Matrix (X × U) (U × X) ℂ} {L : Matrix (H × U) (U × H) ℂ} (emb : Matrix X H ℂ) (embIso : embᴴ * emb = 1)
    (Act : X → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) {ι : Λ → H} (hinj : Function.Injective ι)
    (hAct : ∀ a c w, passageBlock (successiveCarrierPassage R₁ R₂) a c * Act w =
      ∑ h₁, ∑ h₂, ∑ w', Ct (w', h₂) (h₁, w) • (Act w' * (passageBlock R₁ h₁ c ⊗ₖ passageBlock R₂ a h₂)))
    (hrng : ∀ u i, passageBlock Ct u i * (emb * embᴴ) = (emb * embᴴ) * passageBlock Ct u i)
    (hL : ∀ u i, passageBlock L u i = embᴴ * passageBlock Ct u i * emb)
    (hcol : ∀ h₂ h₁ l x, (∀ l', x ≠ ι l') → L (x, h₂) (h₁, ι l) = 0) (a c : U) (l : Λ) :
    passageBlock (successiveCarrierPassage R₁ R₂) a c * middleAction emb Act (ι l) =
      ∑ h₁, ∑ h₂, ∑ l', L (ι l', h₂) (h₁, ι l) •
        (middleAction emb Act (ι l') * (passageBlock R₁ h₁ c ⊗ₖ passageBlock R₂ a h₂)) := by
  -- the passage of the point through the opened word, read at the reference copy
  have key : ∀ h₂ h₁ w', ∑ w, Ct (w', h₂) (h₁, w) * emb w (ι l) =
      ∑ l', emb w' (ι l') * L (ι l', h₂) (h₁, ι l) := by
    intro h₂ h₁ w'
    have hB : passageBlock Ct h₂ h₁ * emb = emb * passageBlock L h₂ h₁ := by
      calc passageBlock Ct h₂ h₁ * emb = passageBlock Ct h₂ h₁ * (emb * embᴴ) * emb := by
            rw [Matrix.mul_assoc (passageBlock Ct h₂ h₁), Matrix.mul_assoc emb, embIso, Matrix.mul_one]
        _ = emb * embᴴ * passageBlock Ct h₂ h₁ * emb := by rw [hrng]
        _ = emb * passageBlock L h₂ h₁ := by rw [hL]; simp only [Matrix.mul_assoc]
    have e := congrFun (congrFun hB w') (ι l)
    rw [Matrix.mul_apply, Matrix.mul_apply] at e
    change ∑ w, Ct (w', h₂) (h₁, w) * emb w (ι l) = ∑ x, emb w' x * L (x, h₂) (h₁, ι l) at e
    rw [e]
    exact sum_eq_sum_image_of_vanish hinj _ fun x hx => by rw [hcol h₂ h₁ l x hx, mul_zero]
  unfold middleAction
  rw [Finset.mul_sum]
  simp only [Matrix.mul_smul, hAct, Finset.smul_sum, smul_smul]
  -- regroup the coordinates of the opened word through `key`
  calc ∑ w, ∑ h₁, ∑ h₂, ∑ w', (emb w (ι l) * Ct (w', h₂) (h₁, w)) •
        (Act w' * (passageBlock R₁ h₁ c ⊗ₖ passageBlock R₂ a h₂))
      = ∑ h₁, ∑ h₂, ∑ w', (∑ w, Ct (w', h₂) (h₁, w) * emb w (ι l)) •
        (Act w' * (passageBlock R₁ h₁ c ⊗ₖ passageBlock R₂ a h₂)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun w _ => by rw [mul_comm]
    _ = ∑ h₁, ∑ h₂, ∑ w', ∑ l', (emb w' (ι l') * L (ι l', h₂) (h₁, ι l)) •
        (Act w' * (passageBlock R₁ h₁ c ⊗ₖ passageBlock R₂ a h₂)) := by
        simp only [key, Finset.sum_smul]
    _ = _ := by
        refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Matrix.smul_mul, smul_smul, mul_comm]

end Middle

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **The passage of an outer code through an opened word keeps the copied pins as columns.** -/
theorem oldCable_keepsCol (r : ∀ s, S.outer.X s) (flips : ∀ s, S.outer.PointFlips s (r s)) (o : Bool)
    (w : List (Fin (Charged.dLetters period))) :
    KeepsCol (oldCable S o w) (fun x : openedIdx S w => x.1 = (r false, r true)) := by
  have hpin : KeepsCol ((pinCarrier S).pass o) (fun p : oneSlotPt S => p.1 = r false ∧ p.2 = r true) :=
    keepsCol_successive (keepsCol_of_pointFlips S.outer (flips false) o)
      (keepsCol_of_pointFlips S.outer (flips true) o)
  exact (keepsCol_successive_left ((oldWordCarrier S w).pass o) hpin).of_iff fun x => by
    rw [Prod.ext_iff]

/-- **The passage of a new code through an opened word keeps the copied pins as columns** when the copied points
cross the code literally. -/
theorem cable_keepsCol (O : OpenedCode S) (r : ∀ s, S.outer.X s)
    (hflip : ∀ o x, passageBlock (oldMix S O.code O.word O.emb o) x (r o) = if x = r o then 1 else 0)
    (w : List (Fin (Charged.dLetters period))) :
    KeepsCol (O.cable w) (fun x : openedIdx S w => x.1 = (r false, r true)) := by
  have hpin : KeepsCol (successiveCarrierPassage (oldMix S O.code O.word O.emb false)ᴴ
      (oldMix S O.code O.word O.emb true)ᴴ) (fun p : oneSlotPt S => p.1 = r false ∧ p.2 = r true) :=
    keepsCol_successive (keepsCol_adjoint_of_flip (O.oldMix_unitary false).1 (hflip false))
      (keepsCol_adjoint_of_flip (O.oldMix_unitary true).1 (hflip true))
  exact (keepsCol_successive_left (O.wordCable w) hpin).of_iff fun x => by
    rw [Prod.ext_iff]

/-- **The crossings of all the codes of the opened family into a comparison code send its reference copy into
itself** (Lemma 15.17: the input `c` goes into the output `c`). -/
theorem openedNewCodes_col {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
    (J : τ) {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : (Dt J).code.H ≃ oneSlotPt S × Λ)
    (hA : ∀ a w x, a ≠ (e x).1 → (Dt J).emb (a, w) x = 0) (r : ∀ s, S.outer.X s)
    (flips : ∀ s, S.outer.PointFlips s (r s))
    (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (r o) =
      if x = r o then 1 else 0)
    (t : Bool ⊕ τ) (h₂ h₁ : ((openedNewCodes Dt L).family.code t).H) (l : Λ) (x : (Dt J).code.H)
    (hx : ∀ l', x ≠ e.symm ((r false, r true), l')) :
    (openedNewCodes Dt L).family.T t (Sum.inr J) (x, h₂) (h₁, e.symm ((r false, r true), l)) = 0 := by
  have hx' : (e x).1 ≠ (r false, r true) := fun h => hx (e x).2 (by rw [← h]; exact (e.symm_apply_apply x).symm)
  have hy : (e (e.symm ((r false, r true), l))).1 = (r false, r true) := by rw [e.apply_symm_apply]
  rcases t with o | t
  · have hb := passageBlock_oldMix S (Dt J).code (Dt J).word (Dt J).emb o h₂ h₁
    exact (congrFun (congrFun hb x) _).trans (restrict_keepCol (Dt J).emb e hA (r false, r true) _
      (fun y y' hy' hy => oldCable_keepsCol r flips o (Dt J).word h₂ h₁ y y' hy' hy) x _ hy hx')
  · change ((Dt J).embᴴ * passageBlock ((Dt t).cable (Dt J).word) h₂ h₁ * (Dt J).emb) x _ = 0
    exact restrict_keepCol (Dt J).emb e hA (r false, r true) _
      (fun y y' hy' hy => cable_keepsCol (Dt t) r (hflip t) (Dt J).word h₂ h₁ y y' hy' hy) x _ hy hx'

end SymPlGH.Evaluation.Odd.Record
