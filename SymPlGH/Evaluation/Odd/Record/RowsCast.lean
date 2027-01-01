module

public import SymPlGH.Evaluation.Odd.Record.LineCoefficients
public import SymPlGH.Evaluation.Odd.Record.Row.RowCompose
public import SymPlGH.Evaluation.Odd.Record.SelectedNodes
public import SymPlGH.Evaluation.Odd.Record.TypedLines

/-!
# The composition step on lines read on letter lists

See Section 14. The values at the unit of the nodes of an expression act on `F(Y_u)` for the
letter lists `u` of the expression. A map keeping the selected parts at positions `posOf sv → posOf sw`
(identify's `SelMap`) and right-linear carries an expansion in the lines of `sv`, read on `u`, to the
expansion in the lines of `sw` whose coefficients are its row applied to the left index (`map_castLines`).
The row is read by the coefficients of the images of the lines (`rowOf`). The composite node and the
tensor node of an expression are these steps on the values at the unit of their children
(`unitOf_comp_castLines`, `unitOf_tensor_castLines`): for the tensor node the coefficient of a line of
the concatenation is the contraction of the right index of the first child with the left index of the
second at the left block of the second output word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)

/-- **The row of a map** between lines read on letter lists: the coefficient of the line `(b', c, j', 0)`
of `sw` in the image of the line `(b, c, j, 0)` of `sv`. -/
def rowOf (hsize : ∀ b, 0 < M.size b) (sv sw : SelWord R) {v w : List (Fin R.letters)} (ev : sv.letters = v)
    (ew : sw.letters = w) (Y : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim v) L.K)
    (b b' c : Fin M.blocks) (j' : Fin (M.size b')) (j : Fin (M.size b)) : L.K :=
  W.coefOf sw ew (Y *ᵥ W.castLine sv ev b c j ⟨0,hsize c⟩) b' c j' ⟨0,hsize c⟩

/-- **The composition step on lines read on letter lists** (Section 14). -/
theorem map_castLines (hsize : ∀ b, 0 < M.size b) (sv sw : SelWord R) (hw : ∀ s ∈ sw, M.isLine s.1)
    {v w : List (Fin R.letters)} (ev : sv.letters = v) (ew : sw.letters = w)
    (Y : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim v) L.K)
    (right : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) (wordPassage (R.refPassage laws) w) Y)
    (sel : R.SelMap laws Y (R.posOf sv) (R.posOf sw))
    (D : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K) :
    Y *ᵥ (∑ b, ∑ c, ∑ j, ∑ k, D b c j k • W.castLine sv ev b c j k) =
      ∑ b', ∑ c, ∑ j', ∑ k, (∑ b, ∑ j, W.rowOf hsize sv sw ev ew Y b b' c j' j * D b c j k) •
        W.castLine sw ew b' c j' k := by
  subst ev; subst ew
  have sel' : selProj R laws sw * (Y * selProj R laws sv) = Y * selProj R laws sv := by
    rw [R.selProj_eq_selAt laws sw, R.selProj_eq_selAt laws sv]
    exact sel
  have e := W.map_lines hsize hw Y right sel' D
  unfold castLine rowOf coefOf castLine
  simp only [castIdx_rfl, Prod.mk.eta]
  exact e

/-- `α ⊗ I` commutes with a reindexing of the word factor. -/
theorem kron_one_mulVec_comp {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (α : Matrix R.Reg R.Reg L.K) (φ : Y' ≃ Y) (x : R.Reg × Y → L.K) :
    (α ⊗ₖ (1 : Matrix Y' Y' L.K)) *ᵥ (fun q => x (q.1,φ q.2)) =
      fun q => ((α ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ x) (q.1,φ q.2) := by
  funext q
  rw [kron_one_right_mulVec, kron_one_right_mulVec]

/-! ## Rows at lifts -/

section Lifted

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The row of a map between words at lifts**: the coefficient of the line `(b', c, j', 0)` of `tw` at `lw` in the
image of the line `(b, c, j, 0)` of `tv` at `lv`. -/
def rowOfL (hsize : ∀ b, 0 < M.size b) (tv tw : TSel readers) (lv lw : H) {v w : List (Fin n)} (ev : tv.letters = v)
    (ew : tw.letters = w) (Y : Matrix (R.Reg × WordIdx T.dim w) (R.Reg × WordIdx T.dim v) L.K)
    (b b' c : Fin M.blocks) (j' : Fin (M.size b')) (j : Fin (M.size b)) : L.K :=
  W.coefOfL T readers hreaders tw lw ew (Y *ᵥ W.castLineL T readers hreaders tv lv ev b c j ⟨0, hsize c⟩) b' c j'
    ⟨0, hsize c⟩

/-- The row at lifts is the row of the datum between the selected words, of the map read in the coordinates of the
typed words. -/
theorem rowOfL_eq_rowOf (hsize : ∀ b, 0 < M.size b) (tv tw : TSel readers) (lv lw : H) {v w : List (Fin n)}
    (ev : tv.letters = v) (ew : tw.letters = w) (Y : Matrix (R.Reg × WordIdx T.dim w) (R.Reg × WordIdx T.dim v) L.K)
    (b b' c : Fin M.blocks) (j' : Fin (M.size b')) (j : Fin (M.size b)) :
    W.rowOfL T readers hreaders hsize tv tw lv lw ev ew Y b b' c j' j =
      W.rowOf hsize (T.selWord readers hreaders tv lv) (T.selWord readers hreaders tw lw)
        (T.letters_selWord readers hreaders tv lv ev) (T.letters_selWord readers hreaders tw lw ew)
        (Y.submatrix (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv w lw))
          (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv v lv))) b b' c j' j := by
  unfold rowOfL rowOf coefOfL
  rw [Matrix.submatrix_mulVec_equiv]
  rfl

/-- The right action of the passage of a typed word read in its coordinates. -/
theorem passRightAct_wordPassage_view (u : List (Fin n)) (l : H) (z : R.Reg → L.K) :
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u l)) z =
      (passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l) z).submatrix
        (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv u l)) (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv u l)) := by
  refine passRightAct_reindex _ _ _ _ ?_ ?_ z
  · rw [T.wordPassageAt_eq_reindex laws u l]
    ext ⟨y, v⟩ ⟨u', y'⟩
    simp only [RefPassage.reindex, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id_eq,
      Equiv.symm_apply_apply]
  · rw [T.wordPassageAt_eq_reindex laws u l]
    ext ⟨u', y'⟩ ⟨y, v⟩
    simp only [RefPassage.reindex, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id_eq,
      Equiv.symm_apply_apply]

/-- **The composition step at lifts** (Section 14): a map right-linear between the passages of two typed words and
keeping their selected parts carries an expansion in the lines of the first to the expansion in the lines of the
second with its row applied to the left index. -/
theorem map_castLinesL (hsize : ∀ b, 0 < M.size b) (tv tw : TSel readers) (lv lw : H)
    (hw : ∀ s ∈ T.selWord readers hreaders tw lw, M.isLine s.1) {v w : List (Fin n)} (ev : tv.letters = v)
    (ew : tw.letters = w) (Y : Matrix (R.Reg × WordIdx T.dim w) (R.Reg × WordIdx T.dim v) L.K)
    (right : RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) v lv)
      (wordPassageAt T.σ (T.passage laws) w lw) Y)
    (sel : T.SelMapL laws Y lv tv.pos lw tw.pos)
    (D : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K) :
    Y *ᵥ (∑ b, ∑ c, ∑ j, ∑ k, D b c j k • W.castLineL T readers hreaders tv lv ev b c j k) =
      ∑ b', ∑ c, ∑ j', ∑ k, (∑ b, ∑ j, W.rowOfL T readers hreaders hsize tv tw lv lw ev ew Y b b' c j' j * D b c j k) •
        W.castLineL T readers hreaders tw lw ew b' c j' k := by
  set Ev := (Equiv.refl R.Reg).prodCongr (T.wordEquiv v lv)
  set Ew := (Equiv.refl R.Reg).prodCongr (T.wordEquiv w lw)
  have right' : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word v lv))
      (wordPassage (R.refPassage laws) (T.word w lw)) (Y.submatrix Ew Ev) :=
    RightLin.reindex (T.wordEquiv v lv) (T.wordEquiv w lw) (passRightAct_wordPassage_view (laws := laws) T v lv)
      (passRightAct_wordPassage_view (laws := laws) T w lw) right
  have sel' : R.SelMap laws (Y.submatrix Ew Ev) (R.posOf (T.selWord readers hreaders tv lv))
      (R.posOf (T.selWord readers hreaders tw lw)) := by
    rw [T.posOf_selWord readers hreaders, T.posOf_selWord readers hreaders]
    unfold RecordDatum.SelMap
    have hv : R.selAt laws (T.word v lv) tv.pos = (T.selAtL laws v lv tv.pos).submatrix Ev Ev := by
      unfold LiftedLetters.selAtL
      rw [Matrix.submatrix_submatrix]
      ext ⟨i, y⟩ ⟨i', y'⟩
      simp [Ev]
    have hw' : R.selAt laws (T.word w lw) tw.pos = (T.selAtL laws w lw tw.pos).submatrix Ew Ew := by
      unfold LiftedLetters.selAtL
      rw [Matrix.submatrix_submatrix]
      ext ⟨i, y⟩ ⟨i', y'⟩
      simp [Ew]
    rw [hv, hw', Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, sel]
  have hd := W.map_castLines hsize _ _ hw (T.letters_selWord readers hreaders tv lv ev)
    (T.letters_selWord readers hreaders tw lw ew) _ right' sel' D
  have hA : (∑ b, ∑ c, ∑ j, ∑ k, D b c j k • W.castLineL T readers hreaders tv lv ev b c j k) =
      (∑ b, ∑ c, ∑ j, ∑ k, D b c j k • W.castLine (T.selWord readers hreaders tv lv)
        (T.letters_selWord readers hreaders tv lv ev) b c j k) ∘ Ev.symm := by
    funext ⟨i, y⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, castLineL, Ev, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Prod.map, id_eq]
  have hB : Y = (Y.submatrix Ew Ev).submatrix Ew.symm Ev.symm := by
    rw [Matrix.submatrix_submatrix]
    ext p q
    simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.apply_symm_apply]
  have hC : ∀ x : R.Reg × WordIdx R.letterDim (T.word v lv) → L.K,
      Y *ᵥ (x ∘ Ev.symm) = ((Y.submatrix Ew Ev) *ᵥ x) ∘ Ew.symm := by
    intro x
    conv_lhs => rw [hB]
    rw [Matrix.submatrix_mulVec_equiv]
    simp only [Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  rw [hA, hC, hd]
  funext ⟨i, y⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, castLineL, rowOfL_eq_rowOf, Ew, Ev,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Prod.map, id_eq]

/-- **The tensor rule at two lifts on lines** (Lemmas 14.37 and 13.25): if the first child, after the lists, and
the second child, after the list of the input, expand in lines, the tensor node expands in relative tensor products
of the lines of the two output words, with the contraction of the right index of the first child with the left
index of the second at the common block. -/
theorem tensorConjAt_twist_castLinesL (hsize : ∀ b, 0 < M.size b) (tv₁ tv₂ : TSel readers) (lv₁ lv₂ : H)
    {v v' : List (Fin n)} (f₁ : tv₁.letters = v) (f₂ : tv₂.letters = v')
    {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    {P₁ PF PB : RefPassage R.Reg Y L.K} {φ φ' : Matrix R.Reg R.Reg L.K}
    (hP : PF.c * (φ ⊗ₖ (1 : Matrix Y Y L.K)) = ((1 : Matrix Y Y L.K) ⊗ₖ φ) * P₁.c)
    (hφ : φ * R.mul = R.mul * (φ ⊗ₖ φ))
    (hrel : PB.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ') * PF.c = φ' ⊗ₖ (1 : Matrix Y Y L.K))
    (Z : Matrix (R.Reg × WordIdx T.dim v) ((R.Reg × R.Reg) × Y) L.K)
    (X : Matrix (R.Reg × WordIdx T.dim v') ((R.Reg × R.Reg) × Y') L.K)
    (twist : R.TwistedBy laws φ' (atUnit (R.regAlgebra laws) X))
    (right : RightLin (R.regAlgebra laws) PB (wordPassageAt T.σ (T.passage laws) v lv₁) (atUnit (R.regAlgebra laws) Z))
    (x₁ : R.Reg × Y → L.K) (x₂ : R.Reg × Y' → L.K)
    (DZ DX : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K)
    (hZ : atUnit (R.regAlgebra laws) Z *ᵥ ((φ' ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ ((φ ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ x₁)) =
      ∑ b, ∑ c, ∑ j, ∑ k, DZ b c j k • W.castLineL T readers hreaders tv₁ lv₁ f₁ b c j k)
    (hX : atUnit (R.regAlgebra laws) X *ᵥ ((φ ⊗ₖ (1 : Matrix Y' Y' L.K)) *ᵥ x₂) =
      ∑ b, ∑ c, ∑ j, ∑ k, DX b c j k • W.castLineL T readers hreaders tv₂ lv₂ f₂ b c j k) :
    tensorConjAt (R.regAlgebra laws) PF PB Z X *ᵥ
        ((φ ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') L.K)) *ᵥ relTensorP (R.regAlgebra laws) P₁ x₁ x₂) =
      ∑ b, ∑ c₁, ∑ c, ∑ j, ∑ k, (∑ m, DZ b c₁ j m * DX c₁ c m k) •
        relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) v lv₁)
          (W.castLineL T readers hreaders tv₁ lv₁ f₁ b c₁ j ⟨0, hsize c₁⟩)
          (W.castLineL T readers hreaders tv₂ lv₂ f₂ c₁ c ⟨0, hsize c₁⟩ k) := by
  rw [tensorConjAt_twist (wordPassageAt T.σ (T.passage laws) v lv₁) hP hφ hrel Z X twist right, hZ, hX]
  exact relTensorP_expansions hsize _ _ _ (W.relTensorP_castLinesL T readers hreaders tv₁ tv₂ lv₁ lv₂ f₁ f₂)
    (W.relTensorP_castLinesL_off T readers hreaders tv₁ tv₂ lv₁ lv₂ f₁ f₂) DZ DX

/-- A product of a line of the first word and a line of the second at lifts, at the left block of the second word,
is the line of the concatenation; at any other block it is zero. -/
theorem relTensorP_castLineL_join (hsize : ∀ b, 0 < M.size b) (tw₁ tw₂ : TSel readers) (l l' : H)
    (hl : l' = wordPerm T.σ (TSel.letters tw₁) * l) (hl₁ : ∀ s ∈ T.selWord readers hreaders tw₁ l, M.isLine s.1)
    {u₁ u₂ : List (Fin n)} (e₁ : tw₁.letters = u₁) (e₂ : tw₂.letters = u₂) (e : (tw₁ ++ tw₂).letters = u₁ ++ u₂)
    (b c₁ c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) (q : R.Reg × WordIdx T.dim (u₁ ++ u₂)) :
    relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u₁ l)
        (W.castLineL T readers hreaders tw₁ l e₁ b c₁ j ⟨0, hsize c₁⟩)
        (W.castLineL T readers hreaders tw₂ l' e₂ c₁ c ⟨0, hsize c₁⟩ k) (q.1, appendEquiv T.dim u₁ u₂ q.2) =
      if M.leftOf (T.selWord readers hreaders tw₂ l') c = some c₁ then
        W.castLineL T readers hreaders (tw₁ ++ tw₂) l e b c j k q else 0 := by
  split_ifs with hc
  · exact (W.castLineL_append T readers hreaders hsize tw₁ tw₂ l l' hl hl₁ e₁ e₂ e b c c₁ hc j k q.1 q.2).symm
  · rw [W.castLineL_off T readers hreaders tw₂ l' e₂ c₁ c hc, relTensorP_zero_right]
    rfl

end Lifted

/-! ## The node rules on lines at lifts -/

section LiftedNodes

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}

/-- **The tensor node on lines at lifts** (Lemmas 14.37 and 13.25): the input lines at the lift `(left lift) · s`,
moved by `α_h A_s`; the first child sees them after the further list of the second branch. -/
theorem unitL_tensor_castLinesL (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor f g) ℓ)
    (tu₁ tu₂ tv₁ tv₂ : TSel readers) (e₁ : tu₁.letters = u) (e₂ : tu₂.letters = u') (f₁ : tv₁.letters = v)
    (f₂ : tv₂.letters = v') (eu : (tu₁ ++ tu₂).letters = u ++ u') (ev : (tv₁ ++ tv₂).letters = v ++ v') (s : H)
    (hlu : ∀ x ∈ T.selWord readers hreaders tu₁ (leftLift T.σ (u ++ u') ρ * s), M.isLine x.1)
    (hlv : ∀ x ∈ T.selWord readers hreaders tv₁ (leftLift T.σ (v ++ v') ρ), M.isLine x.1) (h : R.Perms)
    (b c c₁ : Fin M.blocks) (hc₁ : M.leftOf (T.selWord readers hreaders tu₂ (leftLift T.σ u' ρ * s)) c = some c₁)
    (j : Fin (M.size b)) (DZ DX : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K)
    (hZ : T.unitL laws mat A readers hreaders (leftLift T.σ v' ρ) f ℓ.2.1 *ᵥ
        (((R.slotAction (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h) * A (nodeTwist T.σ u' v' ρ * s)) ⊗ₖ
          (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders tu₁ (leftLift T.σ (u ++ u') ρ * s) e₁ b c₁ j ⟨0, hsize c₁⟩) =
      ∑ b, ∑ c, ∑ j, ∑ k, DZ b c j k • W.castLineL T readers hreaders tv₁ (leftLift T.σ (v ++ v') ρ) f₁ b c j k)
    (hX : T.unitL laws mat A readers hreaders ρ g ℓ.2.2 *ᵥ
        (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u') (WordIdx T.dim u') L.K)) *ᵥ
          W.castLineL T readers hreaders tu₂ (leftLift T.σ u' ρ * s) e₂ c₁ c ⟨0, hsize c₁⟩ ⟨0, hsize c⟩) =
      ∑ b, ∑ c, ∑ j, ∑ k, DX b c j k • W.castLineL T readers hreaders tv₂ (leftLift T.σ v' ρ) f₂ b c j k) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor f g) ℓ *ᵥ
        (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim (u ++ u')) (WordIdx T.dim (u ++ u')) L.K)) *ᵥ
          W.castLineL T readers hreaders (tu₁ ++ tu₂) (leftLift T.σ (u ++ u') ρ * s) eu b c j ⟨0, hsize c⟩) =
      ∑ b'', ∑ c'', ∑ j', ∑ k, (∑ c₁', if M.leftOf (T.selWord readers hreaders tv₂ (leftLift T.σ v' ρ)) c'' = some c₁'
          then ∑ m, DZ b'' c₁' j' m * DX c₁' c'' m k else 0) •
        W.castLineL T readers hreaders (tv₁ ++ tv₂) (leftLift T.σ (v ++ v') ρ) ev b'' c'' j' k := by
  have hlift₂ : leftLift T.σ u' ρ * s = wordPerm T.σ (TSel.letters tu₁) * (leftLift T.σ (u ++ u') ρ * s) := by
    rw [e₁, ← mul_assoc, wordPerm_mul_leftLift_append]
  have hvl : leftLift T.σ v' ρ = wordPerm T.σ (TSel.letters tv₁) * leftLift T.σ (v ++ v') ρ := by
    rw [f₁, wordPerm_mul_leftLift_append]
  have hin : W.castLineL T readers hreaders (tu₁ ++ tu₂) (leftLift T.σ (u ++ u') ρ * s) eu b c j ⟨0, hsize c⟩ =
      fun q => relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ * s))
        (W.castLineL T readers hreaders tu₁ (leftLift T.σ (u ++ u') ρ * s) e₁ b c₁ j ⟨0, hsize c₁⟩)
        (W.castLineL T readers hreaders tu₂ (leftLift T.σ u' ρ * s) e₂ c₁ c ⟨0, hsize c₁⟩ ⟨0, hsize c⟩)
        (q.1, appendEquiv T.dim u u' q.2) :=
    funext fun q => W.castLineL_append T readers hreaders hsize tu₁ tu₂ _ _ hlift₂ hlu e₁ e₂ eu b c c₁ hc₁ j
      ⟨0, hsize c⟩ q.1 q.2
  have hP : (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ)).c *
      ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) =
      ((1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) ⊗ₖ (R.slotAction h * A s)) *
        (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ * s)).c := by
    have hp := passesAt_wordPassageAt T.σ (T.passage laws) (storedList R A h s) s
      (fun a b' d' hbd => by rw [← hbd]; exact passesAt_twistLetter hT hA a b' d' h) u
      (leftLift T.σ (u ++ u') ρ * s) (leftLift T.σ (u ++ u') ρ) (by rw [inv_mul_cancel_left])
    exact (passesAt_iff _ _ _).mp hp
  have hrel := wordPassageAt_twist hT hA u (leftLift T.σ (u ++ u') ρ) (leftLift T.σ u (leftLift T.σ v' ρ))
    (Expr.top g ℓ.2.2)
  rw [arm_twist] at hrel
  have hφ : (R.slotAction h * A s) * R.mul = R.mul * ((R.slotAction h * A s) ⊗ₖ (R.slotAction h * A s)) :=
    R.mulHom_mul (R.slotAction_mul_eq laws h) (hA.mul_hom s)
  have right := T.unitL_rightLin (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
    (leftLift T.σ v' ρ) f ℓ.2.1
  rw [← leftLift_append T.σ v v' ρ] at right
  have hZ' : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) (leftLift T.σ v' ρ) f ℓ.2.1) *ᵥ
        ((storedList R A (Expr.top g ℓ.2.2) (nodeTwist T.σ u' v' ρ) ⊗ₖ
            (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
            W.castLineL T readers hreaders tu₁ (leftLift T.σ (u ++ u') ρ * s) e₁ b c₁ j ⟨0, hsize c₁⟩)) =
      ∑ b, ∑ c, ∑ j, ∑ k, DZ b c j k • W.castLineL T readers hreaders tv₁ (leftLift T.σ (v ++ v') ρ) f₁ b c j k := by
    rw [Matrix.mulVec_mulVec (N := (R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    change _ *ᵥ ((storedList R A (Expr.top g ℓ.2.2) (nodeTwist T.σ u' v' ρ) * storedList R A h s) ⊗ₖ _ *ᵥ _) = _
    rw [storedList_mul laws hA]
    exact hZ
  rw [T.unitL_tensor hA hT ρ f g ℓ hc, hin, kron_one_mulVec_comp, Matrix.submatrix_mulVec_equiv]
  have back : ((fun q : R.Reg × WordIdx T.dim (u ++ u') =>
      (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u × WordIdx T.dim u')
        (WordIdx T.dim u × WordIdx T.dim u') L.K)) *ᵥ
        relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ * s))
          (W.castLineL T readers hreaders tu₁ (leftLift T.σ (u ++ u') ρ * s) e₁ b c₁ j ⟨0, hsize c₁⟩)
          (W.castLineL T readers hreaders tu₂ (leftLift T.σ u' ρ * s) e₂ c₁ c ⟨0, hsize c₁⟩ ⟨0, hsize c⟩))
        (q.1, appendEquiv T.dim u u' q.2)) ∘
      (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim u u')).symm) =
      ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u × WordIdx T.dim u')
        (WordIdx T.dim u × WordIdx T.dim u') L.K)) *ᵥ
        relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ * s))
          (W.castLineL T readers hreaders tu₁ (leftLift T.σ (u ++ u') ρ * s) e₁ b c₁ j ⟨0, hsize c₁⟩)
          (W.castLineL T readers hreaders tu₂ (leftLift T.σ u' ρ * s) e₂ c₁ c ⟨0, hsize c₁⟩ ⟨0, hsize c⟩) := by
    funext q
    simp
  rw [back, W.tensorConjAt_twist_castLinesL T readers hreaders hsize tv₁ tv₂ (leftLift T.σ (v ++ v') ρ)
    (leftLift T.σ v' ρ) f₁ f₂ hP hφ hrel _ _ (T.unitL_twistedBy hA ρ g ℓ.2.2) right _ _ DZ DX hZ' hX]
  funext q
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Equiv.prodCongr_apply,
    Equiv.coe_refl]
  have pm : Prod.map id (⇑(appendEquiv T.dim v v')) q = (q.1, appendEquiv T.dim v v' q.2) := rfl
  rw [pm]
  simp only [W.relTensorP_castLineL_join T readers hreaders hsize tv₁ tv₂ _ _ hvl hlv f₁ f₂ ev, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun b'' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c'' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c₁' _ => ?_
  split_ifs <;> simp

/-- **The composite node on lines at lifts** (Section 14): the row of the second map applied to the left index of the
expansion of the first. -/
theorem unitL_comp_castLinesL (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (ρ : H) {u v w : List (Fin n)}
    (f : Expr S u v) (g : Expr S v w) (ℓ : Expr.Labels R.Perms readers (Expr.comp f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp f g) ℓ)
    (tm tw : TSel readers) (hw : ∀ x ∈ T.selWord readers hreaders tw (leftLift T.σ w ρ), M.isLine x.1)
    (em : tm.letters = v) (ew : tw.letters = w)
    (sel : T.SelMapL laws (T.unitL laws mat A readers hreaders ρ g ℓ.2.2) (leftLift T.σ v ρ) tm.pos
      (leftLift T.σ w ρ) tw.pos)
    (x : R.Reg × WordIdx T.dim u → L.K) (Df : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K)
    (hf : T.unitL laws mat A readers hreaders ρ f ℓ.2.1 *ᵥ x =
      ∑ b, ∑ c, ∑ j, ∑ k, Df b c j k • W.castLineL T readers hreaders tm (leftLift T.σ v ρ) em b c j k) :
    T.unitL laws mat A readers hreaders ρ (Expr.comp f g) ℓ *ᵥ x =
      ∑ b', ∑ c, ∑ j', ∑ k, (∑ b, ∑ j, W.rowOfL T readers hreaders hsize tm tw (leftLift T.σ v ρ) (leftLift T.σ w ρ)
        em ew (T.unitL laws mat A readers hreaders ρ g ℓ.2.2) b b' c j' j * Df b c j k) •
        W.castLineL T readers hreaders tw (leftLift T.σ w ρ) ew b' c j' k := by
  rw [T.unitL_comp hA ρ f g ℓ hc, ← Matrix.mulVec_mulVec, hf]
  exact W.map_castLinesL T readers hreaders hsize tm tw _ _ hw em ew _ (T.unitL_rightLin hA ρ g ℓ.2.2) sel Df

end LiftedNodes

/-! ## The rules of the datum: the trivial lifts -/

end WordLines

end SymPlGH.Evaluation.Odd.Record
