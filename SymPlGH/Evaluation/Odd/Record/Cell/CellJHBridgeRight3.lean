module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJHBridgeRight1
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The compressed passage of the opened code read through the host cable (Lemma 15.17)

See Section 15.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.Pair3Y Notation.cSY Notation.adjTF Notation.X2 Notation.PBY
  Notation.WlY

variable {e : Y.jWord ⟶ Y.jWord} {mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.jWord}
/-! ### The compressed passage of the opened code read through the host cable -/

/-- A permutation of five sums. -/
theorem sum5_perm {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (F : α → β → γ → δ → ε → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e = ∑ c, ∑ e, ∑ b, ∑ d, ∑ a, F a b c d e := by
  rw [PtRead.ptSum3_inner_out (fun a b c => ∑ d, ∑ e, F a b c d e)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [PtRead.ptSum4_swap (fun a b d e => F a b c d e), Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact PtRead.ptSum3_inner_out (fun d a b => F a b c d e)

/-- The entries of the compression of a passage to an isometry. -/
theorem passCompress_entry {U H Z : Type} [Fintype U] [DecidableEq U] [Fintype H] [Fintype Z] [DecidableEq Z]
    (J : Matrix U H ℂ) (T : Matrix (Z × U) (U × Z) ℂ) (x : Z) (h h' : H) (x' : Z) :
    passCompress J T (x, h) (h', x') = ∑ u, ∑ u', star (J u h) * T (x, u) (u', x') * J u' h' := by
  unfold passCompress
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have e1 : ∀ u' x'', (((1 : Matrix Z Z ℂ) ⊗ₖ J)ᴴ * T) (x, h) (u', x'') =
      ∑ u, star (J u h) * T (x, u) (u', x'') := by
    intro u' x''
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x (fun b _ hb => Finset.sum_eq_zero fun u _ => by
        simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hb])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  simp only [e1, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- A matrix entry along equal row and column indices. -/
theorem matrix_entry_congr {α β : Type*} (M : Matrix α β ℂ) {i i' : α} {j j' : β} (hi : i = i') (hj : j = j') :
    M i j = M i' j' := by
  subst hi hj
  rfl

/-- The entries of a matrix times a Kronecker product with an identity. -/
theorem mul_kronOne_apply_fst {R O I : Type*} [Fintype O] [Fintype I] [DecidableEq I] (T : Matrix R (O × I) ℂ)
    (A : Matrix O O ℂ) (r : R) (o' : O) (w : I) :
    (T * (A ⊗ₖ (1 : Matrix I I ℂ))) r (o', w) = ∑ o'', T r (o'', w) * A o'' o' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o'' _ => ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The entries of a reindexed compression of a passage to an isometry. -/
theorem reindex_passCompress_entry {U H Z B : Type} {_ : Fintype U} [DecidableEq U] [Fintype H]
    {_ : Fintype Z} {_ : DecidableEq Z} (e : B ≃ Z) (J : Matrix U H ℂ) (T : Matrix (Z × U) (U × Z) ℂ) (a : B)
    (h h' : H) (w : B) :
    reindexCarrierPassage e (passCompress J T) (a, h) (h', w) =
      ∑ u, ∑ u', star (J u h) * T (e a, u) (u', e w) * J u' h' :=
  passCompress_entry J T (e a) h h' (e w)

/-- **The point moved past a word, then a passage read with the coordinates split**, at an entry: the passage of the
point and the reading at its arrival. -/
theorem passInMat_mul_ptOpRd_apply {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] (K : PtRead 𝒞) {U W : 𝒞}
    {f : U ⊗ W ⟶ W ⊗ U} (hf : K.act f) (a : K.ι W) (t : K.Pt) (y' : K.ι U) (t' : K.Pt) (z : K.ι U)
    (w₁ : K.ι W) :
    (passInMat (K.pass W) (K.ι U) * ptOpRd K f) (a, (t, y')) ((t', z), w₁) =
      ∑ x, K.pass W (a, t) (t', x) * K.rd f (t', K.pt W U x y') (t', K.pt U W z w₁) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single t' (fun s _ hs => Finset.sum_eq_zero fun p _ => by
      simp only [passInMat, ptOpRd, Matrix.of_apply]
      rw [K.rd_diag hf _ _ hs, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [passInMat, ptOpRd, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A rotation of four sums. -/
theorem sum4_rotate {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (F : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ b, ∑ c, ∑ d, ∑ a, F a b c d :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))

/-- A sum over the points of an equivalence `O ≃ Pt × ι` vanishing off one point is the sum at that point. -/
theorem sum_equiv_pin {O Pt ι : Type*} [Fintype O] [Fintype Pt] [Fintype ι] (β : O ≃ Pt × ι)
    (F : O → ℂ) (t₀ : Pt) (h0 : ∀ t y, t ≠ t₀ → F (β.symm (t, y)) = 0) :
    ∑ o, F o = ∑ y, F (β.symm (t₀, y)) := by
  rw [← Equiv.sum_comp β.symm F, Fintype.sum_prod_type,
    Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun y _ => h0 t y ht)
      (fun h => absurd (Finset.mem_univ _) h)]

/-- **The compressed cable contracted with the columns of an isometry with range `Rh`, read pin by pin** (generic
form of B1 with the range of the code): the row column is absorbed into `Rh` at the copied pin, the column of the code
is expanded by its range, and the half-cable cut by `Rh` is read by `hB1`. -/
theorem compress_cable_sum {Pt ιJ O H Iw Ix : Type*} {_ : Fintype Pt} {_ : Fintype ιJ} {_ : Fintype O}
    {_ : Fintype H} {_ : Fintype Iw} {_ : Fintype Ix} (β : O ≃ Pt × ιJ) (E : O → H → ℂ)
    (Rh : Pt × ιJ → Pt × ιJ → ℂ) (L : Iw → O → O → ℂ) (Pass : Pt → Ix → ℂ) (HC : Pt → Ix → ιJ → ιJ → Iw → ℂ)
    (φ : Iw → ℂ) (t₀ : Pt) (v : ιJ) (y₁ : H)
    (hRh : ∀ o o', ∑ y, E o y * star (E o' y) = Rh (β o) (β o'))
    (hfix : ∀ o', E o' y₁ = ∑ o'', Rh (β o') (β o'') * E o'' y₁)
    (hB1 : ∀ w₁ t' y' z, ∑ o'', L w₁ (β.symm (t₀, y')) o'' * Rh (β o'') (t', z) =
      ∑ x, Pass t' x * HC t' x y' z w₁)
    (hdiag : ∀ t y', t ≠ t₀ → Rh (t₀, v) (t, y') = 0) :
    ∑ y, E (β.symm (t₀, v)) y * ∑ w₁, φ w₁ * ∑ o, ∑ o', star (E o y) * L w₁ o o' * E o' y₁ =
      ∑ t, ∑ x, ∑ y', ∑ z, ∑ w₁, Pass t x * Rh (t₀, v) (t₀, y') * HC t x y' z w₁ *
        (E (β.symm (t, z)) y₁ * φ w₁) := by
  have hR' : ∀ o, Rh (t₀, v) (β o) = ∑ y, E (β.symm (t₀, v)) y * star (E o y) := fun o => by
    rw [hRh, Equiv.apply_symm_apply]
  -- First, the row column of the code absorbed into the range at the copied pin
  have s1 : ∑ y, E (β.symm (t₀, v)) y * ∑ w₁, φ w₁ * ∑ o, ∑ o', star (E o y) * L w₁ o o' * E o' y₁ =
      ∑ w₁, φ w₁ * ∑ o, ∑ o', Rh (t₀, v) (β o) * L w₁ o o' * E o' y₁ := by
    have e1 : ∑ y, E (β.symm (t₀, v)) y * ∑ w₁, φ w₁ * ∑ o, ∑ o', star (E o y) * L w₁ o o' * E o' y₁ =
        ∑ y, ∑ w₁, ∑ o, ∑ o', E (β.symm (t₀, v)) y * (φ w₁ * (star (E o y) * L w₁ o o' * E o' y₁)) := by
      simp only [Finset.mul_sum]
    rw [e1, sum4_rotate]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o' _ => ?_
    rw [hR' o, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  -- Second, the column of the code expanded by its range
  have s2 : ∀ w₁ o, ∑ o', Rh (t₀, v) (β o) * L w₁ o o' * E o' y₁ =
      Rh (t₀, v) (β o) * ∑ o'', (∑ o', L w₁ o o' * Rh (β o') (β o'')) * E o'' y₁ := by
    intro w₁ o
    have e1 : ∑ o', Rh (t₀, v) (β o) * L w₁ o o' * E o' y₁ =
        ∑ o', ∑ o'', Rh (t₀, v) (β o) * L w₁ o o' * (Rh (β o') (β o'') * E o'' y₁) := by
      refine Finset.sum_congr rfl fun o' _ => ?_
      rw [hfix o', Finset.mul_sum]
    rw [e1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o'' _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun o' _ => by ring
  -- Third, the pins: the copied pin on the row, all pins on the column
  have s3 : ∀ w₁, ∑ o, Rh (t₀, v) (β o) * ∑ o'', (∑ o', L w₁ o o' * Rh (β o') (β o'')) * E o'' y₁ =
      ∑ y', ∑ t', ∑ z, Rh (t₀, v) (t₀, y') * (∑ x, Pass t' x * HC t' x y' z w₁) * E (β.symm (t', z)) y₁ := by
    intro w₁
    have e3 := sum_equiv_pin β (fun o => Rh (t₀, v) (β o) * ∑ o'', (∑ o', L w₁ o o' * Rh (β o') (β o'')) *
      E o'' y₁) t₀ (fun t y' ht => by simp only [Equiv.apply_symm_apply, hdiag t y' ht, zero_mul])
    simp only [Equiv.apply_symm_apply] at e3
    rw [e3]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [← Equiv.sum_comp β.symm, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have e2 : ∑ o', L w₁ (β.symm (t₀, y')) o' * Rh (β o') (β (β.symm (t', z))) =
        ∑ x, Pass t' x * HC t' x y' z w₁ := by
      rw [Equiv.apply_symm_apply]
      exact hB1 w₁ t' y' z
    rw [e2]
    ring
  rw [s1]
  simp only [s2]
  simp only [s3]
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact (sum5_perm _).trans (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w₁ _ => by ring)

set_option hygiene false in
local notation "βJ" => ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord))

set_option hygiene false in
local notation "pLEY" => ptListEquiv (cellPtRead Y) (cellWireWords Y) (cellWireLetter Y) (cellWireLetterEquiv Y)
  (cellWireUnitEquiv Y) ((AlphY).rword probeLetters)

/-- The coordinates of the tree of the realization list of the probes, read on the opened word of the wire twin. -/
theorem ofListEquiv_probeList (y : Fine.wordTy (YB) ((CBaseY) (XW))) :
    ofListEquiv (q := q) period ((AlphY).rword probeLetters) (pLEY y) = (cellKeptEquiv Y (XW)).symm y := rfl

set_option maxHeartbeats 310000 in
/-- **B1 at the entries**: the tree cable of the half-passages cut by the projection, at the coordinates of the tree
of the realization list of the probes, is the host cable read with the point moved past the list. -/
theorem hostCable_opened_entry (K : CellWordCode Y Y.jWord e mu u)
    (Pp : LetterPasses (AlphY) Y.jWord e.hom e.hom mu.hom u.hom) (a₁ w₁ : Fine.wordTy (YB) ((CBaseY) (WlY)))
    (t t' : oneSlotPt S) (y' z : Fine.wordTy (YB) ((CBaseY) Y.jWord)) :
    ∑ o'', treeCable (fun b => letterPassA Y Pp b (wireDLetter period b))
        (WireTree.ofList ((AlphY).rword probeLetters))
        (ptListEquiv (cellPtRead Y) (cellWireWords Y) (cellWireLetter Y) (cellWireLetterEquiv Y)
          (cellWireUnitEquiv Y) ((AlphY).rword probeLetters) a₁,
          ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm (t, y'))
        (o'', ptListEquiv (cellPtRead Y) (cellWireWords Y) (cellWireLetter Y) (cellWireLetterEquiv Y)
          (cellWireUnitEquiv Y) ((AlphY).rword probeLetters) w₁) *
        pairReadAll Y e (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)) o'') (t', z) =
      ∑ x, (cellPtRead Y).pass (WlY) (a₁, t) (t', x) *
        pairReadAll Y (hostCable Y Pp ((AlphY).rword probeLetters)) (t', (cellPtRead Y).pt (WlY) Y.jWord x y')
          (t', (cellPtRead Y).pt Y.jWord (WlY) z w₁) := by
  have h := congrFun (congrFun (hostCable_opened_letterPassA Y Pp K ((AlphY).rword probeLetters)) (a₁, (t, y')))
    ((t', z), w₁)
  have h2 := passInMat_mul_ptOpRd_apply (U := Y.jWord) (W := WlY) (f := hostCable Y Pp ((AlphY).rword probeLetters))
    (cellPtRead Y) (hostCable_actual Y K Pp ((AlphY).rword probeLetters)) a₁ t y' t' z w₁
  have h3 := mul_kronOne_apply_fst (treeCable (fun b => letterPassA Y Pp b (wireDLetter period b))
    (WireTree.ofList ((AlphY).rword probeLetters))) (((cellPtRead Y).rd e).submatrix (βJ) (βJ))
    (pLEY a₁, (βJ).symm (t, y')) ((βJ).symm (t', z)) (pLEY w₁)
  have h4 : ∀ o'', pairReadAll Y e ((βJ) o'') (t', z) =
      ((cellPtRead Y).rd e).submatrix (βJ) (βJ) o'' ((βJ).symm (t', z)) := fun o'' =>
    (congrArg (pairReadAll Y e ((βJ) o'')) (Equiv.apply_symm_apply (βJ) (t', z))).symm
  exact ((Finset.sum_congr rfl fun o'' _ => congrArg (HMul.hMul (treeCable (fun b => letterPassA Y Pp b
    (wireDLetter period b)) (WireTree.ofList ((AlphY).rword probeLetters)) (pLEY a₁, (βJ).symm (t, y'))
      (o'', pLEY w₁))) (h4 o'')).trans h3.symm).trans (h.symm.trans h2)

set_option maxHeartbeats 420000 in
/-- **The compressed passage of the code through the wire twin, contracted with a column of the code at the copied
pin on its row index and a column on its letter index, read through the host cable** (B1; Lemma 15.17): with
the half-passages `letterPassA` of the code at the letters `W`, `Wᵛ`, it is the sum over the points
`t` of the reading of the host cable at `t`, the first output letter arriving at `t₀`, the code at `t₀` on its output
and at `t` on its input. -/
theorem compressCable_read (K : CellWordCode Y Y.jWord e mu u)
    (Pp : LetterPasses (AlphY) Y.jWord e.hom e.hom mu.hom u.hom)
    (LPf : Fin (Charged.dLetters period) →
      Matrix (Fin q × openedIdx S (keptWord Y Y.jWord)) (openedIdx S (keptWord Y Y.jWord) × Fin q) ℂ)
    (hLP : ∀ b, LPf (wireDLetter period b) = letterPassA Y Pp b (wireDLetter period b))
    (v : Fine.wordTy (YB) ((CBaseY) (X2))) (a₁ : Fine.wordTy (YB) ((CBaseY) (XW))) (y₁ : K.codeR.H)
    (φ : Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ) :
    ∑ y, jWordCodeCol Y K y v * ∑ w₁, φ w₁ * reindexCarrierPassage (cellKeptEquiv Y (XW)).symm
        (passCompress K.embR (listCable LPf (keptWord Y (XW)))) (a₁, y) (y₁, w₁) =
      ∑ t, ∑ x, ∑ y', ∑ z, ∑ w₁, (cellPtRead Y).pass (WlY) (a₁, cellPairPt S) (t, x) *
        pairReadAll Y e (cellPairPt S, v) (cellPairPt S, y') *
        pairReadAll Y (hostCable Y Pp ((AlphY).rword probeLetters)) (t, (cellPtRead Y).pt (WlY) Y.jWord x y')
          (t, (cellPtRead Y).pt Y.jWord (WlY) z w₁) *
        (K.embR (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm (t, z)) y₁ * φ w₁) := by
  have hM : K.embR * K.embRᴴ = (pairReadAll Y e).submatrix (βJ) (βJ) :=
    K.embR_range.trans (rhat_eq_pairReadAll (Y := Y) e)
  have hRh0 : ∀ o o', (K.embR * K.embRᴴ) o o' = pairReadAll Y e ((βJ) o) ((βJ) o') := fun o o' =>
    (congrFun (congrFun hM o) o').trans (Matrix.submatrix_apply _ _ _ _ _)
  have hRh : ∀ o o', ∑ y, K.embR o y * star (K.embR o' y) = pairReadAll Y e ((βJ) o) ((βJ) o') := by
    intro o o'
    rw [← hRh0, Matrix.mul_apply]
    rfl
  have hfix : ∀ o', K.embR o' y₁ = ∑ o'', pairReadAll Y e ((βJ) o') ((βJ) o'') * K.embR o'' y₁ := by
    intro o'
    simp only [← hRh0]
    rw [← Matrix.mul_apply, Matrix.mul_assoc, K.embR_iso, Matrix.mul_one]
  -- the opened cable through the tree, by the coordinates of the list
  have s3 : ∀ w₁ o o', listCable LPf (keptWord Y (XW)) ((cellKeptEquiv Y (XW)).symm a₁, o)
      (o', (cellKeptEquiv Y (XW)).symm w₁) = treeCable (fun b => letterPassA Y Pp b (wireDLetter period b))
        (WireTree.ofList ((AlphY).rword probeLetters)) (pLEY a₁, o) (o', pLEY w₁) := by
    intro w₁ o o'
    have e := congrFun (congrFun (treeCable_ofList LPf (fun b => letterPassA Y Pp b (wireDLetter period b))
      (fun b => (hLP b).symm) ((AlphY).rword probeLetters)) (pLEY a₁, o)) (o', pLEY w₁)
    have hi : Prod.map (ofListEquiv (q := q) period ((AlphY).rword probeLetters)) id (pLEY a₁, o) =
        ((cellKeptEquiv Y (XW)).symm a₁, o) := Prod.ext (ofListEquiv_probeList Y a₁) rfl
    have hj : Prod.map id (ofListEquiv (q := q) period ((AlphY).rword probeLetters)) (o', pLEY w₁) =
        (o', (cellKeptEquiv Y (XW)).symm w₁) := Prod.ext rfl (ofListEquiv_probeList Y w₁)
    exact (e.trans ((Matrix.submatrix_apply _ _ _ _ _).trans
      (matrix_entry_congr (listCable LPf (wireKept period ((AlphY).rword probeLetters))) hi hj))).symm
  have hRCP : ∀ y w₁, reindexCarrierPassage (cellKeptEquiv Y (XW)).symm
      (passCompress K.embR (listCable LPf (keptWord Y (XW)))) (a₁, y) (y₁, w₁) =
      ∑ o, ∑ o', star (K.embR o y) * treeCable (fun b => letterPassA Y Pp b (wireDLetter period b))
        (WireTree.ofList ((AlphY).rword probeLetters)) (pLEY a₁, o) (o', pLEY w₁) * K.embR o' y₁ := by
    intro y w₁
    refine Eq.trans (reindex_passCompress_entry (cellKeptEquiv Y (XW)).symm K.embR (listCable LPf (keptWord Y (XW)))
      a₁ y y₁ w₁) ?_
    exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun o' _ =>
      congrArg (fun X => star (K.embR o y) * X * K.embR o' y₁) (s3 w₁ o o')
  refine (Finset.sum_congr rfl fun y _ => congrArg (HMul.hMul (jWordCodeCol Y K y v))
    (Finset.sum_congr rfl fun w₁ _ => congrArg (HMul.hMul (φ w₁)) (hRCP y w₁))).trans ?_
  exact compress_cable_sum (βJ) K.embR (fun z z' => pairReadAll Y e z z')
    (fun w₁ o o' => treeCable (fun b => letterPassA Y Pp b (wireDLetter period b))
      (WireTree.ofList ((AlphY).rword probeLetters)) (pLEY a₁, o) (o', pLEY w₁))
    (fun t x => (cellPtRead Y).pass (WlY) (a₁, cellPairPt S) (t, x))
    (fun t x y' z w₁ => pairReadAll Y (hostCable Y Pp ((AlphY).rword probeLetters))
      (t, (cellPtRead Y).pt (WlY) Y.jWord x y') (t, (cellPtRead Y).pt Y.jWord (WlY) z w₁))
    φ (cellPairPt S) v y₁ hRh hfix
    (fun w₁ t' y' z => hostCable_opened_entry Y K Pp a₁ w₁ (cellPairPt S) t' y' z)
    (fun t y' ht => pairReadAll_diag Y K.he _ _ (Ne.symm ht))

set_option maxHeartbeats 770000 in
/-- The reading of the host cable on the coordinates of the conjugated host cable. -/
theorem hostCable_entry_hat (Pp : LetterPasses (AlphY) Y.jWord e.hom e.hom mu.hom u.hom) (t t' : oneSlotPt S)
    (x : Fine.wordTy (YB) ((CBaseY) (WlY))) (y z : Fine.wordTy (YB) ((CBaseY) Y.jWord))
    (w : Fine.wordTy (YB) ((CBaseY) (WlY))) :
    pairReadAll Y (hostCable Y Pp ((AlphY).rword probeLetters)) (t, (cellPtRead Y).pt (WlY) Y.jWord x y)
        (t', (cellPtRead Y).pt Y.jWord (WlY) z w) =
      (cellPtRead Y).rd (hostCableHat Y Pp) (t, (cellPtRead Y).pt (WlY) (X2) x y)
        (t', (cellPtRead Y).pt (X2) (WlY) z w) := by
  rw [← pairReadAll_hostCableHat Y Pp]
  rfl

/-- The compressed host cable of an opened code is actual. -/
theorem hostCableHat_actual (K : CellWordCode Y Y.jWord e mu u)
    (Pp : LetterPasses (AlphY) Y.jWord e.hom e.hom mu.hom u.hom) : (hostCableHat Y Pp).hom ∈ (EActY).actual :=
  (EActY).comp_mem (tensor_actual (tensor_actual (probeAdjS_actual Y) (probeAdjS_actual Y)) ((EActY).id_mem _))
    ((EActY).comp_mem (hostCable_actual Y K Pp ((AlphY).rword probeLetters))
      (tensor_actual ((EActY).id_mem _) (tensor_actual (probeIncl_actual Y) (probeIncl_actual Y))))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
