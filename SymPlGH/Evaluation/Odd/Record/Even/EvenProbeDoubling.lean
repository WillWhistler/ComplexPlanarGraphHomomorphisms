module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeBank
public import SymPlGH.Evaluation.Odd.Record.TermDiagram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenMultLineWords
public import SymPlGH.Evaluation.Odd.Record.TwistedRow
public import SymPlGH.Evaluation.Odd.Record.Loop
public import SymPlGH.Evaluation.Odd.Record.PhaseSetup
public import SymPlGH.Evaluation.Odd.Record.ReferenceStar
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjoint
public import SymPlGH.Evaluation.Odd.Record.MultLinesWords

@[expose] public section

attribute [local simp] Function.swap

/-!
# The readers of a selected word, the matrix units of its line and the doubled probe row

Lemma 14.37 and the finiteness paragraph of Lemma 14.37. The readers of a selected word of line
letters are a diagram of the datum
(`RecordDatum.realisedAs_selProj`). In the bases of the lines, the readers of a selected word keep the coefficients of
that word (`MultLines.basisCoef_selAt`), a left and a right matrix unit move the indices of their blocks
(`MultLines.basisCoef_leftUnit`, `MultLines.basisCoef_rightUnit'`), and the readers after two matrix units keep one
coefficient (`MultLines.selAt_units`). The doubled probe row is read linearly off the doubled test
(`MultLines.prowAt_doubled`): moving the output matrix units of the selected line to the input through the twist of the
disk and its right linearity, every product `x_i conj(x_j)` is the inner product of two fixed vectors of `F(Y_u)` under
the doubled test, divided by the norm of the line. The doubled test `Y^* Y` of a realised map is a diagram on the
bounded boundary `F(Y_u) → F(Y_u)` (`RecordDatum.doubled_mem_range`, Lemma 14.37); the matrices on one word
realised by diagrams lie on finitely many rays when the datum has whole finite type
(`RecordDatum.rays_finite_of_diagrams`), and linear images of finitely many rays are finitely many rays
(`rays_finite_map`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordDatum

/-! ## The reader layer is a diagram -/

/-- The reader of the first letter of a word, on `F(Y_(a w))`. -/
theorem realisedAs_firstOn_reader (a : Fin R.letters) (i : Fin (R.readerCount a)) (w : List (Fin R.letters)) :
    R.RealisedAs (R.eF (a :: w)) (R.eF (a :: w)) (firstOn (R.reader a i) (WordIdx R.letterDim w)) := by
  have h := (((realisedAs_reader (R := R) a i).tensor (realisedAs_one (R := R) (listWord w) (R.eWord w))).wordIn
    (Struct.assoc (R := R) (.letter none) (.letter (some a)) (listWord w)).symm).wordOut
    (Struct.assoc (R := R) (.letter none) (.letter (some a)) (listWord w))
  have hv := h.ident_via (eX' := R.eF (a :: w)) (eY' := R.eF (a :: w))
    (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  refine hv.congr ?_
  ext ⟨r, y, z⟩ ⟨r', y', z'⟩
  simp [firstOn, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- The passage of the reference through the first letter of a word. -/
theorem realisedAs_passFirst (laws : R.Laws) (a : Fin R.letters) (w : List (Fin R.letters)) :
    R.RealisedAs (X := .tensor (.letter none) (listWord (a :: w)))
      (Y := .tensor (.letter (some a)) (.tensor (.letter none) (listWord w)))
      (R.eF (a :: w)) ((R.eLet a).prodCongr (R.eF w)) (passFirst (R.refPassage laws a) (WordIdx R.letterDim w)) := by
  have h := (((realisedAs_passage (R := R) a).tensor (realisedAs_one (R := R) (listWord w) (R.eWord w))).wordIn
    (Struct.assoc (R := R) (.letter none) (.letter (some a)) (listWord w)).symm).wordOut
    (Struct.assoc (R := R) (.letter (some a)) (.letter none) (listWord w))
  have hv := h.ident_via (eX' := R.eF (a :: w)) (eY' := (R.eLet a).prodCongr (R.eF w))
    (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  refine hv.congr ?_
  ext ⟨y, r, z⟩ ⟨r', y', z'⟩
  simp [passFirst, refPassage, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- The inverse passage of the reference through the first letter of a word. -/
theorem realisedAs_passFirstInv (laws : R.Laws) (a : Fin R.letters) (w : List (Fin R.letters)) :
    R.RealisedAs (X := .tensor (.letter (some a)) (.tensor (.letter none) (listWord w)))
      (Y := .tensor (.letter none) (listWord (a :: w)))
      ((R.eLet a).prodCongr (R.eF w)) (R.eF (a :: w)) (passFirstInv (R.refPassage laws a) (WordIdx R.letterDim w)) := by
  have h := (((RealisedAsT.adj laws (realisedAsT_passage (R := R) a)).toRealisedAs).tensor
    (realisedAs_one (R := R) (listWord w) (R.eWord w))).wordIn
    (Struct.assoc (R := R) (.letter (some a)) (.letter none) (listWord w)).symm
  have h' := h.wordOut (Struct.assoc (R := R) (.letter none) (.letter (some a)) (listWord w))
  have hv := h'.ident_via (eX' := (R.eLet a).prodCongr (R.eF w)) (eY' := R.eF (a :: w))
    (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  refine hv.congr ?_
  ext ⟨r, y, z⟩ ⟨y', r', z'⟩
  simp [passFirstInv, refPassage, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- **The transported readers of a selected word are a diagram** (Lemma 14.37: the projection runs through the same
reader layer): the reader of the first letter after the readers of the rest, passed through the first letter. -/
theorem realisedAs_selProj (laws : R.Laws) : ∀ sw : SelWord R,
    R.RealisedAs (R.eF sw.letters) (R.eF sw.letters) (selProj R laws sw)
  | [] => realisedAs_one (R := R) _ (R.eF [])
  | ⟨a, i⟩ :: rest => by
      have hrest := realisedAs_selProj laws rest
      have hOS : R.RealisedAs (X := .tensor (.letter (some a)) (.tensor (.letter none) (listWord (SelWord.letters rest))))
          (Y := .tensor (.letter (some a)) (.tensor (.letter none) (listWord (SelWord.letters rest))))
          ((R.eLet a).prodCongr (R.eF (SelWord.letters rest)))
          ((R.eLet a).prodCongr (R.eF (SelWord.letters rest)))
          (onSecond (Fin (R.letterDim a)) (selProj R laws rest)) := by
        refine ((realisedAs_one (R := R) (.letter (some a)) (R.eLet a)).tensor hrest).congr ?_
        ext ⟨y, r, z⟩ ⟨y', r', z'⟩
        simp [onSecond, Matrix.kroneckerMap_apply, Matrix.one_apply]
      have h := ((((realisedAs_passFirst laws a (SelWord.letters rest)).comp hOS).comp
        (realisedAs_passFirstInv laws a (SelWord.letters rest))).comp
        (realisedAs_firstOn_reader a i (SelWord.letters rest)))
      rw [selProj_cons, passOn, Matrix.mul_assoc (passFirstInv _ _)]
      exact h


end RecordDatum

/-! ## The corners of the selected line read in the bases -/

namespace MultLines

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The coefficient at a basis index is the inner product with the basis vector**, the basis vector being selected. -/
theorem basisCoef_eq_inner {u : List (Fin R.letters)} (q : M.BasisIdx u) (y : R.Reg × WordIdx R.letterDim u → L.K) :
    ML.basisCoef q y = R.inner (M.basisVec hsize q) y / ML.basisNorm q := by
  unfold basisCoef
  rw [RecordDatum.inner_selAt_of_sel u (R.posOf q.1.1) _ y (ML.selAt_basisVec q)]

/-- **The coefficient after a left matrix unit**: the unit `e_(b₀, m, n)` moves the left index `n` of its block to `m`. -/
theorem basisCoef_leftUnit {u : List (Fin R.letters)} (s : SelOver R u) (b c : Fin M.blocks) (ι : M.MIdx s.1 b c)
    (j : Fin (M.size b)) (k : Fin (M.size c)) (b₀ : Fin M.blocks) (m n : Fin (M.size b₀))
    (y : R.Reg × WordIdx R.letterDim u → L.K) :
    ML.basisCoef ⟨s, b, c, ι, j, k⟩ ((leftMulR (R.regAlgebra laws) (M.unit b₀ m n) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ y) =
      if h : b₀ = b then (if (h ▸ m) = j then ML.basisCoef ⟨s, b, c, ι, h ▸ n, k⟩ y else 0) else 0 := by
  obtain ⟨sw, rfl⟩ := s
  rw [ML.basisCoef_eq_inner, R.inner_mulVec_adj laws, R.adj_kronecker, R.adj_leftMul laws, M.unit_star, R.adj_one,
    MoritaLines.basisVec_mk, ML.line_left]
  by_cases h : b₀ = b
  · subst h
    by_cases hm : m = j
    · subst hm
      simp only [↓reduceDIte, ↓reduceIte]
      rw [ML.basisCoef_eq_inner, MoritaLines.basisVec_mk]
      rfl
    · simp [hm, RecordDatum.inner]
  · simp [h, RecordDatum.inner]

/-- **The coefficient after a right matrix unit**: the unit `e_(c₀, m, n)` moves the right index `m` of its block to
`n`. -/
theorem basisCoef_rightUnit' {u : List (Fin R.letters)} (s : SelOver R u) (b c : Fin M.blocks) (ι : M.MIdx s.1 b c)
    (j : Fin (M.size b)) (k : Fin (M.size c)) (c₀ : Fin M.blocks) (m n : Fin (M.size c₀))
    (y : R.Reg × WordIdx R.letterDim u → L.K) :
    ML.basisCoef ⟨s, b, c, ι, j, k⟩ (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
        (M.unit c₀ m n) *ᵥ y) =
      if h : c₀ = c then (if (h ▸ n) = k then ML.basisCoef ⟨s, b, c, ι, j, h ▸ m⟩ y else 0) else 0 := by
  obtain ⟨sw, rfl⟩ := s
  rw [ML.basisCoef_eq_inner, R.inner_mulVec_adj laws,
    RecordDatum.adj_passRightAct laws _ (RecordDatum.unitary_word laws _), RecordDatum.rstar_eq_star laws, M.unit_star,
    MoritaLines.basisVec_mk, ML.line_right]
  by_cases h : c₀ = c
  · subst h
    by_cases hn : n = k
    · subst hn
      simp only [↓reduceDIte, ↓reduceIte]
      rw [ML.basisCoef_eq_inner, MoritaLines.basisVec_mk]
      rfl
    · simp [hn, RecordDatum.inner]
  · simp [h, RecordDatum.inner]

/-- **The coefficient after the readers of a selected word**: the coefficients of that word are kept, the others
vanish. -/
theorem basisCoef_selAt {u : List (Fin R.letters)} (s₀ : SelOver R u) (q : M.BasisIdx u)
    (y : R.Reg × WordIdx R.letterDim u → L.K) :
    ML.basisCoef q (R.selAt laws u (R.posOf s₀.1) *ᵥ y) = if q.1 = s₀ then ML.basisCoef q y else 0 := by
  unfold basisCoef
  rw [Matrix.mulVec_mulVec]
  by_cases h : q.1 = s₀
  · rw [h, RecordDatum.selAt_idem]
    simp
  · rw [selAt_mul_selOver_ne h, Matrix.zero_mulVec]
    simp [h, RecordDatum.inner]

/-- **The readers after two matrix units on a selected word of line letters keep one coefficient** (Lemma 14.37: the
matching matrix indices of the selected line are summed): at a pair `(b', c)` of its partial bijection, the left unit
`e_(b', j₁, j₂)` and the right unit `e_(c, k₁, k₂)` send a vector to its coefficient at the line index `(j₂, k₁)` times
the line at `(j₁, k₂)`. -/
theorem selAt_units {v : List (Fin R.letters)} (sv : SelWord R) (ev : sv.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1)
    (b' c : Fin M.blocks) (hb : M.leftOf sv c = some b') (j₁ j₂ : Fin (M.size b')) (k₁ k₂ : Fin (M.size c))
    (y : R.Reg × WordIdx R.letterDim v → L.K) :
    R.selAt laws v (R.posOf sv) *ᵥ ((leftMulR (R.regAlgebra laws) (M.unit b' j₁ j₂) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *ᵥ
        (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) (M.unit c k₁ k₂) *ᵥ y)) =
      ML.basisCoef ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, j₂, k₁⟩ y •
        M.basisVec hsize ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, j₁, k₂⟩ := by
  subst ev
  apply ML.eq_of_basisCoef
  rintro ⟨s, b, c', ι, j, k⟩
  rw [ML.basisCoef_smul, ML.basisCoef_basisVec, show R.posOf sv = R.posOf (⟨sv, rfl⟩ : SelOver R sv.letters).1 from rfl,
    ML.basisCoef_selAt]
  by_cases hs : s = ⟨sv, rfl⟩
  · subst hs
    simp only [↓reduceIte]
    rw [ML.basisCoef_leftUnit]
    by_cases hbb : b' = b
    · subst hbb
      simp only [↓reduceDIte]
      by_cases hj : j₁ = j
      · subst hj
        simp only [↓reduceIte]
        rw [ML.basisCoef_rightUnit']
        by_cases hcc : c = c'
        · subst hcc
          simp only [↓reduceDIte]
          by_cases hk : k₂ = k
          · subst hk
            have hι : ι = M.lineIdx sv b' c hb := (M.midx_subsingleton sv hv b' c).elim _ _
            subst hι
            simp
          · have hne : ¬ ((⟨⟨sv, rfl⟩, b', c, M.lineIdx sv b' c hb, j₁, k₂⟩ : M.BasisIdx sv.letters) =
                ⟨⟨sv, rfl⟩, b', c, ι, j₁, k⟩) := fun e => by cases e; exact hk rfl
            simp [hk, hne]
        · have hne : ¬ ((⟨⟨sv, rfl⟩, b', c, M.lineIdx sv b' c hb, j₁, k₂⟩ : M.BasisIdx sv.letters) =
              ⟨⟨sv, rfl⟩, b', c', ι, j₁, k⟩) := fun e => by cases e; exact hcc rfl
          simp [hcc, hne]
      · have hne : ¬ ((⟨⟨sv, rfl⟩, b', c, M.lineIdx sv b' c hb, j₁, k₂⟩ : M.BasisIdx sv.letters) =
            ⟨⟨sv, rfl⟩, b', c', ι, j, k⟩) := fun e => by cases e; exact hj rfl
        simp [hj, hne]
    · have hne : ¬ ((⟨⟨sv, rfl⟩, b', c, M.lineIdx sv b' c hb, j₁, k₂⟩ : M.BasisIdx sv.letters) =
          ⟨⟨sv, rfl⟩, b, c', ι, j, k⟩) := fun e => by cases e; exact hbb rfl
      simp [hbb, hne]
  · have hne : ¬ ((⟨⟨sv, rfl⟩, b', c, M.lineIdx sv b' c hb, j₁, k₂⟩ : M.BasisIdx sv.letters) =
        ⟨s, b, c', ι, j, k⟩) := fun e => by cases e; exact hs rfl
    simp [hs, hne]

end MultLines

/-! ## The doubled probe row read off the doubled test -/

namespace MoritaLines

variable {laws : R.Laws} (M : MoritaLines R laws)

/-- **The matrix units of the selected line moved to the input** (Lemma 14.37: the projection runs through the same
reader layer): on `F(Y_u)`, left multiplication by `α_(g h)⁻¹(e_(b', j₁, j₂))` and the right action of `α_h⁻¹(e_(c, k₁,
k₂))`. -/
def inUnits (u : List (Fin R.letters)) (g h : R.Perms) (b' : Fin M.blocks) (j₁ j₂ : Fin (M.size b'))
    (c : Fin M.blocks) (k₁ k₂ : Fin (M.size c)) :
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K :=
  (leftMulR (R.regAlgebra laws) (R.slotAction (g * h)⁻¹ *ᵥ M.unit b' j₁ j₂) ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (R.slotAction h⁻¹ *ᵥ M.unit c k₁ k₂)

/-- **The matrix units pass through a twisted node** (Lemma 14.37, the twist of the disk and its right linearity): the
node after the units moved to its input is the node followed by the units on its output. -/
theorem twisted_mul_inUnits {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (b' : Fin M.blocks) (j₁ j₂ : Fin (M.size b'))
    (c : Fin M.blocks) (k₁ k₂ : Fin (M.size c)) :
    (R.unitOf laws e ℓ * (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) *
        M.inUnits u (R.topLabel e ℓ) h b' j₁ j₂ c k₁ k₂ =
      (leftMulR (R.regAlgebra laws) (M.unit b' j₁ j₂) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
        (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) (M.unit c k₁ k₂) *
          (R.unitOf laws e ℓ * (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)))) := by
  set A := R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) with hA
  set x := R.slotAction (R.topLabel e ℓ * h)⁻¹ *ᵥ M.unit b' j₁ j₂ with hx
  set z := R.slotAction h⁻¹ *ᵥ M.unit c k₁ k₂ with hz
  have hL : R.slotAction (R.topLabel e ℓ) *ᵥ (R.slotAction h *ᵥ x) = M.unit b' j₁ j₂ := by
    rw [hx, Matrix.mulVec_mulVec, ← laws.slotAction_mul, R.slotAction_mulVec_inv laws]
  have hR : R.slotAction h *ᵥ z = M.unit c k₁ k₂ := R.slotAction_mulVec_inv laws h _
  have h1 : A * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
      (leftMulR (R.regAlgebra laws) (R.slotAction h *ᵥ x) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) * A :=
    R.slotAction_leftMul_kron laws h x
  have h2 := R.term_twistedLeft laws e ℓ (R.slotAction h *ᵥ x)
  have h3 : A * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (R.slotAction h *ᵥ z) * A :=
    slot_passRightAct (R.slotNatural_wordPassage laws u) h z
  have h4 := R.term_rightLin laws e ℓ (M.unit c k₁ k₂)
  rw [hR] at h3
  rw [hL] at h2
  unfold inUnits
  rw [← hx, ← hz]
  calc R.unitOf laws e ℓ * A * ((leftMulR (R.regAlgebra laws) x ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
          passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z)
        = R.unitOf laws e ℓ * (A * (leftMulR (R.regAlgebra laws) x ⊗ₖ
            (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) *
            passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z := by
          simp only [Matrix.mul_assoc]
    _ = (R.unitOf laws e ℓ * (leftMulR (R.regAlgebra laws) (R.slotAction h *ᵥ x) ⊗ₖ
            (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) *
            (A * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z) := by
          rw [h1]; simp only [Matrix.mul_assoc]
    _ = (leftMulR (R.regAlgebra laws) (M.unit b' j₁ j₂) ⊗ₖ
            (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
            ((R.unitOf laws e ℓ * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
              (M.unit c k₁ k₂)) * A) := by
          rw [h2, h3]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h4]; simp only [Matrix.mul_assoc]

end MoritaLines

namespace MoritaLines

variable {laws : R.Laws} (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b)

/-- **The reading of a doubled test at a pair of probe indices** (Lemma 14.37: the matching matrix indices of the
selected line are summed): at two indices `i, j` on the column `c` with the left block `b'`, the inner product of the
basis vector of `j` moved by the units from `j` to `i` with the test applied to the basis vector of `i` moved by the
units at `i`; zero at the other indices. -/
def doubledRead {u : List (Fin R.letters)} (g h : R.Perms) (c b' : Fin M.blocks)
    (i j : M.BasisIdx u × M.UnitIdx × M.UnitIdx)
    (W : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) : L.K :=
  if hi : i.2.1.1 = b' ∧ i.2.2.1 = c then
    if hj : j.2.1.1 = b' ∧ j.2.2.1 = c then
      R.inner (M.inUnits u g h b' (hi.1 ▸ i.2.1.2) (hj.1 ▸ j.2.1.2) c (hj.2 ▸ j.2.2.2) (hi.2 ▸ i.2.2.2) *ᵥ
          M.basisVec hsize j.1)
        (W *ᵥ (M.inUnits u g h b' (hi.1 ▸ i.2.1.2) (hi.1 ▸ i.2.1.2) c (hi.2 ▸ i.2.2.2) (hi.2 ▸ i.2.2.2) *ᵥ
          M.basisVec hsize i.1))
    else 0
  else 0

end MoritaLines

namespace RecordDatum

variable (R) (laws : R.Laws)

/-- The doubled test of a probe row: the readers of the output selected word after the twisted node, followed by its
reflection. -/
def doubledTest {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (h : R.Perms) (sv : SelWord R) :
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K :=
  R.adj (R.selAt laws v (R.posOf sv) * (R.unitOf laws e ℓ *
      (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)))) *
    (R.selAt laws v (R.posOf sv) * (R.unitOf laws e ℓ *
      (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))))

end RecordDatum

namespace MultLines

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

omit ML in
/-- The inner product is conjugate linear in the left argument. -/
theorem inner_smul_left' {X : Type} [Fintype X] (w x : X → L.K) (a : L.K) :
    R.inner (a • w) x = R.conj a * R.inner w x := by
  simp only [RecordDatum.inner, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The doubled probe row on the column** (the core of `prowAt_doubled`): at two indices with the left block `b'` and
the right block `c`, the product of the entries is the inner product of the two moved basis vectors under the doubled
test, divided by the norm of the line. -/
theorem prowAt_doubled_on {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v)
    (hv : ∀ s ∈ sv, M.isLine s.1) (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b') (p p' : M.BasisIdx u)
    (jo jo' : Fin (M.size b')) (kq kq' : Fin (M.size c)) :
    M.prowAt u (ML.prow e ℓ h sv ev c) (p, ⟨b', jo⟩, ⟨c, kq⟩) *
        R.conj (M.prowAt u (ML.prow e ℓ h sv ev c) (p', ⟨b', jo'⟩, ⟨c, kq'⟩)) =
      (ML.norm sv b' c (M.lineIdx sv b' c hb))⁻¹ *
        R.inner (M.inUnits u (R.topLabel e ℓ) h b' jo jo' c kq' kq *ᵥ M.basisVec hsize p')
          (R.doubledTest laws e ℓ h sv *ᵥ (M.inUnits u (R.topLabel e ℓ) h b' jo jo c kq kq *ᵥ M.basisVec hsize p)) := by
  have hx : ∀ (q : M.BasisIdx u) (jx : Fin (M.size b')) (kx : Fin (M.size c)),
      M.prowAt u (ML.prow e ℓ h sv ev c) (q, ⟨b', jx⟩, ⟨c, kx⟩) =
        ML.basisCoef ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, jx, kx⟩
          ((R.unitOf laws e ℓ * (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) *ᵥ
            M.basisVec hsize q) := by
    intro q jx kx
    unfold MoritaLines.prowAt
    rw [ML.prow_mk]
    simp only [↓reduceIte]
    rw [dite_eq_left hb]
    rfl
  have hE : ∀ (q : M.BasisIdx u) (j₂ : Fin (M.size b')) (k₁ : Fin (M.size c)),
      (R.selAt laws v (R.posOf sv) * (R.unitOf laws e ℓ *
          (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)))) *ᵥ
          (M.inUnits u (R.topLabel e ℓ) h b' jo j₂ c k₁ kq *ᵥ M.basisVec hsize q) =
        ML.basisCoef ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, j₂, k₁⟩
            ((R.unitOf laws e ℓ * (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) *ᵥ
              M.basisVec hsize q) •
          M.basisVec hsize ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, jo, kq⟩ := by
    intro q j₂ k₁
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, M.twisted_mul_inUnits e ℓ h b' jo j₂ c k₁ kq, ← Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ML.selAt_units sv ev hv b' c hb jo j₂ k₁ kq]
  unfold RecordDatum.doubledTest
  rw [← Matrix.mulVec_mulVec, R.inner_mulVec_adj laws, R.adj_adj laws, hE p jo kq, hE p' jo' kq', inner_smul_left',
    MultLines.inner_smul_right', ML.inner_basisVec_same, hx p jo kq, hx p' jo' kq']
  simp only [↓reduceIte]
  have hn := ML.norm_ne sv b' c (M.lineIdx sv b' c hb)
  field_simp

/-- **The doubled probe row is read linearly off the doubled test** (Lemma 14.37: `x x^*` is the reading of a native
test at a bounded boundary, and by orthogonality of matrix units this gives a positive multiple of the outer product of
the row with itself on the short port): at an output column `c` whose left block is
`b'`, every product of two entries of the probe row is the reading of the doubled test at the two indices, divided by
the norm of the line. -/
theorem prowAt_doubled {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v)
    (hv : ∀ s ∈ sv, M.isLine s.1) (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b')
    (i j : M.BasisIdx u × M.UnitIdx × M.UnitIdx) :
    M.prowAt u (ML.prow e ℓ h sv ev c) i * R.conj (M.prowAt u (ML.prow e ℓ h sv ev c) j) =
      (ML.norm sv b' c (M.lineIdx sv b' c hb))⁻¹ *
        M.doubledRead hsize (R.topLabel e ℓ) h c b' i j (R.doubledTest laws e ℓ h sv) := by
  obtain ⟨p, ⟨bo, jo⟩, ⟨cq, kq⟩⟩ := i
  obtain ⟨p', ⟨bo', jo'⟩, ⟨cq', kq'⟩⟩ := j
  have hoff : ∀ (p₀ : M.BasisIdx u) (b₀ : Fin M.blocks) (j₀ : Fin (M.size b₀)) (c₀ : Fin M.blocks)
      (k₀ : Fin (M.size c₀)), ¬ (b₀ = b' ∧ c₀ = c) → M.prowAt u (ML.prow e ℓ h sv ev c) (p₀, ⟨b₀, j₀⟩, ⟨c₀, k₀⟩) = 0 := by
    intro p₀ b₀ j₀ c₀ k₀ hn
    unfold MoritaLines.prowAt
    rw [ML.prow_mk]
    by_cases hc : c₀ = c
    · subst hc
      have hb₀ : ¬ M.leftOf sv c₀ = some b₀ := fun e' => hn ⟨(Option.some.inj (hb.symm.trans e')).symm, rfl⟩
      simp [hb₀]
    · simp [hc]
  unfold MoritaLines.doubledRead
  simp only
  by_cases hi : bo = b' ∧ cq = c
  · by_cases hj : bo' = b' ∧ cq' = c
    · obtain ⟨hb₁, hc₁⟩ := hi
      obtain ⟨hb₂, hc₂⟩ := hj
      have e₁ : b' = bo := hb₁.symm
      have e₂ : c = cq := hc₁.symm
      have e₃ : b' = bo' := hb₂.symm
      have e₄ : c = cq' := hc₂.symm
      subst e₁ e₂ e₃ e₄
      rw [dite_eq_left (⟨rfl, rfl⟩ : b' = b' ∧ c = c), dite_eq_left (⟨rfl, rfl⟩ : b' = b' ∧ c = c)]
      exact ML.prowAt_doubled_on e ℓ h sv ev hv c b' hb p p' jo jo' kq kq'
    · rw [hoff p' bo' jo' cq' kq' hj, map_zero, mul_zero, dite_eq_left hi, dite_eq_right hj, mul_zero]
  · rw [hoff p bo jo cq kq hi, zero_mul, dite_eq_right hi, mul_zero]

end MultLines


/-! ## Finitely many rays -/

namespace RecordDatum

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
