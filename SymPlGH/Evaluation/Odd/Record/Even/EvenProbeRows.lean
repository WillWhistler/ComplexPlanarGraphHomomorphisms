module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenMultLineWords
public import SymPlGH.Evaluation.Odd.Record.MultLinesWords

/-!
# Probe rows: rows into words of line letters at one output column

Lemma 14.37 (the column `u_c` at an outer column `c` is computed with one ledger, the whole coherent row included,
by the strip messages and the fixed banks on the enlarged ports; one column of each enlarged child is forced by its old
output line).

The enlarged disks of an island map ports carrying the physical rails into old words, whose letters are lines. Their
rows are read at one OUTPUT column `c` (`MultLines.prow`): a coefficient for every basis index of the input word
(every slot choice, every multiplicity index of the rails) and every line of the output word at the column `c`, the
lines at the pair of the partial bijection of the output selected word. All probe rows have one type
(`MoritaLines.PRow`), whatever the input word.

* `MultLines.prow_comp`: a composite whose second arm is read at the twist `1` is the local matrix of its first arm
  (`MultLines.lmat`) followed by the probe row of the second arm at the same output column, summed over the basis of
  the middle word (`MoritaLines.compP`). The second arm is right-linear at the twist `1`, so no other column of it is read.
* `MultLines.prow_split`: the probe row of a node at the twist `h` is the local matrix of the identity of its input word
  at `h` followed by its probe row at the twist `1`.
* `MultLines.prow_tensor`: a tensor product of two maps into words of line letters is read at the output column `c` of
  the second factor and at the output column `c₁` of the first, `c₁` the left block of the output word of the second
  factor at `c` (`MoritaLines.tensP`). Each factor is read at one column.
* `MultLines.trow_one_rightProj`: at the twist `1` the right block and the right index of the output are those of the
  input (right-linearity of the value at the unit).
* `MultLines.fullRowOf_eq_readRow`: on input and output words of line letters, the full row of the evaluator at a
  column (twist `1`) is read off the probe row at that column, at the input lines of the input selected word
  (`MoritaLines.readRow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## Words of line letters: the index of the bijection of a concatenation -/

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- The index of the bijection of a concatenation of words of line letters is the concatenation of the indices. -/
theorem lineIdx_append (sw₁ sw₂ : SelWord R) (hl₁ : ∀ s ∈ sw₁, M.isLine s.1) (hl₂ : ∀ s ∈ sw₂, M.isLine s.1)
    (b c₁ c : Fin M.blocks) (h : M.leftOf (sw₁ ++ sw₂) c = some b) (h₁ : M.leftOf sw₁ c₁ = some b)
    (h₂ : M.leftOf sw₂ c = some c₁) :
    M.lineIdx (sw₁ ++ sw₂) b c h = M.midxAppend sw₁ sw₂ b c₁ c (M.lineIdx sw₁ b c₁ h₁) (M.lineIdx sw₂ c₁ c h₂) := by
  have hl : ∀ s ∈ sw₁ ++ sw₂, M.isLine s.1 := fun s hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact hl₁ s hs
    · exact hl₂ s hs
  exact (M.midx_subsingleton _ hl b c).elim _ _

end MoritaLines

/-! ## Basis vectors under the right action -/

namespace MoritaLines

variable {M : MoritaLines R laws}

/-- **The right diagonal unit `e_(c,k,k)` on a basis index**: `1` when the right block and the right index of the index
are `(c, k)`, `0` otherwise. -/
def rightProj (c : Fin M.blocks) (k : Fin (M.size c)) {u : List (Fin R.letters)} (p : M.BasisIdx u) : L.K :=
  if h : c = p.2.2.1 then (if (h ▸ k) = p.2.2.2.2.2 then 1 else 0) else 0

end MoritaLines

namespace MultLines

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

include ML in
/-- **The right diagonal unit on a basis vector** keeps it when its right block and index are those of the unit. -/
theorem basisVec_rightUnit {u : List (Fin R.letters)} (c : Fin M.blocks) (k : Fin (M.size c)) (p : M.BasisIdx u) :
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c k k) *ᵥ M.basisVec hsize p =
      M.rightProj c k p • M.basisVec hsize p := by
  obtain ⟨⟨sw, rfl⟩, b, c', ι, j, k'⟩ := p
  rw [MoritaLines.basisVec_mk, ML.line_right]
  unfold MoritaLines.rightProj
  simp only
  by_cases hc : c = c'
  · subst hc
    by_cases hk : k = k'
    · subst hk
      simp
    · simp [hk]
  · simp [hc]

/-- **The coefficient of a basis vector.** -/
theorem basisCoef_basisVec {u : List (Fin R.letters)} (p q : M.BasisIdx u) :
    ML.basisCoef q (M.basisVec hsize p) = if p = q then 1 else 0 := by
  have e : M.basisVec hsize p = ∑ r : M.BasisIdx u, (if p = r then (1 : L.K) else 0) • M.basisVec hsize r := by
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [e, ML.basisCoef_sum]

/-- **The coefficient of a vector after the right diagonal unit.** -/
theorem basisCoef_rightUnit {u : List (Fin R.letters)} (c : Fin M.blocks) (k : Fin (M.size c))
    (y : R.Reg × WordIdx R.letterDim u → L.K) (q : M.BasisIdx u) :
    ML.basisCoef q (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c k k) *ᵥ y) =
      M.rightProj c k q * ML.basisCoef q y := by
  conv_lhs => rw [ML.basis_expand y]
  rw [Matrix.mulVec_sum, ML.basisCoef_finsetSum]
  simp only [Matrix.mulVec_smul, ML.basisVec_rightUnit, smul_smul, ML.basisCoef_smul, ML.basisCoef_basisVec, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- **At the twist `1` a row keeps the right block and the right index** (right-linearity of the value at the unit,
Lemma 13.19): the row vanishes unless the output index has the right block and right index of the input. -/
theorem trow_one_rightProj {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (s : SelOver R u) (b c : Fin M.blocks) (ι : M.MIdx s.1 b c)
    (j : Fin (M.size b)) (k : Fin (M.size c)) (q : M.BasisIdx v) :
    ML.trow e ℓ 1 ⟨s, b, c, ι, j, k⟩ q = M.rightProj c k q * ML.trow e ℓ 1 ⟨s, b, c, ι, j, k⟩ q := by
  have h1 : R.unitOf laws e ℓ *
      (R.slotAction 1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) = R.unitOf laws e ℓ := by
    rw [laws.slotAction_one, Matrix.one_kronecker_one, Matrix.mul_one]
  have fix : M.basisVec hsize ⟨s, b, c, ι, j, k⟩ =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c k k) *ᵥ
        M.basisVec hsize ⟨s, b, c, ι, j, k⟩ := by
    rw [ML.basisVec_rightUnit]
    unfold MoritaLines.rightProj
    simp
  unfold trow basisRow
  rw [h1]
  conv_lhs => rw [fix, Matrix.mulVec_mulVec, R.term_rightLin laws e ℓ, ← Matrix.mulVec_mulVec, ML.basisCoef_rightUnit]

/-! ## Probe rows -/

end MultLines

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- **The space of probe rows** (for Lemma 14.38): a coefficient for every basis index of every
input word, every left unit
index and every right unit index of the output. -/
abbrev PRow := (Σ u : List (Fin R.letters), M.BasisIdx u) → M.UnitIdx → M.UnitIdx → L.K

/-- **The space of local matrices**: a coefficient for every basis index of every input word and every basis index of
every output word. -/
abbrev LMat := (Σ u : List (Fin R.letters), M.BasisIdx u) → (Σ v : List (Fin R.letters), M.BasisIdx v) → L.K

variable {M} (hsize : ∀ b, 0 < M.size b)

/-- **The composite step on probe rows**: a local matrix into the word `v` followed by a probe row from `v`, summed over
the basis of `v`. -/
def compP (v : List (Fin R.letters)) (A : M.LMat) (G : M.PRow) : M.PRow :=
  fun p o q => ∑ r : M.BasisIdx v, G ⟨v, r⟩ o q * A p ⟨v, r⟩

/-- The pair of basis data of a basis index of a concatenation. -/
def pairOfBasis {u u' : List (Fin R.letters)} (p : M.BasisIdx (u ++ u')) : M.BasisPair u u' :=
  (Equiv.ofBijective (M.basisOfPair (u := u) (u' := u')) M.basisOfPair_bijective).symm p

/-- The basis of the pair of a basis index of a concatenation is the index. -/
theorem basisOfPair_pairOfBasis {u u' : List (Fin R.letters)} (p : M.BasisIdx (u ++ u')) :
    M.basisOfPair (M.pairOfBasis p) = p :=
  (Equiv.ofBijective (M.basisOfPair (u := u) (u' := u')) M.basisOfPair_bijective).apply_symm_apply p

/-- **The tensor step on probe rows** at the middle output block `c₁`: the input split as a pair of basis data, the right
output index of the first row contracted with the left output index of the second. -/
def tensP (u₁ u₂ : List (Fin R.letters)) (c₁ : Fin M.blocks) (X₁ X₂ : M.PRow) : M.PRow :=
  fun p o q => if hu : p.1 = u₁ ++ u₂ then
      ∑ m : Fin (M.size c₁), X₁ ⟨u₁, M.pairLeft (M.pairOfBasis (hu ▸ p.2)) ⟨0, hsize _⟩⟩ o ⟨c₁, m⟩ *
        X₂ ⟨u₂, M.pairRight (M.pairOfBasis (hu ▸ p.2)) ⟨0, hsize _⟩⟩ ⟨c₁, m⟩ q
    else 0

/-- **The full row read off a probe row** at the input lines of a selected word of line letters at the column `c`
(Lemmas 14.34 and 14.37): at an input pair `(b, c)` of the partial bijection of `su`, the probe row at the input line
of `su` with right index `0`; zero at the other input blocks. -/
def readRow {u : List (Fin R.letters)} (su : SelWord R) (eu : su.letters = u) (c : Fin M.blocks) (G : M.PRow) :
    M.FullRow :=
  fun q => if hb : M.leftOf su c = some q.1.1 then
    G ⟨u, ⟨⟨su, eu⟩, q.1.1, c, M.lineIdx su q.1.1 c hb, q.1.2, ⟨0, hsize c⟩⟩⟩ q.2.1 q.2.2 else 0

/-- The read row is homogeneous. -/
theorem readRow_smul {u : List (Fin R.letters)} (su : SelWord R) (eu : su.letters = u) (c : Fin M.blocks) (s : L.K)
    (G : M.PRow) : M.readRow hsize su eu c (s • G) = s • M.readRow hsize su eu c G := by
  funext q
  simp only [readRow, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The read row of zero is zero. -/
theorem readRow_zero {u : List (Fin R.letters)} (su : SelWord R) (eu : su.letters = u) (c : Fin M.blocks) :
    M.readRow hsize su eu c 0 = 0 := by
  funext q
  unfold readRow
  split_ifs <;> rfl

end MoritaLines

namespace MultLines

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The probe row of a twisted node at an output column** (Lemma 14.37): at an input basis index of its input word, an
output line of the selected word `sv` at the pair `(b', c)` of its partial bijection and the indices `(j', k')`, the
row of the node; zero at every other index. -/
def prow {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v) (c : Fin M.blocks) : M.PRow :=
  fun p o q =>
    if hu : p.1 = u then
      if q.1 = c then
        if hb : M.leftOf sv q.1 = some o.1 then
          ML.trow e ℓ h (hu ▸ p.2) ⟨⟨sv, ev⟩, o.1, q.1, M.lineIdx sv o.1 q.1 hb, o.2, q.2⟩
        else 0
      else 0
    else 0

/-- **The local matrix of a twisted node**: its row at basis indices of its input and output words, zero elsewhere. -/
def lmat {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (h : R.Perms) : M.LMat :=
  fun p r => if hu : p.1 = u then (if hv : r.1 = v then ML.trow e ℓ h (hu ▸ p.2) (hv ▸ r.2) else 0) else 0

/-- The probe row of a labelled expression at its output column. -/
theorem prow_mk {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v) (c : Fin M.blocks) (p : M.BasisIdx u) (o q : M.UnitIdx) :
    ML.prow e ℓ h sv ev c ⟨u, p⟩ o q =
      if q.1 = c then
        if hb : M.leftOf sv q.1 = some o.1 then
          ML.trow e ℓ h p ⟨⟨sv, ev⟩, o.1, q.1, M.lineIdx sv o.1 q.1 hb, o.2, q.2⟩
        else 0
      else 0 := by
  unfold prow
  simp only [↓reduceDIte]

/-- The probe row of a labelled expression vanishes at other columns. -/
theorem prow_other {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v) (c : Fin M.blocks) (p : Σ w : List (Fin R.letters), M.BasisIdx w)
    (hp : p.1 ≠ u) (o q : M.UnitIdx) : ML.prow e ℓ h sv ev c p o q = 0 := by
  unfold prow
  simp only [hp, ↓reduceDIte]

/-- A nonzero entry of a probe row sits at an index of its input word, at its output column, on the partial bijection
of its output word. -/
theorem prow_ne_zero {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v)
    (c : Fin M.blocks) (p : Σ w : List (Fin R.letters), M.BasisIdx w) (o q : M.UnitIdx)
    (hne : ML.prow e ℓ h sv ev c p o q ≠ 0) : p.1 = u ∧ q.1 = c ∧ M.leftOf sv q.1 = some o.1 := by
  unfold prow at hne
  split_ifs at hne with hu hq hb
  · exact ⟨hu, hq, hb⟩
  all_goals exact absurd rfl hne

/-- **A probe row vanishes at an output column outside the partial bijection** of its output word. -/
theorem prow_eq_zero_of_leftOf {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v)
    (c : Fin M.blocks) (hc : M.leftOf sv c = none) : ML.prow e ℓ h sv ev c = 0 := by
  funext p o q
  by_contra hne
  obtain ⟨_, hq, hb⟩ := ML.prow_ne_zero e ℓ h sv ev c p o q hne
  rw [hq, hc] at hb
  exact absurd hb (by simp)

/-- The line matrix of a labelled expression. -/
theorem lmat_mk {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (h : R.Perms) (p : M.BasisIdx u) (r : M.BasisIdx v) : ML.lmat e ℓ h ⟨u, p⟩ ⟨v, r⟩ = ML.trow e ℓ h p r := by
  unfold lmat
  simp only [↓reduceDIte]

/-- **The probe row of a composite** (Lemma 14.37): the local matrix of the first arm at the twist `h`,
followed by the probe row of the second arm at the twist `1` and the same output column. -/
theorem prow_comp {u v w : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature v w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f g)) (hc : R.ConsistentNode laws (Expr.comp f g) ℓ)
    (h : R.Perms) (sw : SelWord R) (ew : sw.letters = w) (c : Fin M.blocks) :
    ML.prow (Expr.comp f g) ℓ h sw ew c = M.compP v (ML.lmat f ℓ.2.1 h) (ML.prow g ℓ.2.2 1 sw ew c) := by
  funext p o q
  obtain ⟨u', p⟩ := p
  unfold MoritaLines.compP
  by_cases hu : u' = u
  · subst hu
    simp only [ML.prow_mk, ML.lmat_mk]
    by_cases hq : q.1 = c
    · simp only [hq, ↓reduceIte]
      by_cases hb : M.leftOf sw c = some o.1
      · subst hq
        simp only [hb, ↓reduceDIte]
        rw [ML.trow_comp f g ℓ hc h]
      · simp only [hb, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
    · simp only [hq, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  · rw [ML.prow_other _ _ _ _ _ _ _ hu]
    symm
    refine Finset.sum_eq_zero fun r _ => ?_
    unfold lmat
    simp only [hu, ↓reduceDIte, mul_zero]

/-- **The probe row of a tensor product** of two maps into words of line letters (Lemma 14.37): at the output
column `c`, the second factor at `c` and the first at the left block `c₁` of the output word of the second factor. -/
theorem prow_tensor {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature u' v')
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)) (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ)
    (h : R.Perms) (sv₁ sv₂ : SelWord R) (ev₁ : sv₁.letters = v) (ev₂ : sv₂.letters = v')
    (hl₁ : ∀ s ∈ sv₁, M.isLine s.1) (hl₂ : ∀ s ∈ sv₂, M.isLine s.1)
    (ev : (sv₁ ++ sv₂).letters = v ++ v') (c c₁ : Fin M.blocks) (hc₁ : M.leftOf sv₂ c = some c₁) :
    ML.prow (Expr.tensor f g) ℓ h (sv₁ ++ sv₂) ev c =
      M.tensP hsize u u' c₁ (ML.prow f ℓ.2.1 (R.topLabel g ℓ.2.2 * h) sv₁ ev₁ c₁) (ML.prow g ℓ.2.2 h sv₂ ev₂ c) := by
  funext p o q
  obtain ⟨w, p⟩ := p
  unfold MoritaLines.tensP
  by_cases hu : w = u ++ u'
  · subst hu
    simp only [ML.prow_mk, ↓reduceDIte]
    set x := M.pairOfBasis p with hx
    have hpx : p = M.basisOfPair x := (M.basisOfPair_pairOfBasis p).symm
    by_cases hq : q.1 = c
    · simp only [hq, ↓reduceIte]
      have happ : M.leftOf (sv₁ ++ sv₂) c = M.leftOf sv₁ c₁ := by
        rw [MoritaLines.leftOf_append, hc₁]
        rfl
      by_cases hb : M.leftOf sv₁ c₁ = some o.1
      · have hb' : M.leftOf (sv₁ ++ sv₂) c = some o.1 := happ.trans hb
        subst hq
        simp only [hb', hb, hc₁, ↓reduceDIte]
        let y : M.BasisPair v v' := ⟨⟨sv₁, ev₁⟩, ⟨sv₂, ev₂⟩, o.1, c₁, q.1, M.lineIdx sv₁ o.1 c₁ hb,
          M.lineIdx sv₂ c₁ q.1 hc₁, o.2, q.2⟩
        have hy : (⟨⟨sv₁ ++ sv₂, ev⟩, o.1, q.1, M.lineIdx (sv₁ ++ sv₂) o.1 q.1 hb', o.2, q.2⟩ : M.BasisIdx (v ++ v')) =
            M.basisOfPair y := by
          unfold MoritaLines.basisOfPair
          rw [M.lineIdx_append sv₁ sv₂ hl₁ hl₂ o.1 c₁ q.1 hb' hb hc₁]
          rfl
        rw [hy]
        conv_lhs => rw [hpx]
        rw [ML.trow_tensor f g ℓ hc h x y]
        rfl
      · have hb' : ¬ M.leftOf (sv₁ ++ sv₂) c = some o.1 := fun e => hb (happ.symm.trans e)
        simp only [hb', ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        simp only [hb, ↓reduceDIte, zero_mul]
    · simp only [hq, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      simp only [mul_zero]
  · rw [ML.prow_other _ _ _ _ _ _ _ hu]
    simp only [hu, ↓reduceDIte]

/-- **The full row of the evaluator read off a probe row** (Lemmas 14.34 and 14.37): at the twist `1`, on input and
output words of line letters, the full row of a node at the column `c` is its probe row at the output column `c`, read
at the input line of the input selected word at its pair of the partial bijection. -/
theorem fullRowOf_eq_readRow (W : WordLines M) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v)
    (hlu : ∀ s ∈ su, M.isLine s.1) (hlv : ∀ s ∈ sv, M.isLine s.1) (c : Fin M.blocks) :
    W.fullRowOf hsize e ℓ 1 su sv eu ev c = M.readRow hsize su eu c (ML.prow e ℓ 1 sv ev c) := by
  funext q
  obtain ⟨⟨b, j⟩, ⟨b', j'⟩, ⟨c', k'⟩⟩ := q
  unfold WordLines.fullRowOf MoritaLines.readRow
  simp only
  by_cases hb : M.leftOf su c = some b
  · simp only [hb, ↓reduceDIte, ML.prow_mk]
    by_cases hb' : M.leftOf sv c' = some b'
    · rw [ML.trueRow_eq_trow W e ℓ 1 su sv eu ev hlu hlv b c hb j b' c' hb' j' k']
      by_cases hc : c' = c
      · subst hc
        simp only [hb', ↓reduceIte, ↓reduceDIte]
      · simp only [hc, ↓reduceIte]
        rw [ML.trow_one_rightProj]
        unfold MoritaLines.rightProj
        simp only [show ¬ (c = c') from fun e => hc e.symm, ↓reduceDIte, zero_mul]
    · rw [W.trueRow_output_off hsize e ℓ 1 su sv eu ev b c j b' c' hb' j' k']
      by_cases hc : c' = c
      · simp only [hc, ↓reduceIte]
        subst hc
        simp only [hb', ↓reduceDIte]
      · simp only [hc, ↓reduceIte]
  · rw [W.trueRow_input_off hsize e ℓ 1 su sv eu ev b c hb j b' c' j' k']
    simp only [hb, ↓reduceDIte]

end MultLines

end SymPlGH.Evaluation.Odd.Record
