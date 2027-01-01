module

public import SymPlGH.Decision.Compile.Bal.OrdPal.LeafLits
public import SymPlGH.Decision.Compile.Bal.OrdPal.PaletteReps
public import SymPlGH.Decision.Compile.Bal.OrdPal.LineHyps
public import SymPlGH.Evaluation.Ordinary.OddExtraPinch
public import SymPlGH.Evaluation.Ordinary.ProbeRotate

/-!
# The row and palette matrices of the ordinary table at the frame

Section 43 (the coefficient matrices are supplied separately for each test, and every `B` in the tests
intertwines these passages; the specified maps are
native and natural for `Z`).

The realized layer of the ordinary table (`OrdRealTable`) needs, for every row of the literal table, a map between
right-nested powers of the letter that is natural for the aggregate detector and generated in the alphabet of the
frame, with the coefficient of the row as its flat matrix; and the same for the cup of `A` and the projection `J J^†`.

* **The coefficients through the leaves** (`OrdLitTable.ketBra`, `ketBraCoef`): the table with the coefficient
  `(v^† v)⁻¹ w v^†` of every row, for the value `w` of the row and `v` of its leaf; a zero leaf has a zero row.
* **Maps carried to the right-nested powers** (`canonIdx`, `canonMat`, `canonCol`): the coherence onto the
  right-nested power keeps the row-major numbers (`matE_canonMat`, `matE_canonCol`) and reads generated and
  represented maps (`canonMat_mem`, `canonCol_mem`, `canonCol_libRep`); a natural map carried to the powers is natural
  (`canonMat_natural`).
* **Natural and generated forms of a ket-bra** (`ketBra_natural_mem`): for a natural `B`, a represented generated
  state `u` of its source and a generated state `w` of its target with `t (B u) = s w`, `s ≠ 0`, the multiples of
  `w u^†` are natural (`B` after the projection `u u^†`) and generated.
* **The row matrices** (`exists_rowExpr`, `exists_rowMat`): the value of every row is a multiple of the literal value
  of a leaf expression on as many letters, and the coefficient of every row through its leaf is the flat matrix of a
  natural generated map.
* **The palette matrices** (`exists_cupMat`, `exists_projMat`): the cup of `A` is the structural cup `Δ η`
  (`palSlotEnc_twelve`), and `J J^†` is the Gram of the split tilde (`oddEncJ_eq_matE`, `splitTilde_gram`), both
  natural and generated in the alphabet of the frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Evaluation.Ordinary.Palette
open SymPlGH.Evaluation.Ordinary hiding wlen
open SymPlGH.Evaluation.Odd.Chains OrderedCoordinateMatrix SymPlGH.Decision.Spaces.Pair SymPlGH.Assembly
  SymPlGH.FiniteType SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces.Fibres
  SymPlGH.Decision.Bounded SymPlGH
open scoped Matrix Kronecker

/-! ### The coefficients through the values of the leaves -/

section KetBra

variable {c : SheetCode} {Lv : List ℝ}

/-- A flat column with zero Gram vanishes. -/
theorem fcol_eq_zero_of_gram {n : ℕ} {v : FM} (hv : Boxed n 1 v)
    (h : fmul 1 n 1 (fadj n 1 v) v 0 0 = 0) : v = 0 := by
  have hs : ∑ k ∈ Finset.range n, star (v k 0) * v k 0 = 0 := by
    rw [← h]
    show _ = if 0 < 1 ∧ 0 < 1 then ∑ k ∈ Finset.range n, fadj n 1 v 0 k * v k 0 else 0
    rw [ite_eq_left ⟨Nat.one_pos, Nat.one_pos⟩]
    exact Finset.sum_congr rfl fun k hk => by
      show _ = (if 0 < 1 ∧ k < n then star (v k 0) else 0) * v k 0
      rw [ite_eq_left ⟨Nat.one_pos, Finset.mem_range.1 hk⟩]
  have hre : ∑ k ∈ Finset.range n, Complex.normSq (v k 0) = 0 := by
    have hc : ((∑ k ∈ Finset.range n, Complex.normSq (v k 0) : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_sum, ← hs]
      exact Finset.sum_congr rfl fun k _ => by rw [Complex.normSq_eq_conj_mul_self]; rfl
    exact_mod_cast hc
  have hz : ∀ k ∈ Finset.range n, v k 0 = 0 := fun k hk =>
    Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (v i 0)).1 hre k hk)
  refine Boxed.ext hv (boxed_zero n 1) fun i hi j hj => ?_
  obtain rfl : j = 0 := by omega
  exact hz i (Finset.mem_range.2 hi)

/-- A boxed `1 × 1` flat matrix is its entry times the identity. -/
theorem fbox_one_eq {M : FM} (h : Boxed 1 1 M) : M = M 0 0 • fid 1 :=
  Boxed.ext h ((boxed_fid 1).smul _) fun i hi j hj => by
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simp [fid]

/-- **The Gram of the value of a leaf**, `v^† v` for the column `v` of the leaf `b`. -/
def leafGramAt (T : OrdLitTableAt pf c Lv) (b : ℕ) : ℂ :=
  fmul 1 (qOfAt pf c ^ T.len b) 1 (fadj (qOfAt pf c ^ T.len b) 1 (leafValAt pf c Lv (T.len b) (T.lit b)))
    (leafValAt pf c Lv (T.len b) (T.lit b)) 0 0

/-- `leafGramAt` at the period of the procedure. -/
abbrev leafGram := @leafGramAt codePeriod

/-- **The coefficient of a row through the value of its leaf**: the value `w` of the row times the adjoint of the value
`v` of its leaf, over the Gram of the leaf, `(v^† v)⁻¹ w v^†`. -/
def ketBraCoefAt (T : OrdLitTableAt pf c Lv) (ρ : ORow) : FM :=
  (leafGramAt pf T (T.leaf ρ))⁻¹ • fmul (qOfAt pf c ^ rowLen T.len ρ) 1 (qOfAt pf c ^ T.len (T.leaf ρ))
    (rowValAt pf c Lv T.J T.len (fun a => leafValAt pf c Lv (T.len a) (T.lit a)) ρ)
    (fadj (qOfAt pf c ^ T.len (T.leaf ρ)) 1 (leafValAt pf c Lv (T.len (T.leaf ρ)) (T.lit (T.leaf ρ))))

/-- `ketBraCoefAt` at the period of the procedure. -/
abbrev ketBraCoef := @ketBraCoefAt codePeriod

variable {pf} in
/-- **The literal table with the coefficients through the values of the leaves** (Section 43): the same encoding and
leaves, and as coefficient of every row its value times the adjoint of the value of its leaf over the Gram of the
leaf; a row with a zero leaf has the value zero, so it is still the coefficient times the leaf. -/
def OrdLitTableAt.ketBra (T : OrdLitTableAt pf c Lv) : OrdLitTableAt pf c Lv where
  J := T.J
  nl := T.nl
  len := T.len
  lit := T.lit
  leaf := T.leaf
  coef := ketBraCoefAt pf T
  J_boxed := T.J_boxed
  J_iso := T.J_iso
  lit_good := T.lit_good
  leaf_lt := T.leaf_lt
  coef_boxed := fun _ _ => (boxed_fmul _ _ _ _ _).smul _
  row_eq := fun ρ hρ => by
    have hv : Boxed (qOfAt pf c ^ T.len (T.leaf ρ)) 1 (leafValAt pf c Lv (T.len (T.leaf ρ)) (T.lit (T.leaf ρ))) :=
      boxed_litVal _ _ _ _
    have hw := T.row_eq ρ hρ
    have hwb : Boxed (qOfAt pf c ^ rowLen T.len ρ) 1
        (rowValAt pf c Lv T.J T.len (fun a => leafValAt pf c Lv (T.len a) (T.lit a)) ρ) :=
      hw ▸ boxed_fmul _ _ _ _ _
    have hG : fmul 1 (qOfAt pf c ^ T.len (T.leaf ρ)) 1
        (fadj (qOfAt pf c ^ T.len (T.leaf ρ)) 1 (leafValAt pf c Lv (T.len (T.leaf ρ)) (T.lit (T.leaf ρ))))
        (leafValAt pf c Lv (T.len (T.leaf ρ)) (T.lit (T.leaf ρ))) = leafGramAt pf T (T.leaf ρ) • fid 1 :=
      fbox_one_eq (boxed_fmul _ _ _ _ _)
    show _ = fmul _ _ 1 (ketBraCoefAt pf T ρ) _
    unfold ketBraCoefAt
    rw [fmul_smul_left, fmul_assoc, hG, fmul_smul_right, fmul_fid_right hwb, smul_smul]
    by_cases h0 : leafGramAt pf T (T.leaf ρ) = 0
    · rw [hw, fcol_eq_zero_of_gram hv h0, fmul_zero_right, smul_zero]
    · rw [inv_mul_cancel₀ h0, one_smul]

/-- `OrdLitTableAt.ketBra` at the period of the procedure. -/
abbrev OrdLitTable.ketBra {c : SheetCode} {Lv : List ℝ} (T : OrdLitTable c Lv) : OrdLitTable c Lv :=
  OrdLitTableAt.ketBra T

/-- The coefficient of the ket-bra table is its ket-bra coefficient. -/
theorem ketBra_coefAt (T : OrdLitTableAt pf c Lv) : T.ketBra.coef = ketBraCoefAt pf T := rfl

end KetBra

/-! ### Maps carried to the right-nested powers -/

section Canon

variable {dim : Unit → ℕ}

/-- The right-nested word on the letters of a word of `m` letters is the right-nested power. -/
theorem canonL_wlistL_eq {W : Word Unit} {m : ℕ} (h : wlen W = m) :
    canonL (wlistL W) = canonL (List.replicate m ()) := by
  rw [canonL_wlistL_unit, length_wlistL, h]

variable (dim) in
/-- **The coordinates of a word carried to the right-nested power** on as many letters. -/
def canonIdx (W : Word Unit) {m : ℕ} (h : wlen W = m) :
    Word.Index dim W ≃ Word.Index dim (canonL (List.replicate m ())) :=
  (canonDE (dim := dim) W).trans (eqIdx dim (canonL_wlistL_eq h))

/-- The numbering of an index transported along an equality of words is its numbering. -/
theorem treeNum_eqIdx_apply {qA : ℕ} (e : Fin (dim ()) ≃ Fin qA) {W W' : Word Unit} (h : W = W')
    (x : Word.Index dim W) : (treeNum e W' (eqIdx dim h x) : ℕ) = treeNum e W x := by
  subst h
  rfl

/-- **The carried coordinates keep the row-major numbers.** -/
theorem treeNum_canonIdx {qA : ℕ} (e : Fin (dim ()) ≃ Fin qA) (W : Word Unit) {m : ℕ} (h : wlen W = m)
    (x : Word.Index dim W) :
    (treeNum e (canonL (List.replicate m ())) (canonIdx dim W h x) : ℕ) = treeNum e W x := by
  rw [canonIdx, Equiv.trans_apply, treeNum_eqIdx_apply, treeNum_canonDE]

/-- The canonical identification of indices keeps their numbering. -/
theorem treeNum_canonIdx_symm {qA : ℕ} (e : Fin (dim ()) ≃ Fin qA) (W : Word Unit) {m : ℕ} (h : wlen W = m)
    (x : Word.Index dim (canonL (List.replicate m ()))) :
    (treeNum e W ((canonIdx dim W h).symm x) : ℕ) = treeNum e (canonL (List.replicate m ())) x := by
  rw [← treeNum_canonIdx e W h, Equiv.apply_symm_apply]

variable (dim) in
/-- **A map carried to the right-nested powers** on the numbers of letters of its words. -/
def canonMat {X Y : Word Unit} {n m : ℕ} (hX : wlen X = n) (hY : wlen Y = m)
    (A : Matrix (Word.Index dim Y) (Word.Index dim X) ℂ) :
    Matrix (Word.Index dim (canonL (List.replicate m ()))) (Word.Index dim (canonL (List.replicate n ()))) ℂ :=
  ofEquiv (canonIdx dim Y hY) * A * ofEquiv (canonIdx dim X hX).symm

variable (dim) in
/-- **A state carried to the right-nested power** on the number of letters of its word. -/
def canonCol {Y : Word Unit} {m : ℕ} (hY : wlen Y = m) (v : Matrix (Word.Index dim Y) (Word.Index dim .empty) ℂ) :
    Matrix (Word.Index dim (canonL (List.replicate m ()))) (Word.Index dim .empty) ℂ :=
  ofEquiv (canonIdx dim Y hY) * v

/-- Moving a matrix to canonical words keeps its numbered matrix. -/
theorem matE_canonMat {qA : ℕ} (e : Fin (dim ()) ≃ Fin qA) {X Y : Word Unit} {n m : ℕ} (hX : wlen X = n)
    (hY : wlen Y = m) (A : Matrix (Word.Index dim Y) (Word.Index dim X) ℂ) :
    matE (treeNum e (canonL (List.replicate m ()))) (treeNum e (canonL (List.replicate n ())))
      (canonMat dim hX hY A) = matE (treeNum e Y) (treeNum e X) A := by
  rw [canonMat, matE_mul_ofEquiv _ _ _ (treeNum e X) _ (treeNum_canonIdx_symm e X hX),
    matE_ofEquiv_mul _ (treeNum e Y) _ _ _ (treeNum_canonIdx e Y hY)]

/-- Moving a column to a canonical word keeps its numbered matrix. -/
theorem matE_canonCol {qA : ℕ} (e : Fin (dim ()) ≃ Fin qA) {Y : Word Unit} {m : ℕ} (hY : wlen Y = m)
    (v : Matrix (Word.Index dim Y) (Word.Index dim .empty) ℂ) :
    matE (treeNum e (canonL (List.replicate m ()))) finOneEquiv.symm (canonCol dim hY v) =
      matE (treeNum e Y) finOneEquiv.symm v :=
  matE_ofEquiv_mul _ (treeNum e Y) _ _ _ (treeNum_canonIdx e Y hY)

/-- The coordinates of equal words read a generated map. -/
theorem ofEquiv_eqIdx_mem (F : Alphabet Unit) {W W' : Word Unit} (h : W = W') :
    ofEquiv (eqIdx F.dim h) ∈ F.homSpan W W' := by
  subst h
  rw [show eqIdx F.dim (rfl : W = W) = Equiv.refl _ from rfl, ofEquiv_refl]
  exact F.one_mem W

/-- **The carried coordinates read a generated map** of every alphabet. -/
theorem canonIdx_mem (F : Alphabet Unit) (W : Word Unit) {m : ℕ} (h : wlen W = m) :
    ofEquiv (canonIdx F.dim W h) ∈ F.homSpan W (canonL (List.replicate m ())) := by
  rw [canonIdx, ← ofEquiv_trans, ← read'_canonD]
  exact F.comp_mem (F.read_mem _) (ofEquiv_eqIdx_mem F _)

/-- Moving a column to a canonical word keeps it in the span of the alphabet. -/
theorem canonCol_mem (F : Alphabet Unit) {Y : Word Unit} {m : ℕ} (hY : wlen Y = m)
    {v : Matrix (Word.Index F.dim Y) (Word.Index F.dim .empty) ℂ} (hv : v ∈ F.homSpan .empty Y) :
    canonCol F.dim hY v ∈ F.homSpan .empty _ :=
  F.comp_mem hv (canonIdx_mem F Y hY)

/-- The coordinates of equal words read a represented map. -/
theorem ofEquiv_eqIdx_libRep {n : ℕ} {Lib : OrderedTensorLibrary (Fin n) ℂ} {W W' : Word Unit}
    (h : W = W') : LibRep Lib (X := W) (Y := W') (ofEquiv (eqIdx (scalarAlphabet n).dim h)) := by
  subst h
  rw [show eqIdx (scalarAlphabet n).dim (rfl : W = W) = Equiv.refl _ from rfl, ofEquiv_refl]
  exact LibRep.one W

/-- **A represented state carried to the right-nested power is represented.** -/
theorem canonCol_libRep {n : ℕ} {Lib : OrderedTensorLibrary (Fin n) ℂ} {Y : Word Unit} {m : ℕ}
    (hY : wlen Y = m) {v : Word.Mat (scalarAlphabet n).dim .empty Y} (hv : LibRep Lib (X := .empty) (Y := Y) v) :
    LibRep Lib (X := .empty) (Y := canonL (List.replicate m ())) (canonCol (scalarAlphabet n).dim hY v) := by
  rw [canonCol, canonIdx, ← ofEquiv_trans, ← read'_canonD, Matrix.mul_assoc]
  exact (hv.comp (canonD_libRep Y)).comp (ofEquiv_eqIdx_libRep _)

end Canon

/-! ### Natural and generated rows through their leaves -/

section Rows

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M)

/-- **A natural map carried to the right-nested powers is natural** for the aggregate detector of an ordinary lift:
the carried coordinates read generated maps of the code alphabet, which the aggregate probe passes. -/
theorem canonMat_natural {X Y : Word Unit} {n m : ℕ} (hX : wlen X = n) (hY : wlen Y = m)
    {B : (⟨X⟩ : BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩} (hB : (liftAggDetector L hdiag scale frt).Natural B) :
    (liftAggDetector L hdiag scale frt).Natural
      (ofSflat (X := ⟨canonL (List.replicate n ())⟩) (Y := ⟨canonL (List.replicate m ())⟩)
        (canonMat (scalarAlphabet L.order).dim hX hY (sflat B))) := by
  rw [liftAggDetector_natural_iff] at hB ⊢
  rw [sflat_ofSflat]
  have h1 := pinch_hgen L hdiag scale frt
    (canonIdx_mem (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))) Y hY)
  have h2 := pinch_hgen L hdiag scale frt
    ((codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))).adjoint_mem
      (canonIdx_mem (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))) X hX))
  rw [canonMat, ← ofEquiv_adj]
  exact h2.comp (hB.comp h1)

/-- **The ket-bra of a row through its leaf is natural and generated** (for Theorem 43.9): for a natural map `B`
between right-nested powers, a represented state `u` of its source generated in the alphabet of the frame and a
generated state `w` of its target with `t (B u) = s w`, `s ≠ 0`, every multiple of `w u^†` is natural for the
aggregate detector and generated in the alphabet of the frame. -/
theorem ketBra_natural_mem (r₀ : ℕ) (c₀ : ℂ) {n m : ℕ}
    {B : Word.Mat (scalarAlphabet L.order).dim (canonL (List.replicate n ())) (canonL (List.replicate m ()))}
    (hB : (liftAggDetector L hdiag scale frt).Natural
      (ofSflat (X := ⟨canonL (List.replicate n ())⟩) (Y := ⟨canonL (List.replicate m ())⟩) B))
    {u : Word.Mat (scalarAlphabet L.order).dim .empty (canonL (List.replicate n ()))}
    (hu : LibRep (classLibrary L) (X := .empty) (Y := canonL (List.replicate n ())) u)
    (hum : u ∈ (frameAlph L hdiag frt r₀ c₀).homSpan .empty (canonL (List.replicate n ())))
    {w : Word.Mat (scalarAlphabet L.order).dim .empty (canonL (List.replicate m ()))}
    (hwm : w ∈ (frameAlph L hdiag frt r₀ c₀).homSpan .empty (canonL (List.replicate m ())))
    {s t : ℂ} (hs : s ≠ 0) (hw : t • (B * u) = s • w) (a : ℂ) :
    (liftAggDetector L hdiag scale frt).Natural
        (ofSflat (X := ⟨canonL (List.replicate n ())⟩) (Y := ⟨canonL (List.replicate m ())⟩) (a • (w * uᴴ))) ∧
      a • (w * uᴴ) ∈ (frameAlph L hdiag frt r₀ c₀).homSpan _ _ := by
  refine ⟨?_, Submodule.smul_mem _ a ((frameAlph L hdiag frt r₀ c₀).comp_mem
    ((frameAlph L hdiag frt r₀ c₀).adjoint_mem hum) hwm)⟩
  have hw' : w = (s⁻¹ * t) • (B * u) := by
    rw [mul_smul, hw, smul_smul, inv_mul_cancel₀ hs, one_smul]
  rw [liftAggDetector_natural_iff] at hB ⊢
  rw [sflat_ofSflat] at hB ⊢
  rw [hw', Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  exact (ProjPasses.comp (libRep_ketBra_pinchPasses L hdiag scale frt hu) hB).smul' _

/-- The value of a leaf expression does not depend on the specified maps of the alphabet. -/
theorem eval_frameAlph (r₀ : ℕ) (c₀ : ℂ) {pw : ℕ → Word Unit}
    (pv : ∀ k, Word.Mat (scalarAlphabet L.order).dim .empty (pw k))
    (cup : Word.Mat (scalarAlphabet L.order).dim .empty (.tensor (.letter ()) (.letter ()))) :
    ∀ e : LeafExpr, @LeafExpr.eval pw (frameAlph L hdiag frt r₀ c₀) pv cup e =
      @LeafExpr.eval pw (scalarAlphabet L.order) pv cup e
  | .unit => rfl
  | .pal _ => rfl
  | .join a b => by
    simp only [LeafExpr.eval]
    rw [eval_frameAlph r₀ c₀ pv cup a, eval_frameAlph r₀ c₀ pv cup b]
    rfl
  | .bend a => by
    simp only [LeafExpr.eval]
    rw [eval_frameAlph r₀ c₀ pv cup a]
    rfl
  | .smul _ a => by
    simp only [LeafExpr.eval]
    rw [eval_frameAlph r₀ c₀ pv cup a]
    rfl

end Rows

/-! ### The rows as leaf expressions -/

section RowExpr

variable {c : SheetCode} {Lv : List ℝ} {J : FM} {pw : ℕ → Word Unit}

/-- **The value of a row is a multiple of the literal value of a leaf expression on as many
letters** (for Theorem 43.9): the unit for the empty row, the join and the bend of the expressions
of the leaves, the palette leaf of a
palette row and of the row of the self-pairing of `X`. -/
theorem exists_rowExprAt (T : OrdLitTableAt pf c Lv) (hTJ : T.J = J) (hpwl : ∀ k < npAt pf c + 1, wlen (pw k) = leafLenAt pf c k)
    (hleaf : ∀ b < T.nl, ∃ (e : LeafExpr) (μ : ℂ), μ ≠ 0 ∧ T.len b = wlen (e.word pw) ∧
      leafValAt pf c Lv (T.len b) (T.lit b) = μ • ordLeafValAt pf c Lv J pw e)
    {ρ : ORow} (hρ : ρ ∈ oRowsAt pf c T.nl) :
    ∃ (e : LeafExpr) (μ : ℂ), μ ≠ 0 ∧ rowLen T.len ρ = wlen (e.word pw) ∧
      rowValAt pf c Lv T.J T.len (fun a => leafValAt pf c Lv (T.len a) (T.lit a)) ρ = μ • ordLeafValAt pf c Lv J pw e := by
  cases ρ with
  | empty => exact ⟨.unit, 1, one_ne_zero, rfl, by show fid 1 = (1 : ℂ) • fid 1; rw [one_smul]⟩
  | join a b =>
    obtain ⟨ha, hb⟩ := mem_oRows_joinAt pf hρ
    obtain ⟨ea, μa, hμa, hla, hva⟩ := hleaf a ha
    obtain ⟨eb, μb, hμb, hlb, hvb⟩ := hleaf b hb
    refine ⟨.join ea eb, μa * μb, mul_ne_zero hμa hμb, ?_, ?_⟩
    · show T.len a + T.len b = wlen (ea.word pw) + wlen (eb.word pw)
      rw [hla, hlb]
    · simp only [rowValAt, ordLeafValAt]
      rw [hva, hvb, hla, hlb, fkron_smul_left, fkron_smul_right, smul_smul]
  | bend a =>
    obtain ⟨ea, μa, hμa, hla, hva⟩ := hleaf a (mem_oRows_bendAt pf hρ)
    refine ⟨.bend ea, μa, hμa, ?_, ?_⟩
    · show T.len a + 2 = 1 + wlen (ea.word pw) + 1
      rw [hla]
      omega
    · simp only [rowValAt, ordLeafValAt]
      rw [hva, hla, fkron_smul_right, fkron_smul_left, fmul_smul_left]
  | pal k =>
    have hk := mem_oRows_palAt pf hρ
    refine ⟨.pal k, 1, one_ne_zero, ?_, ?_⟩
    · show (encCodes 0 (palSorts k)).length = wlen (pw k)
      rw [hpwl k (Nat.lt_succ_of_lt hk), leafLen_ltAt pf hk]
    · show encValAt pf c Lv T.J k = (1 : ℂ) • leafPrimAt pf c Lv J k
      rw [one_smul, leafPrim_ltAt pf hk, hTJ]
  | capX =>
    refine ⟨.pal (npAt pf c), 1, one_ne_zero, ?_, ?_⟩
    · show 4 = wlen (pw (npAt pf c))
      rw [hpwl (npAt pf c) (Nat.lt_succ_self _), leafLen_npAt]
    · show capXRow (qOfAt pf c) (palValAt pf c Lv 12) (encValAt pf c Lv T.J 14) = (1 : ℂ) • leafPrimAt pf c Lv J (npAt pf c)
      rw [one_smul, leafPrim_npAt, hTJ]

end RowExpr

/-! ### The row matrices -/

section RowMat

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M) {c : SheetCode} {Lv : List ℝ} {J : FM} {pw : ℕ → Word Unit}
  {pv : ∀ k, Word.Mat (scalarAlphabet L.order).dim .empty (pw k)}
  {cup : Word.Mat (scalarAlphabet L.order).dim .empty (.tensor (.letter ()) (.letter ()))}
  (ev : Fin ((scalarAlphabet L.order).dim ()) ≃ Fin (qOfAt pf c))

/-- **The matrix of a row of the ordinary table through the value of its leaf** (for Theorem 43.9): for a literal
table whose leaves are multiples of the literal values of leaf expressions and whose coefficients are multiples of
flat matrices of natural maps, with represented palette states and cup generated in the alphabet of the frame, every
row has a matrix between the right-nested powers on the numbers of letters of its leaf and of the row, natural for the
aggregate detector, generated in the alphabet of the frame, whose flat matrix is the coefficient of the row through
the value of its leaf (`ketBra_natural_mem`). -/
theorem exists_rowMatAt (r₀ : ℕ) (c₀ : ℂ)
    (hpvl : ∀ k, matE (treeNum ev (pw k)) finOneEquiv.symm (pv k) = leafPrimAt pf c Lv J k)
    (hcupl : matE (treeNum ev (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12)
    (hpv : ∀ k, LibRep (classLibrary L) (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep (classLibrary L) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup)
    (hpal : ∀ k, pv k ∈ (frameAlph L hdiag frt r₀ c₀).homSpan .empty (pw k))
    (hcupm : cup ∈ (frameAlph L hdiag frt r₀ c₀).homSpan .empty (.tensor (.letter ()) (.letter ())))
    (hpwl : ∀ k < npAt pf c + 1, wlen (pw k) = leafLenAt pf c k)
    (T : OrdLitTableAt pf c Lv) (hTJ : T.J = J)
    (hleaf : ∀ b < T.nl, ∃ (e : LeafExpr) (μ : ℂ), μ ≠ 0 ∧ T.len b = wlen (e.word pw) ∧
      leafValAt pf c Lv (T.len b) (T.lit b) = μ • ordLeafValAt pf c Lv J pw e)
    (hrowB : ∀ ρ ∈ oRowsAt pf c T.nl, ∃ (X Y : Word Unit) (B : (⟨X⟩ : BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩) (μ : ℂ),
      wlen X = T.len (T.leaf ρ) ∧ wlen Y = rowLen T.len ρ ∧ (liftAggDetector L hdiag scale frt).Natural B ∧
        T.coef ρ = μ • matE (treeNum ev Y) (treeNum ev X) (sflat B))
    {ρ : ORow} (hρ : ρ ∈ oRowsAt pf c T.nl) :
    ∃ Mρ : Word.Mat (scalarAlphabet L.order).dim (canonL (List.replicate (T.len (T.leaf ρ)) ()))
        (canonL (List.replicate (rowLen T.len ρ) ())),
      (liftAggDetector L hdiag scale frt).Natural
        (ofSflat (X := ⟨canonL (List.replicate (T.len (T.leaf ρ)) ())⟩)
          (Y := ⟨canonL (List.replicate (rowLen T.len ρ) ())⟩) Mρ) ∧
      Mρ ∈ (frameAlph L hdiag frt r₀ c₀).homSpan _ _ ∧
      matE (treeNum ev (canonL (List.replicate (rowLen T.len ρ) ())))
        (treeNum ev (canonL (List.replicate (T.len (T.leaf ρ)) ()))) Mρ = T.ketBra.coef ρ := by
  obtain ⟨X, Y, B, μ, hX, hY, hB, hC⟩ := hrowB ρ hρ
  obtain ⟨eb, μb, hμb, hlb, hvb⟩ := hleaf _ (T.leaf_lt ρ hρ)
  obtain ⟨eρ, μρ, hμρ, hlρ, hvρ⟩ := exists_rowExprAt pf T hTJ hpwl hleaf hρ
  have hu : LibRep (classLibrary L) (X := .empty) (Y := canonL (List.replicate (T.len (T.leaf ρ)) ()))
      (canonCol (scalarAlphabet L.order).dim hlb.symm (eb.eval pw pv cup)) :=
    canonCol_libRep hlb.symm (LeafExpr.eval_libRep hpv hcup eb)
  have hum : canonCol (scalarAlphabet L.order).dim hlb.symm (eb.eval pw pv cup) ∈
      (frameAlph L hdiag frt r₀ c₀).homSpan .empty (canonL (List.replicate (T.len (T.leaf ρ)) ())) := by
    have h := canonCol_mem (frameAlph L hdiag frt r₀ c₀) hlb.symm (LeafExpr.eval_mem hpal hcupm eb)
    rwa [eval_frameAlph L hdiag frt r₀ c₀ pv cup eb] at h
  have hwm : canonCol (scalarAlphabet L.order).dim hlρ.symm (eρ.eval pw pv cup) ∈
      (frameAlph L hdiag frt r₀ c₀).homSpan .empty (canonL (List.replicate (rowLen T.len ρ) ())) := by
    have h := canonCol_mem (frameAlph L hdiag frt r₀ c₀) hlρ.symm (LeafExpr.eval_mem hpal hcupm eρ)
    rwa [eval_frameAlph L hdiag frt r₀ c₀ pv cup eρ] at h
  have huv : matE (treeNum ev (canonL (List.replicate (T.len (T.leaf ρ)) ()))) finOneEquiv.symm
      (canonCol (scalarAlphabet L.order).dim hlb.symm (eb.eval pw pv cup)) = ordLeafValAt pf c Lv J pw eb :=
    (matE_canonCol ev hlb.symm _).trans (matE_leafEvalAt pf c Lv J pw ev hpvl hcupl eb)
  have hwv : matE (treeNum ev (canonL (List.replicate (rowLen T.len ρ) ()))) finOneEquiv.symm
      (canonCol (scalarAlphabet L.order).dim hlρ.symm (eρ.eval pw pv cup)) = ordLeafValAt pf c Lv J pw eρ :=
    (matE_canonCol ev hlρ.symm _).trans (matE_leafEvalAt pf c Lv J pw ev hpvl hcupl eρ)
  have hBv := matE_canonMat ev hX hY (sflat B)
  have hR : qOfAt pf c ^ wlen (canonL (List.replicate (rowLen T.len ρ) ())) = qOfAt pf c ^ rowLen T.len ρ := by
    rw [wlen_canonL, List.length_replicate]
  have hN : qOfAt pf c ^ wlen (canonL (List.replicate (T.len (T.leaf ρ)) ())) = qOfAt pf c ^ T.len (T.leaf ρ) := by
    rw [wlen_canonL, List.length_replicate]
  have hrel : (μ * μb) • (canonMat (scalarAlphabet L.order).dim hX hY (sflat B) *
      canonCol (scalarAlphabet L.order).dim hlb.symm (eb.eval pw pv cup)) =
      μρ • canonCol (scalarAlphabet L.order).dim hlρ.symm (eρ.eval pw pv cup) := by
    apply matE_injective (treeNum ev (canonL (List.replicate (rowLen T.len ρ) ()))) finOneEquiv.symm
    rw [matE_smul, matE_smul, matE_mul _ (treeNum ev (canonL (List.replicate (T.len (T.leaf ρ)) ()))) _, hBv, huv,
      hwv, ← hvρ, T.row_eq ρ hρ, hC, hvb, fmul_smul_left, fmul_smul_right, smul_smul, fmul_eq_of_sizes _ _ hR hN]
  obtain ⟨hnat, hmem⟩ := ketBra_natural_mem L hdiag scale frt r₀ c₀ (canonMat_natural L hdiag scale frt hX hY hB)
    hu hum hwm hμρ hrel ((leafGramAt pf T (T.leaf ρ))⁻¹ * μρ * star μb)
  refine ⟨_, hnat, hmem, ?_⟩
  rw [ketBra_coefAt, ketBraCoefAt, matE_smul, matE_mul _ finOneEquiv.symm _, matE_conjTranspose, hwv, huv, hvρ, hvb,
    fadj_smul, fmul_smul_left, fmul_smul_right, smul_smul, smul_smul, hR, hN]

/-- `exists_rowMatAt` at the period of the procedure. -/
theorem exists_rowMat {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K} (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M) {c : SheetCode} {Lv : List ℝ} {J : FM} {pw : ℕ → Word Unit} {pv : ∀ k, Word.Mat (scalarAlphabet L.order).dim .empty (pw k)} {cup : Word.Mat (scalarAlphabet L.order).dim .empty (.tensor (.letter ()) (.letter ()))} (ev : Fin ((scalarAlphabet L.order).dim ()) ≃ Fin (qOf c)) (r₀ : ℕ) (c₀ : ℂ)
    (hpvl : ∀ k, matE (treeNum ev (pw k)) finOneEquiv.symm (pv k) = leafPrim c Lv J k)
    (hcupl : matE (treeNum ev (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palVal c Lv 12)
    (hpv : ∀ k, LibRep (classLibrary L) (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep (classLibrary L) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup)
    (hpal : ∀ k, pv k ∈ (frameAlph L hdiag frt r₀ c₀).homSpan .empty (pw k))
    (hcupm : cup ∈ (frameAlph L hdiag frt r₀ c₀).homSpan .empty (.tensor (.letter ()) (.letter ())))
    (hpwl : ∀ k < np c + 1, wlen (pw k) = leafLen c k)
    (T : OrdLitTable c Lv) (hTJ : T.J = J)
    (hleaf : ∀ b < T.nl, ∃ (e : LeafExpr) (μ : ℂ), μ ≠ 0 ∧ T.len b = wlen (e.word pw) ∧
      leafVal c Lv (T.len b) (T.lit b) = μ • ordLeafVal c Lv J pw e)
    (hrowB : ∀ ρ ∈ oRows c T.nl, ∃ (X Y : Word Unit) (B : (⟨X⟩ : BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩) (μ : ℂ),
      wlen X = T.len (T.leaf ρ) ∧ wlen Y = rowLen T.len ρ ∧ (liftAggDetector L hdiag scale frt).Natural B ∧
        T.coef ρ = μ • matE (treeNum ev Y) (treeNum ev X) (sflat B))
    {ρ : ORow} (hρ : ρ ∈ oRows c T.nl) :
    ∃ Mρ : Word.Mat (scalarAlphabet L.order).dim (canonL (List.replicate (T.len (T.leaf ρ)) ()))
        (canonL (List.replicate (rowLen T.len ρ) ())),
      (liftAggDetector L hdiag scale frt).Natural
        (ofSflat (X := ⟨canonL (List.replicate (T.len (T.leaf ρ)) ())⟩)
          (Y := ⟨canonL (List.replicate (rowLen T.len ρ) ())⟩) Mρ) ∧
      Mρ ∈ (frameAlph L hdiag frt r₀ c₀).homSpan _ _ ∧
      matE (treeNum ev (canonL (List.replicate (rowLen T.len ρ) ())))
        (treeNum ev (canonL (List.replicate (T.len (T.leaf ρ)) ()))) Mρ = T.ketBra.coef ρ :=
  exists_rowMatAt codePeriod (q := q) (K := K) (ι := ι) (M := M) (L := L) (hdiag := hdiag) (scale := scale) (frt := frt) (c := c) (Lv := Lv) (J := J) (pw := pw) (pv := pv) (cup := cup) (ev := ev) (r₀ := r₀) (c₀ := c₀) (hpvl := hpvl) (hcupl := hcupl) (hpv := hpv) (hcup := hcup) (hpal := hpal) (hcupm := hcupm) (hpwl := hpwl) (T := T) (hTJ := hTJ) (hleaf := hleaf) (hrowB := hrowB) (ρ := ρ) (hρ := hρ)

end RowMat

/-! ### The palette matrices -/

section PaletteMats

open SymPlGH.Decision.Diagram SymPlGH.Decision.Branch

variable {qb : ℕ} {D : Fin qb → Fin qb → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {Lv : List ℝ}
  (hL : List.Forall₂ Describes c.vars Lv) (hr : c.rows = qb) (hc : c.cols = qb)
  (he : ∀ x y : Fin qb, NumC.Good (envOf Lv) (c.entry x y) ∧ D x y = NumC.val (envOf Lv) (c.entry x y))
  (hdiag : ∀ a, Lf.core a a = 1) [NeZero (nCls c)] {Q : ℕ} {Kf : Type} [Field Kf] {ι : Kf →+* ℂ}
  {Mq : Matrix (Fin Q) (Fin Q) Kf} (Lr : OrdinaryLift fun x y => ι (Mq x y)) (hdiagr : ∀ a, Lr.core a a = 1)
  (scale : Lr.scale = 1) (frt : OrdinaryFRT Mq) (dq : Fin Q ≃ (Fin (ordDegAt pf c) → Fin qb))
  (dc : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin Lf.order))
  (hcls : ∀ x, dc (Lr.rowClass x) = fun t => Lf.rowClass (dq x t))
  (hph : ∀ x, Lr.rowPhase x = ∏ t, Lf.rowPhase (dq x t) ^ ordExpAt pf c t)
  (hcore : ∀ a b, Lr.core a b = ∏ t, Lf.core (dc a t) (dc b t) ^ ordExpAt pf c t)

/-- The cup of the class letter, carried off the right unit, is the class cup. -/
theorem unitR_clsLeg2 (n : ℕ) (M : Matrix (Fin n × Fin n) Unit ℂ) :
    (scalarAlphabet n).read' (.tensor (.id (.letter ())) (.unitR (.letter ()))) * clsLeg2 M = M := by
  show ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n) Unit)) * clsLeg2 M = M
  rw [clsLeg2_eq, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, unitRInv, ofEquiv_trans,
    Equiv.symm_trans_self, ofEquiv_refl, Matrix.one_kronecker_one, Matrix.one_mul]

include hdiag hdiagr hcls hph hcore in
/-- **The palette cup of `A` is the class cup** (the palette entry `12`, the identity of `A` bent, carried to the
right unit). -/
theorem palSlotEnc_twelveAt (T : TriangleData Lr.order) (φ : Fin Lr.order → ℂ) :
    palSlotEncAt pf Lf hL hr hc he Lr dc T φ 12 = clsLeg2 (clsCup Lr.order) := by
  rw [palSlotEnc_eq_hostOfAt pf Lf hL hr hc he hdiag Lr dq dc hcls hph hcore T φ 12]
  show chart T φ (.tensor (.letter false) (.tensor (.letter false) .empty)) *
      (show Word.Mat (cdim Lr.order) (classWord .empty)
        (classWord (.tensor (.letter false) (.tensor (.letter false) .empty))) from
        palClassState (PalData.ofLift Lr _) (.id false) false) * (chart T φ .empty)ᴴ = _
  rw [palClassState_id_false _ hdiagr]
  simp only [chart, Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

variable {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lr.period) (hW₀ : ∃ a, liftMoment Lr a r₀ ≠ 0)
  (e : Fin ((scalarAlphabet Lr.order).dim ()) ≃ Fin (qOfAt pf c))
  (hE : ∀ y, (e (tupleClassEquiv Lf hL hr hc he Lr dc y) : ℕ) = ColNum.num y)

include hdiag hcls hph hcore hE in
/-- **The cup of `A` as a natural generated matrix** (for Theorem 43.9): the structural cup `Δ η`, natural for the
aggregate detector (it is generated by the code alphabet), generated in the alphabet of the frame, whose flat matrix
is the literal palette entry `12` (`palSlotEnc_twelve`). -/
theorem exists_cupMatAt :
    ∃ Mc : Word.Mat (scalarAlphabet Lr.order).dim (canonL (List.replicate 0 ())) (canonL (List.replicate 2 ())),
      (liftAggDetector Lr hdiagr scale frt).Natural
        (ofSflat (X := ⟨canonL (List.replicate 0 ())⟩) (Y := ⟨canonL (List.replicate 2 ())⟩) Mc) ∧
      Mc ∈ (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).homSpan _ _ ∧
      matE (treeNum e (canonL (List.replicate 2 ()))) (treeNum e (canonL (List.replicate 0 ()))) Mc =
        palValAt pf c Lv 12 := by
  let Mc : Word.Mat (scalarAlphabet Lr.order).dim (canonL (List.replicate 0 ())) (canonL (List.replicate 2 ())) :=
    SymPlGH.Evaluation.Frames.copyMatrix (Fin Lr.order) * unitMatrix (n := Lr.order)
  refine ⟨Mc, ?_, ?_, ?_⟩
  · rw [liftAggDetector_natural_iff, sflat_ofSflat]
    exact pinch_hgen Lr hdiagr scale frt ((codeAlphabet _ _).comp_mem
      (structural_le _ _ _ _ (unit_mem_s (triangleDataOfLift Lr hdiagr)))
      (structural_le _ _ _ _ (copy_mem_s (triangleDataOfLift Lr hdiagr))))
  · exact (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).comp_mem
      (structural_mem_frame Lr hdiagr frt r₀ _ (unit_mem_s _)) (structural_mem_frame Lr hdiagr frt r₀ _ (copy_mem_s _))
  · have hv := (matE_unitR_cup e (palSlotEncAt pf Lf hL hr hc he Lr dc (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀)
      12)).trans ((matE_palSlotEncAt pf Lf hL hr hc he Lr dc _ _ e hE 12).trans (encVal_twelveAt pf c Lv _))
    rw [palSlotEnc_twelveAt pf Lf hL hr hc he hdiag Lr hdiagr dq dc hcls hph hcore, unitR_clsLeg2, clsCup_eq] at hv
    refine Eq.trans (matE_congr_right _ _ finOneEquiv.symm _ fun x => ?_) hv
    exact (treeNum_empty e x).trans (Fin.val_eq_zero _).symm

/-- `exists_cupMatAt` at the period of the procedure. -/
theorem exists_cupMat {qb : ℕ} {D : Fin qb → Fin qb → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {Lv : List ℝ} (hL : List.Forall₂ Describes c.vars Lv) (hr : c.rows = qb) (hc : c.cols = qb) (he : ∀ x y : Fin qb, NumC.Good (envOf Lv) (c.entry x y) ∧ D x y = NumC.val (envOf Lv) (c.entry x y)) (hdiag : ∀ a, Lf.core a a = 1) [NeZero (nCls c)] {Q : ℕ} {Kf : Type} [Field Kf] {ι : Kf →+* ℂ} {Mq : Matrix (Fin Q) (Fin Q) Kf} (Lr : OrdinaryLift fun x y => ι (Mq x y)) (hdiagr : ∀ a, Lr.core a a = 1) (scale : Lr.scale = 1) (frt : OrdinaryFRT Mq) (dq : Fin Q ≃ (Fin (ordDeg c) → Fin qb)) (dc : Fin Lr.order ≃ (Fin (ordDeg c) → Fin Lf.order)) (hcls : ∀ x, dc (Lr.rowClass x) = fun t => Lf.rowClass (dq x t)) (hph : ∀ x, Lr.rowPhase x = ∏ t, Lf.rowPhase (dq x t) ^ ordExp c t) (hcore : ∀ a b, Lr.core a b = ∏ t, Lf.core (dc a t) (dc b t) ^ ordExp c t) {r₀ : ℕ} (e : Fin ((scalarAlphabet Lr.order).dim ()) ≃ Fin (qOf c)) (hE : ∀ y, (e (tupleClassEquiv Lf hL hr hc he Lr dc y) : ℕ) = ColNum.num y) :
    ∃ Mc : Word.Mat (scalarAlphabet Lr.order).dim (canonL (List.replicate 0 ())) (canonL (List.replicate 2 ())),
      (liftAggDetector Lr hdiagr scale frt).Natural
        (ofSflat (X := ⟨canonL (List.replicate 0 ())⟩) (Y := ⟨canonL (List.replicate 2 ())⟩) Mc) ∧
      Mc ∈ (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).homSpan _ _ ∧
      matE (treeNum e (canonL (List.replicate 2 ()))) (treeNum e (canonL (List.replicate 0 ()))) Mc =
        palVal c Lv 12 :=
  exists_cupMatAt codePeriod (qb := qb) (D := D) (Lf := Lf) (c := c) (Lv := Lv) (hL := hL) (hr := hr) (hc := hc) (he := he) (hdiag := hdiag) (Q := Q) (Kf := Kf) (ι := ι) (Mq := Mq) (Lr := Lr) (hdiagr := hdiagr) (scale := scale) (frt := frt) (dq := dq) (dc := dc) (hcls := hcls) (hph := hph) (hcore := hcore) (r₀ := r₀) (e := e) (hE := hE)

end PaletteMats

/-! ### The encoding of `X` as a flat matrix -/

section JMat

open SymPlGH.Decision.Diagram

variable {n : ℕ} (T : TriangleData n) (φ : Fin n → ℂ) {Col : Type} [Fintype Col] [DecidableEq Col] [ColNum Col]
  [Nonempty Col] (E : Col ≃ Fin n) (Γ : Col → ℂ) {q : ℕ} (hq : Fintype.card Col = q) (e : Fin n ≃ Fin q)
  (he : ∀ y, (e (E y) : ℕ) = ColNum.num y)

include hq he in
/-- **The encoding of `X` is the flat matrix of the presenting isometry divided by the gauge**, in the row-major
numbers of the classes (`legJ_letter_true`). -/
theorem oddEncJ_eq_matE :
    oddEncJ T φ E Γ = matE (treeNum (dim := cdim n) e (.tensor (.letter ()) (.letter ()))) e
      (oddIso T φ * Matrix.diagonal fun C => (Γ (E.symm C))⁻¹) := by
  subst hq
  refine Boxed.ext ((boxed_oddEncJ T φ E Γ).mono (by rw [← sq]; rfl) rfl) (boxed_matE _ _ _) fun i hi j hj => ?_
  rw [matE_apply _ _ _ _ _ hi hj, Matrix.mul_diagonal]
  obtain ⟨⟨h₁, h₂⟩, hh⟩ : ∃ h, (treeNum (dim := cdim n) e (.tensor (.letter ()) (.letter ()))).symm ⟨i, hi⟩ = h :=
    ⟨_, rfl⟩
  rw [hh]
  have hi' : i = (e h₂ : ℕ) + Fintype.card Col * e h₁ := by
    have h3 := congrArg Fin.val
      ((treeNum (dim := cdim n) e (.tensor (.letter ()) (.letter ()))).apply_symm_apply ⟨i, hi⟩)
    rw [hh, treeNum_tensor, treeNum_letter, treeNum_letter] at h3
    have h3' : (e h₂ : ℕ) + Fintype.card Col ^ wlen (Word.letter () : Word Unit) * (e h₁ : ℕ) = i := h3
    rw [← h3', show wlen (Word.letter () : Word Unit) = 1 from rfl, pow_one]
  set C := e.symm ⟨j, hj⟩ with hC
  have hj' : j = ColNum.num (E.symm C) := by
    rw [← he, Equiv.apply_symm_apply, hC, Equiv.apply_symm_apply]
  calc oddEncJ T φ E Γ i j = legJ (Fintype.card Col) (oddEncJ T φ E Γ) (.letter (sortL true))
        ((e h₂ : ℕ) + Fintype.card Col * e h₁) (ColNum.num (E.symm C)) := by
        rw [hi', ← hj']
        rfl
    _ = litEnc T φ E Γ true (h₁, h₂) (E.symm C) := legJ_letter_true T φ E Γ rfl e he h₁ h₂ (E.symm C)
    _ = oddIso T φ (h₁, h₂) C * (Γ (E.symm C))⁻¹ := by simp [litEnc, chart]

end JMat

/-! ### The projection onto the encoding of `X` -/

section ProjMat

open SymPlGH.Decision.Diagram SymPlGH.Decision.Branch

variable {qb : ℕ} {D : Fin qb → Fin qb → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {Lv : List ℝ}
  (hL : List.Forall₂ Describes c.vars Lv) (hr : c.rows = qb) (hc : c.cols = qb)
  (he : ∀ x y : Fin qb, NumC.Good (envOf Lv) (c.entry x y) ∧ D x y = NumC.val (envOf Lv) (c.entry x y))
  [NeZero (nCls c)] {Q : ℕ} {Kf : Type} [Field Kf] {ι : Kf →+* ℂ}
  {Mq : Matrix (Fin Q) (Fin Q) Kf} (Lr : OrdinaryLift fun x y => ι (Mq x y)) (hdiagr : ∀ a, Lr.core a a = 1)
  (scale : Lr.scale = 1) (frt : OrdinaryFRT Mq) (dc : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin Lf.order))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lr.period) (hW₀ : ∃ a, liftMoment Lr a r₀ ≠ 0)
  (e : Fin ((scalarAlphabet Lr.order).dim ()) ≃ Fin (qOfAt pf c))
  (hE : ∀ y, (e (tupleClassEquiv Lf hL hr hc he Lr dc y) : ℕ) = ColNum.num y)

include hr₀ hrh₀ hW₀ hE in
/-- **The projection onto the encoding of `X` as a natural generated matrix** (for Theorem 43.9): the Gram
`s^† s` of the split tilde `s`, natural for the aggregate detector (`splitTilde_pinchPasses` and its adjoint),
generated in the alphabet of the frame (the split is an extra of the frame), whose flat matrix is `J J^†` for the
encoding `J` of `X` in `A A` (`splitTilde_gram`, `oddEncJ_eq_matE`, the gauge unimodular). -/
theorem exists_projMatAt :
    ∃ Mp : Word.Mat (scalarAlphabet Lr.order).dim (canonL (List.replicate 2 ())) (canonL (List.replicate 2 ())),
      (liftAggDetector Lr hdiagr scale frt).Natural
        (ofSflat (X := ⟨canonL (List.replicate 2 ())⟩) (Y := ⟨canonL (List.replicate 2 ())⟩) Mp) ∧
      Mp ∈ (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).homSpan _ _ ∧
      matE (treeNum e (canonL (List.replicate 2 ()))) (treeNum e (canonL (List.replicate 2 ()))) Mp =
        fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c)
          (oddEncJ (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀) (tupleClassEquiv Lf hL hr hc he Lr dc)
            (repGauge Lf hr fun t : Fin (ordDegAt pf c) => ordExpAt pf c t))
          (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c)
            (oddEncJ (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀) (tupleClassEquiv Lf hL hr hc he Lr dc)
              (repGauge Lf hr fun t : Fin (ordDegAt pf c) => ordExpAt pf c t))) := by
  have hs := frameOddExtra_mem Lr hdiagr frt r₀ (probeRefNorm Lr r₀) OddExtra.split
  let Mp : Word.Mat (scalarAlphabet Lr.order).dim (canonL (List.replicate 2 ())) (canonL (List.replicate 2 ())) :=
    (splitTilde (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀))ᴴ *
      splitTilde (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀)
  refine ⟨Mp, ?_, ?_, ?_⟩
  · rw [liftAggDetector_natural_iff, sflat_ofSflat]
    have h1 := splitTilde_pinchPasses Lr hdiagr scale frt hr₀ hrh₀ (probeRefNorm_ne_zero Lr hW₀) hW₀
    have h2 := ProjPasses.adjoint (fun _ _ => fourCycle_unitary _) (pinch_orth (liftAtoms Lr frt)).hermitian
      (pinch_natE Lr hdiagr scale frt pair) (pinch_natE Lr hdiagr scale frt (.tensor pair (.letter ()))) h1
    exact h1.comp h2
  · exact (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).comp_mem hs
      ((frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).adjoint_mem hs)
  · have hq : Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)) = qOfAt pf c := by simp [qOfAt]
    have hD : (Matrix.diagonal fun C => (repGauge Lf hr (fun t : Fin (ordDegAt pf c) => ordExpAt pf c t)
        ((tupleClassEquiv Lf hL hr hc he Lr dc).symm C))⁻¹) *
        (Matrix.diagonal fun C => (repGauge Lf hr (fun t : Fin (ordDegAt pf c) => ordExpAt pf c t)
          ((tupleClassEquiv Lf hL hr hc he Lr dc).symm C))⁻¹)ᴴ = 1 := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext C
      rw [Pi.star_apply, star_inv₀, repGauge_star, inv_inv, inv_mul_cancel₀ (repGauge_ne_zero _ _ _ _)]
    have hw2 : qOfAt pf c * qOfAt pf c = qOfAt pf c ^ wlen (Word.tensor (.letter ()) (.letter ()) : Word Unit) := by
      rw [show wlen (Word.tensor (.letter ()) (.letter ()) : Word Unit) = 2 from rfl, sq]
    show matE _ _ ((splitTilde (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀))ᴴ *
      splitTilde (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀)) = _
    rw [splitTilde_gram _ (probeRefPhi_norm Lr hW₀), oddEncJ_eq_matE _ _ _ _ hq e hE, hw2, ← matE_conjTranspose,
      ← matE_mul, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (oddIso _ _), hD, Matrix.mul_one]
    rfl

/-- `exists_projMatAt` at the period of the procedure. -/
theorem exists_projMat {qb : ℕ} {D : Fin qb → Fin qb → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {Lv : List ℝ} (hL : List.Forall₂ Describes c.vars Lv) (hr : c.rows = qb) (hc : c.cols = qb) (he : ∀ x y : Fin qb, NumC.Good (envOf Lv) (c.entry x y) ∧ D x y = NumC.val (envOf Lv) (c.entry x y)) [NeZero (nCls c)] {Q : ℕ} {Kf : Type} [Field Kf] {ι : Kf →+* ℂ} {Mq : Matrix (Fin Q) (Fin Q) Kf} (Lr : OrdinaryLift fun x y => ι (Mq x y)) (hdiagr : ∀ a, Lr.core a a = 1) (scale : Lr.scale = 1) (frt : OrdinaryFRT Mq) (dc : Fin Lr.order ≃ (Fin (ordDeg c) → Fin Lf.order)) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lr.period) (hW₀ : ∃ a, liftMoment Lr a r₀ ≠ 0) (e : Fin ((scalarAlphabet Lr.order).dim ()) ≃ Fin (qOf c)) (hE : ∀ y, (e (tupleClassEquiv Lf hL hr hc he Lr dc y) : ℕ) = ColNum.num y) :
    ∃ Mp : Word.Mat (scalarAlphabet Lr.order).dim (canonL (List.replicate 2 ())) (canonL (List.replicate 2 ())),
      (liftAggDetector Lr hdiagr scale frt).Natural
        (ofSflat (X := ⟨canonL (List.replicate 2 ())⟩) (Y := ⟨canonL (List.replicate 2 ())⟩) Mp) ∧
      Mp ∈ (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).homSpan _ _ ∧
      matE (treeNum e (canonL (List.replicate 2 ()))) (treeNum e (canonL (List.replicate 2 ()))) Mp =
        fmul (qOf c * qOf c) (qOf c) (qOf c * qOf c)
          (oddEncJ (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀) (tupleClassEquiv Lf hL hr hc he Lr dc)
            (repGauge Lf hr fun t : Fin (ordDeg c) => ordExp c t))
          (fadj (qOf c * qOf c) (qOf c)
            (oddEncJ (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀) (tupleClassEquiv Lf hL hr hc he Lr dc)
              (repGauge Lf hr fun t : Fin (ordDeg c) => ordExp c t))) :=
  exists_projMatAt codePeriod (qb := qb) (D := D) (Lf := Lf) (c := c) (Lv := Lv) (hL := hL) (hr := hr) (hc := hc) (he := he) (Q := Q) (Kf := Kf) (ι := ι) (Mq := Mq) (Lr := Lr) (hdiagr := hdiagr) (scale := scale) (frt := frt) (dc := dc) (r₀ := r₀) (hr₀ := hr₀) (hrh₀ := hrh₀) (hW₀ := hW₀) (e := e) (hE := hE)

end ProjMat

end SymPlGH.Decision.Compile.Bal.OrdPal
