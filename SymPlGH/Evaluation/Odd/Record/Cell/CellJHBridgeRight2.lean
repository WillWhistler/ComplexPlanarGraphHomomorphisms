module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJHBridgeRight1
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The columns of the probes and the first output letter of `r_(J,C)` at the copied pin (Lemma 15.17)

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

/-! ### Generic identities for the readings at the copied pin -/

/-- The retraction of a split monomorphism composed with it is idempotent. -/
theorem retract_comp_idem {𝒞 : Type*} [Category 𝒞] {A B : 𝒞} (i : A ⟶ B) (r : B ⟶ A) (h : i ≫ r = 𝟙 A) :
    (r ≫ i) ≫ (r ≫ i) = r ≫ i := by
  rw [Category.assoc, ← Category.assoc i, h, Category.id_comp]

/-- A function of two arguments, expanded in each by an idempotent kernel, is fixed by the kernel in its first
argument. -/
theorem sum_fix_of_expand2 {ι : Type*} {_ : Fintype ι} (Pk : ι → ι → ℂ) (f : ι → ι → ℂ)
    (hP : ∀ a a'', ∑ w', Pk a w' * Pk w' a'' = Pk a a'')
    (hf : ∀ a b, f a b = ∑ a'', ∑ b'', Pk a a'' * Pk b b'' * f a'' b'') (w b : ι) :
    ∑ w', Pk w w' * f w' b = f w b := by
  have e1 : ∑ w', Pk w w' * f w' b = ∑ w', ∑ a'', ∑ b'', Pk w w' * (Pk w' a'' * Pk b b'' * f a'' b'') :=
    Finset.sum_congr rfl fun w' _ => by rw [hf w' b]; simp only [Finset.mul_sum]
  have e2 : ∑ w', ∑ a'', ∑ b'', Pk w w' * (Pk w' a'' * Pk b b'' * f a'' b'') =
      ∑ a'', ∑ b'', ∑ w', Pk w w' * (Pk w' a'' * Pk b b'' * f a'' b'') :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  have e3 : ∑ a'', ∑ b'', ∑ w', Pk w w' * (Pk w' a'' * Pk b b'' * f a'' b'') =
      ∑ a'', ∑ b'', Pk w a'' * Pk b b'' * f a'' b'' :=
    Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun b'' _ => by
      rw [← hP w a'', Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
  exact ((e1.trans e2).trans e3).trans (hf w b).symm

/-- A row function fixed by a kernel `P` is fixed by any kernel `Q` with `Q P = P`. -/
theorem sum_fix_of_left_absorb {ι : Type*} {_ : Fintype ι} (Pk Q : ι → ι → ℂ) (F : ι → ℂ)
    (hF : ∀ x, ∑ c, Pk x c * F c = F x) (hQ : ∀ a b, ∑ c, Q a c * Pk c b = Pk a b) (a : ι) :
    ∑ x, Q a x * F x = F a := by
  conv_lhs => arg 2; ext x; rw [← hF x, Finset.mul_sum]
  rw [Finset.sum_comm, ← hF a]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← hQ a c, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **A column fixed after the contraction by a nonzero scalar**: if `Φ v = c • G (pt v)` and `Φ` is fixed by the
kernel `A` read on the pairs, then `G` is fixed by `A`. -/
theorem sum_fix_of_contract {ι₁ ι : Type*} {_ : Fintype ι₁} {_ : Fintype ι} (A A' : ι → ι → ℂ)
    (hAA : ∀ z z', A z z' = A' z z') (Φ : ι₁ × ι₁ → ℂ)
    (G : ι → ℂ) (pt : ι₁ → ι₁ → ι) (hsum : ∀ g : ι → ℂ, ∑ z, g z = ∑ a, ∑ b, g (pt a b)) (c : ℂ) (hc : c ≠ 0)
    (hΦ : ∀ v, Φ v = c * G (pt v.1 v.2)) (b : ι₁ × ι₁)
    (hfix : ∑ b', A (pt b.1 b.2) (pt b'.1 b'.2) * Φ b' = Φ b) :
    ∑ z, A' (pt b.1 b.2) z * G z = G (pt b.1 b.2) := by
  apply mul_left_cancel₀ hc
  simp only [← hAA]
  rw [← hΦ b, ← hfix, Finset.mul_sum, hsum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by rw [hΦ]; ring

/-- **The row of a map fixed on its first output letter by an actual idempotent**, at a point: if `q ≫ (r ▷ Z) = q`
then the reading of `q` with the first letter of its row moved by `r` is the reading of `q`. -/
theorem ptRead_row_fix_of_comp_whiskerRight {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] (K : PtRead 𝒞)
    {X Z M : 𝒞} {r : X ⟶ X} {q : M ⟶ X ⊗ Z} (hZ : K.wire Z) (hr : K.act r) (hq : K.act q) (h : q ≫ (r ▷ Z) = q)
    (t : K.Pt) (c : K.ι X) (y' : K.ι Z) (m : K.ι M) :
    ∑ c', K.rd r (t, c) (t, c') * K.rd q (t, K.pt X Z c' y') (t, m) = K.rd q (t, K.pt X Z c y') (t, m) := by
  have hpr : K.act (r ▷ Z) := K.act_whiskerRight hZ hr
  have h1 := congrFun (congrFun (congrArg K.rd h) (t, K.pt X Z c y')) (t, m)
  rw [K.rd_comp hq hpr, K.rd_mul_row hpr] at h1
  rw [← h1, K.sum_tens X Z]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_eq_single y' (fun b _ hb => by
      rw [K.rd_whiskerRight hZ hr]
      simp [Ne.symm hb])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [K.rd_whiskerRight hZ hr]
  simp only [PtRead.tens_pt, ite_true, mul_one]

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
/-! ### The columns of the probes at the copied pin -/

/-- The probe range is idempotent. -/
theorem probeRange_idem : probeRange Y ≫ probeRange Y = probeRange Y :=
  retract_comp_idem (probeIncl Y) ((AWY).adjoint (probeIncl Y)) (probeIncl_iso Y)

set_option maxHeartbeats 450000 in
/-- **The column of the code at the copied pin on the first letter of a pair is in the range of the probes**, read at
the copied pin. -/
theorem jWordCodeCol_probe_fix (K : CellWordCode Y Y.jWord e mu u)
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) (y : K.codeR.H) (b w : Fine.wordTy (YB) ((CBaseY) (XW))) :
    ∑ w', (cellPtRead Y).rd (probeRange Y) (cellPairPt S, w) (cellPairPt S, w') *
        jWordCodeCol Y K y ((cellPtRead Y).pt (XW) (XW) w' b) =
      jWordCodeCol Y K y ((cellPtRead Y).pt (XW) (XW) w b) := by
  have hc : ∀ a b', jWordCodeCol Y K y ((cellPtRead Y).pt (XW) (XW) a b') =
      K.embR ((cellPinProdE Y hw).symm (cellPairPt S, (a, b'))) y := by
    intro a b'
    have h := jWord_prodE_coord Y hw (cellPairPt S) a b'
    exact congrArg (fun z => K.embR z y) ((Equiv.symm_apply_eq _).2 h.symm)
  have hidem : ∀ a a'', ∑ w', (cellPtRead Y).rd (probeRange Y) (cellPairPt S, a) (cellPairPt S, w') *
      (cellPtRead Y).rd (probeRange Y) (cellPairPt S, w') (cellPairPt S, a'') =
      (cellPtRead Y).rd (probeRange Y) (cellPairPt S, a) (cellPairPt S, a'') := by
    intro a a''
    rw [← (cellPtRead Y).rd_comp_pt (probeRange_actual Y) (probeRange_actual Y), probeRange_idem Y]
  have key := sum_fix_of_expand2 (fun a a'' => (cellPtRead Y).rd (probeRange Y) (cellPairPt S, a) (cellPairPt S, a''))
    (fun a b' => K.embR ((cellPinProdE Y hw).symm (cellPairPt S, (a, b'))) y) hidem
    (fun a b' => jWordCode_pin_expand Y K hw a b' y) w b
  exact ((Finset.sum_congr rfl fun w' _ => congrArg
    (HMul.hMul ((cellPtRead Y).rd (probeRange Y) (cellPairPt S, w) (cellPairPt S, w'))) (hc w' b)).trans key).trans
    (hc w b).symm

/-! ### The passage `r_(J,C)` read at the copied pin: the first output letter -/

/-- **The first output letter of `r_(J,C)` on the wire twins, read at the copied pin, is fixed by the range of the
probes.** -/
theorem probeConjPair3_row_fix (c : Fine.wordTy (YB) ((CBaseY) (XW))) (y' : Fine.wordTy (YB) ((CBaseY) (X2)))
    (m : Fine.wordTy (YB) ((CBaseY) ((X2) ⊗ (XW)))) :
    ∑ c', (cellPtRead Y).rd (probeRange Y) (cellPairPt S, c) (cellPairPt S, c') *
        (cellPtRead Y).rd (probeConjPair3 Y) (cellPairPt S, (cellPtRead Y).pt (XW) (X2) c' y') (cellPairPt S, m) =
      (cellPtRead Y).rd (probeConjPair3 Y) (cellPairPt S, (cellPtRead Y).pt (XW) (X2) c y') (cellPairPt S, m) :=
  ptRead_row_fix_of_comp_whiskerRight (X := XW) (Z := X2) (r := probeRange Y) (q := probeConjPair3 Y) (cellPtRead Y)
    (x2_wire Y)
    (probeRange_actual Y) (probeConjPair3_actual Y)
    (probeConjPair3_range Y) (cellPairPt S) c y' m

/-- **A row function fixed by the range of the probes is carried literally by the points returning to the copied
pin past the letter** (Lemma 15.16: one position at both ends of the letter). -/
theorem probe_row_pass_fix (F : Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ)
    (hF : ∀ x, ∑ c', (cellPtRead Y).rd (probeRange Y) (cellPairPt S, x) (cellPairPt S, c') * F c' = F x)
    (a : Fine.wordTy (YB) ((CBaseY) (XW))) :
    ∑ x, (cellPtRead Y).pass (WlY) (a, cellPairPt S) (cellPairPt S, x) * F x = F a := by
  have hb : ∀ x, (cellPtRead Y).pass (WlY) (a, cellPairPt S) (cellPairPt S, x) =
      (cellPtRead Y).passCut (XW) (cellPairPt S) (cellPairPt S) a x := by
    intro x
    have h := congrFun (congrFun ((cellPtRead Y).passCut_eq_passageBlock (cellPairPassMat_checkerboard Y (XW))
      (cellPairPt S) (cellPairPt S)) a) x
    exact h.symm
  exact (Finset.sum_congr rfl fun x _ => congrArg (· * F x) (hb x)).trans
    (sum_fix_of_left_absorb (fun x c => (cellPtRead Y).rd (probeRange Y) (cellPairPt S, x) (cellPairPt S, c))
      (fun a' x => (cellPtRead Y).passCut (XW) (cellPairPt S) (cellPairPt S) a' x) F hF
      (fun a' c => probeRange_cut_fix Y a' c) a)

/-! ### The bridge of the two passages at the copied pin -/

/-- **The passage `r_(J,C)` at the copied pin against the columns of the code is fixed by the projection of the code
on the passed pair** (`pairMidPass_jMul_fix` through `jMulPass_contract`). -/
theorem probePair3_cols_rhat_fix (K : CellWordCode Y Y.jWord e mu u)
    {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord}
    (hR : R ∈ (EActY).actual) (hRR : R ≫ R = R) (he : e.hom = R)
    (hJP : ((R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y)) ≫
      (Detectors.Alpha.aread (LObjY) probeLetters ◁ R) = (R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y))
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW)))
    (b a : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW)) (y₁ y₂ : K.codeR.H) :
    ∑ y', pairReadAll Y e (cellPairPt S, (cellPtRead Y).pt (XW) (XW) b.1 b.2) (cellPairPt S, y') *
      (∑ V, ∑ w₁, (cellPtRead Y).rd (probeConjPair3 Y) (cellPairPt S, (cellPtRead Y).pt (XW) (X2) a.1 y')
        (cellPairPt S, (cellPtRead Y).pt (X2) (XW) V w₁) *
          (jWordCodeCol Y K y₁ V * jWordCodeCol Y K y₂ ((cellPtRead Y).pt (XW) (XW) w₁ a.2))) =
      ∑ V, ∑ w₁, (cellPtRead Y).rd (probeConjPair3 Y)
        (cellPairPt S, (cellPtRead Y).pt (XW) (X2) a.1 ((cellPtRead Y).pt (XW) (XW) b.1 b.2))
        (cellPairPt S, (cellPtRead Y).pt (X2) (XW) V w₁) *
          (jWordCodeCol Y K y₁ V * jWordCodeCol Y K y₂ ((cellPtRead Y).pt (XW) (XW) w₁ a.2)) := by
  have hr : (cellPtRead Y).rd (probeConjR Y R) = pairReadAll Y e :=
    (congrArg (cellPtRead Y).rd (probeConj_eq_probeConjR Y he).symm).trans (pairReadAll_probeConj Y e)
  have hfix := jMulPass_contract_fix Y K hR hRR hJP hw b a y₁ y₂
  have hc : K.a * ((cSY) * (cSY))⁻¹ ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul_eq_one K.hab) (inv_ne_zero (chartScale_sq_ne_zero Y))
  exact sum_fix_of_contract (fun z z' => (cellPtRead Y).rd (probeConjR Y R) (cellPairPt S, z) (cellPairPt S, z'))
    (fun z z' => pairReadAll Y e (cellPairPt S, z) (cellPairPt S, z'))
    (fun z z' => congrFun (congrFun hr (cellPairPt S, z)) (cellPairPt S, z'))
    (fun v => ∑ w, K.embR w y₂ * ∑ v'', K.embR ((cellPinProdE Y hw).symm v'') y₁ *
      jMulPass Y K R hw ((cellPairPt S, a), (cellPairPt S, v)) (v'', cellPinProdE Y hw w))
    (fun y' => ∑ V, ∑ w₁, (cellPtRead Y).rd (probeConjPair3 Y) (cellPairPt S, (cellPtRead Y).pt (XW) (X2) a.1 y')
        (cellPairPt S, (cellPtRead Y).pt (X2) (XW) V w₁) *
          (jWordCodeCol Y K y₁ V * jWordCodeCol Y K y₂ ((cellPtRead Y).pt (XW) (XW) w₁ a.2)))
    ((cellPtRead Y).pt (XW) (XW)) ((cellPtRead Y).sum_tens (XW) (XW)) _ hc
    (fun v => jMulPass_contract Y K hR he hw v a y₁ y₂) b hfix

end RNatCell

end SymPlGH.Evaluation.Odd.Record
