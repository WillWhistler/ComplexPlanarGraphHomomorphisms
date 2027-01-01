module

public import SymPlGH.Paper.Section17NumberFieldPrinted
public import SymPlGH.Evaluation.Ordinary.Record.FlattenStrands

/-!
# Lemma 17.29 as printed, with a number of slots on every wire

The coordinate space of a wire is a product of slots (a row slot, a multiplicity slot for an odd wire, and a column
slot; the paragraph "Slots, moves and the slot form" of the proof of Lemma 17.29), so every letter `a` carries its own
number `sl a` of slots, each of dimension `d`, and its coordinates are the words of `sl a` slot coordinates
(`Strand.strandDim`, `Strand.toListS`). Every array is the kernel of a program of moves on the slots of its words
(`Strand.RibbonFormS`).

`one_number_field_local_form_strands`: Lemma 17.29 with clause (b) in full in this form, for tables of the scheme
given as polynomials, each zero or with algebraic quotients at a pivot. `lemma_17_29_printed_strands`: Lemma 17.29
with (c) at the tables of the scheme of Section 17.7 read in the code legs (Lemma 17.29), the quotients of every table
being zero or roots of unity by Lemmas 17.29 and 12.3(a) (`complexReadings_ratios`), as (EQ4) of the proof.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
  SymPlGH.OrderedCoordinateMatrix SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs SymPlGH.Paper.LabelTables SymPlGH.Paper.Section17Scheme
open MvPolynomial
open scoped BigOperators

/-! ## The unknowns -/

section UnknownsS

variable {κ : Type} (β β' : κ → Type) {n : ℕ} (S : CouponSignature n) (d : ℕ) (sl : Fin n → ℕ) (D : ℕ) {dQ : ℕ}
  (prog : Fin S.coupons → List (Move ℂ d × ZMod 2)) (progQ : κ × Fin 2 → List (Move ℂ dQ × ZMod 2))

/-- **The unknowns of Lemma 17.29, with `sl a` slots on the letter `a`**: the entries of the arrays and of the
operators of the labels, of the fixed matrices of the slot forms, of the moves on the matrix slots of the Clifford
arrays, and of the residual matrices. -/
abbrev LocalCoordS : Type :=
  TableCoord S (Strand.strandDim (d := d) sl) D ⊕ (ProgCoord prog ⊕ (ProgCoord progQ ⊕ ResCoord β β'))

variable {β β' S d sl D prog progQ}

/-- The entries of the arrays and of the operators of the labels. -/
def coordTS {K : Type} (u : LocalCoordS β β' S d sl D prog progQ → K) :
    TableCoord S (Strand.strandDim (d := d) sl) D → K :=
  fun c => u (Sum.inl c)

/-- The entries of the fixed matrices of the slot forms. -/
def coordPS {K : Type} (u : LocalCoordS β β' S d sl D prog progQ → K) : ProgCoord prog → K :=
  fun c => u (Sum.inr (Sum.inl c))

/-- The entries of the fixed matrices on the matrix slots of the Clifford arrays. -/
def coordQS {K : Type} (u : LocalCoordS β β' S d sl D prog progQ → K) : ProgCoord progQ → K :=
  fun c => u (Sum.inr (Sum.inr (Sum.inl c)))

/-- The entries of the residual matrices. -/
def coordRS {K : Type} (u : LocalCoordS β β' S d sl D prog progQ → K) : ResCoord β β' → K :=
  fun c => u (Sum.inr (Sum.inr (Sum.inr c)))

/-- **The given arrays as one value of the unknowns.** -/
def localPointS (matC : ∀ k, Matrix (WordIdx (Strand.strandDim (d := d) sl) (S.output k))
      (WordIdx (Strand.strandDim (d := d) sl) (S.input k)) ℂ)
    (tagC : ∀ a, Fin D → Matrix (Fin (Strand.strandDim (d := d) sl a)) (Fin (Strand.strandDim (d := d) sl a)) ℂ)
    (RC : ∀ q, Fin 2 → Matrix (β' q) (β q) ℂ) : LocalCoordS β β' S d sl D prog progQ → ℂ :=
  Sum.elim (tableVec matC tagC) (Sum.elim (progEntries prog) (Sum.elim (progEntries progQ) (resEntries RC)))

end UnknownsS

/-! ## Lemma 17.29 with clause (b) in full, on slots -/

section MainS

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) (sl : Fin n → ℕ) (D : ℕ)
  {κ : Type} [Fintype κ] [DecidableEq κ] {β β' : κ → Type} [∀ q, Fintype (β q)] [∀ q, DecidableEq (β q)]
  [∀ q, Fintype (β' q)] [∀ q, DecidableEq (β' q)]

/-- **Lemma 17.29 (one number field), with clause (b) in full, with `sl a` slots on every letter `a`**: the
statement of `one_number_field_local_form` for arrays on the words of slot coordinates (`Strand.RibbonFormS`). -/
theorem one_number_field_local_form_strands
    (matC : ∀ k, Matrix (WordIdx (Strand.strandDim (d := d) sl) (S.output k)) (WordIdx (Strand.strandDim (d := d) sl) (S.input k)) ℂ)
    (tagC : ∀ a, Fin D → Matrix (Fin (Strand.strandDim (d := d) sl a)) (Fin (Strand.strandDim (d := d) sl a)) ℂ) (hC : ∀ a, ∑ i, tagC a i = 1)
    -- the slot form of every array
    (prog : Fin S.coupons → List (Move ℂ d × ZMod 2))
    (hR : Strand.RibbonFormS par sl matC fun k => (prog k).map Prod.fst)
    (hH : ∀ k, ∀ μ ∈ prog k, Strand.MoveHomog par μ)
    -- the local form on Clifford summands
    (cl : κ → Fin S.coupons) {dQ : ℕ} [NeZero dQ] (parQ : Fin dQ → ZMod 2)
    (progQ : κ × Fin 2 → List (Move ℂ dQ × ZMod 2)) (hHQ : ∀ p, ∀ μ ∈ progQ p, Strand.MoveHomog parQ μ)
    {Ω Ω' : κ → Type}
    (ix : ∀ q, WordIdx (Strand.strandDim (d := d) sl) (S.input (cl q)) → List (Fin dQ) × (Ω q × β q))
    (iy : ∀ q, WordIdx (Strand.strandDim (d := d) sl) (S.output (cl q)) → List (Fin dQ) × (Ω' q × β' q))
    (eqn : ∀ q, Fin 2 → Ω' q × β' q → Ω q × β q → Bool) (fx : ∀ q, Fin 2 → Ω' q × β' q → Ω q × β q → ZMod 4)
    (RC : ∀ q, Fin 2 → Matrix (β' q) (β q) ℂ)
    (hQ : ∀ q y x, matC (cl q) y x = ∑ τ : Fin 2,
      Strand.kern parQ ((progQ (q, τ)).map Prod.fst) (iy q y).1 (ix q x).1 *
        localBitPart (eqn q τ) (fx q τ) (RC q τ) (iy q y).2 (ix q x).2)
    -- the tables of the scheme
    {Tab : Type} (ar dd : Tab → ℕ)
    (poly : ∀ τ, (Fin (ar τ) → Fin (dd τ)) →
      MvPolynomial (LocalCoordS β β' S d sl D prog progQ ⊕ LocalCoordS β β' S d sl D prog progQ) ℂ)
    (halg : ∀ τ t, AlgPoly (poly τ t)) (Sch : Tab → Prop)
    (hSch : ∀ τ, Sch τ → (∀ t, evc (localPointS matC tagC RC) (poly τ t) = 0) ∨
      ∃ r, evc (localPointS matC tagC RC) (poly τ r) ≠ 0 ∧
        ∀ s, IsAlgebraic ℚ (evc (localPointS matC tagC RC) (poly τ s) / evc (localPointS matC tagC RC) (poly τ r)))
    (keep : List Tab) (hkeep : ∀ τ ∈ keep, Sch τ ∧ ∃ t, evc (localPointS matC tagC RC) (poly τ t) ≠ 0) :
    ∃ w : LocalCoordS β β' S d sl D prog progQ → ℂ, (∀ s, IsAlgebraic ℚ (w s)) ∧
      -- the identities with algebraic coefficients
      (∀ P : MvPolynomial (LocalCoordS β β' S d sl D prog progQ ⊕ LocalCoordS β β' S d sl D prog progQ) ℂ, AlgPoly P →
        evc (localPointS matC tagC RC) P = 0 → evc w P = 0) ∧
      (∀ s s', localPointS matC tagC RC s' = starRingEnd ℂ (localPointS matC tagC RC s) →
        w s' = starRingEnd ℂ (w s)) ∧
      -- (a)
      (∀ a, ∑ i, vecTag (coordTS w) a i = 1) ∧
      (∀ a i, (tagC a i)ᴴ = tagC a i → (vecTag (coordTS w) a i)ᴴ = vecTag (coordTS w) a i) ∧
      -- (b) the slot form
      (∀ k, (reprog prog (coordPS w) k).map (fun μ => (moveSkel μ.1, μ.2)) =
        (prog k).map (fun μ => (moveSkel μ.1, μ.2))) ∧
      (∀ k, ∀ μ ∈ reprog prog (coordPS w) k, Strand.MoveHomog par μ) ∧
      Strand.RibbonFormS par sl (vecMat (coordTS w)) (fun k => (reprog prog (coordPS w) k).map Prod.fst) ∧
      -- (b) the local form on Clifford summands
      (∀ p, (reprog progQ (coordQS w) p).map (fun μ => (moveSkel μ.1, μ.2)) =
        (progQ p).map (fun μ => (moveSkel μ.1, μ.2))) ∧
      (∀ p, ∀ μ ∈ reprog progQ (coordQS w) p, Strand.MoveHomog parQ μ) ∧
      (∀ q y x, vecMat (coordTS w) (cl q) y x = ∑ τ : Fin 2,
        Strand.kern parQ ((reprog progQ (coordQS w) (q, τ)).map Prod.fst) (iy q y).1 (ix q x).1 *
          localBitPart (eqn q τ) (fx q τ) (resMat (coordRS w) q τ) (iy q y).2 (ix q x).2) ∧
      -- (c)
      (∀ τ, Sch τ → ∃ μ : ℂ, (τ ∈ keep → μ ≠ 0) ∧
        ∀ t, evc w (poly τ t) = μ * evc (localPointS matC tagC RC) (poly τ t)) ∧
      -- (d)
      (∀ (e : Expr S [] []) (κ₁ κ₂ : ℂ), IsAlgebraic ℚ κ₁ → IsAlgebraic ℚ κ₂ →
        κ₁ * Expr.value (Strand.strandDim (d := d) sl) matC e () () = κ₂ →
        κ₁ * Expr.value (Strand.strandDim (d := d) sl) (vecMat (coordTS w)) e () () = κ₂) ∧
      (∀ (e : Expr S [] []) (d' : ℕ) (t : Fin (tagCount e) → Fin d') (c : ℂ), IsAlgebraic ℚ c →
        recordTable (Strand.strandDim (d := d) sl) D matC tagC e d' t = c →
        recordTable (Strand.strandDim (d := d) sl) D (vecMat (coordTS w)) (vecTag (coordTS w)) e d' t = c) := by
  classical
  set z := localPointS (β := β) (β' := β') (prog := prog) (progQ := progQ) matC tagC RC with hz
  obtain ⟨w, walg, pres, hmul⟩ := exists_algebraic_keep z ar dd poly halg Sch hSch keep hkeep
  -- a relation `κ₁ Z = κ₂` with algebraic coefficients
  have rel : ∀ (Z : MvPolynomial (LocalCoordS β β' S d sl D prog progQ ⊕ LocalCoordS β β' S d sl D prog progQ) ℂ)
      (κ₁ κ₂ : ℂ), AlgPoly Z → IsAlgebraic ℚ κ₁ → IsAlgebraic ℚ κ₂ → κ₁ * evc z Z = κ₂ → κ₁ * evc w Z = κ₂ := by
    intro Z κ₁ κ₂ hZ h₁ h₂ h
    have hev : ∀ u : LocalCoordS β β' S d sl D prog progQ → ℂ, evc u (C κ₁ * Z - C κ₂) = κ₁ * evc u Z - κ₂ :=
      fun u => by simp [evc]
    have key := pres (C κ₁ * Z - C κ₂) (algPoly_sub (algPoly_C_mul h₁ hZ) (algPoly_C h₂)) (by rw [hev, h, sub_self])
    rw [hev] at key
    exact sub_eq_zero.mp key
  have hX : ∀ (u : LocalCoordS β β' S d sl D prog progQ → ℂ) (s : LocalCoordS β β' S d sl D prog progQ),
      evc u (X (Sum.inl s)) = u s := fun u s => by simp [evc]
  -- entries that are zero stay zero
  have zeroE : ∀ s, z s = 0 → w s = 0 := by
    intro s h
    have := pres (X (Sum.inl s)) (algPoly_X _) (by rw [hX, h])
    rwa [hX] at this
  have conjE : ∀ s s', z s' = starRingEnd ℂ (z s) → w s' = starRingEnd ℂ (w s) := by
    intro s s' h
    have hev : ∀ u : LocalCoordS β β' S d sl D prog progQ → ℂ, evc u (X (Sum.inl s') - X (Sum.inr s)) =
        u s' - starRingEnd ℂ (u s) := fun u => by simp [evc]
    have key := pres _ (algPoly_sub (algPoly_X _) (algPoly_X _)) (by rw [hev, h, sub_self])
    rw [hev] at key
    exact sub_eq_zero.mp key
  have hzT : coordTS z = tableVec matC tagC := rfl
  have hzP : coordPS z = progEntries prog := rfl
  have hzQ : coordQS z = progEntries progQ := rfl
  have hzR : coordRS z = resEntries RC := rfl
  -- the identities of the tables keep their form
  have renT : ∀ (Z : MvPolynomial (TableCoord S (Strand.strandDim (d := d) sl) D ⊕ TableCoord S (Strand.strandDim (d := d) sl) D) ℂ) (κ₁ κ₂ : ℂ),
      AlgPoly Z → IsAlgebraic ℚ κ₁ → IsAlgebraic ℚ κ₂ → κ₁ * evc (coordTS z) Z = κ₂ →
        κ₁ * evc (coordTS w) Z = κ₂ := by
    intro Z κ₁ κ₂ hZ h₁ h₂ h
    have h' := rel (rename (Sum.map Sum.inl Sum.inl) Z) κ₁ κ₂
      (algPoly_rename (Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inl_injective⟩) hZ) h₁ h₂
      (by rw [evc_rename_inl]; exact h)
    rwa [evc_rename_inl] at h'
  refine ⟨w, walg, pres, conjE, fun a => ?_, fun a i h => ?_, reprog_skel prog (coordPS w),
    moveHomog_reprog par prog hH (coordPS w) (fun s h => zeroE _ h), ⟨fun k => ?_, fun k => ?_, fun k y x => ?_⟩,
    reprog_skel progQ (coordQS w), moveHomog_reprog parQ progQ hHQ (coordQS w) (fun s h => zeroE _ h),
    fun q y x => ?_, hmul, fun e κ₁ κ₂ h₁ h₂ h => ?_, fun e d' t c hc h => ?_⟩
  · -- (a) the operators of the labels resolve the identity
    ext j k
    have hev : ∀ u : TableCoord S (Strand.strandDim (d := d) sl) D → ℂ,
        evc u (∑ t : Fin D, X (Sum.inl (.inr ⟨a, t, j, k⟩))) = ∑ t : Fin D, u (.inr ⟨a, t, j, k⟩) := fun u => by
      simp [evc]
    have hCa := congrFun (congrFun (hC a) j) k
    rw [Matrix.sum_apply, Matrix.one_apply] at hCa
    have h := renT (∑ t : Fin D, X (Sum.inl (.inr ⟨a, t, j, k⟩))) 1 (if j = k then 1 else 0)
      (algPoly_sum _ fun _ => algPoly_X _) isAlgebraic_one
      (by split_ifs <;> simp [isAlgebraic_one, isAlgebraic_zero]) (by
        rw [one_mul, hev, hzT]
        simpa [tableVec] using hCa)
    rw [one_mul, hev] at h
    rw [Matrix.sum_apply, Matrix.one_apply]
    simpa [vecTag, coordTS] using h
  · -- (a) a self-adjoint operator of a label stays so
    ext j k
    have hjk := congrFun (congrFun h j) k
    rw [conjTranspose_apply] at hjk
    rw [conjTranspose_apply]
    have := conjE (Sum.inl (.inr ⟨a, i, k, j⟩)) (Sum.inl (.inr ⟨a, i, j, k⟩)) (by
      simp only [hz, localPointS, Sum.elim_inl, tableVec]
      exact hjk.symm)
    simp only [vecTag, coordTS, Matrix.of_apply]
    rw [this]
    rfl
  · -- (b) the new programs act in range
    have h := (inRange_widthOut_of_skel _ _ (map_fst_reprog_skel prog (coordPS w) k) (Strand.strandLen sl (S.input k))).1
    exact h.mpr (hR.inRange k)
  · -- (b) and have the widths of the words
    have h := (inRange_widthOut_of_skel _ _ (map_fst_reprog_skel prog (coordPS w) k) (Strand.strandLen sl (S.input k))).2
    rw [h]
    exact hR.widthOut k
  · -- (b) every new array is the kernel of its new program
    let P := X (Sum.inl (Sum.inl (.inl ⟨k, y, x⟩))) - map (Int.castRingHom ℂ)
      (kernPoly par prog (fun s => (Sum.inr (Sum.inl s) : LocalCoordS β β' S d sl D prog progQ)) k
        (Strand.toListS sl _ y) (Strand.toListS sl _ x))
    have hev : ∀ u : LocalCoordS β β' S d sl D prog progQ → ℂ, evc u P = u (Sum.inl (.inl ⟨k, y, x⟩)) -
        Strand.kern par ((reprog prog (coordPS u) k).map Prod.fst) (Strand.toListS sl _ y) (Strand.toListS sl _ x) := by
      intro u
      simp only [P, evc_sub, hX]
      rw [evc_kernPoly]
      rfl
    have key := pres P (algPoly_sub (algPoly_X _) (algPoly_map_int _)) (by
      rw [hev, hzP, reprog_progEntries]
      exact sub_eq_zero.mpr (hR.mat_eq k y x))
    rw [hev] at key
    exact sub_eq_zero.mp key
  · -- (b) the local form on Clifford summands
    let bitP : Fin 2 → MvPolynomial (LocalCoordS β β' S d sl D prog progQ ⊕ LocalCoordS β β' S d sl D prog progQ) ℂ :=
      fun τ => if eqn q τ (iy q y).2 (ix q x).2 then
        C (Complex.I ^ (fx q τ (iy q y).2 (ix q x).2).val) *
          (map (Int.castRingHom ℂ) (kernPoly parQ progQ
            (fun s => (Sum.inr (Sum.inr (Sum.inl s)) : LocalCoordS β β' S d sl D prog progQ)) (q, τ)
            (iy q y).1 (ix q x).1) *
          X (Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨q, τ, (iy q y).2.2, (ix q x).2.2⟩)))))
      else 0
    let P := X (Sum.inl (Sum.inl (.inl ⟨cl q, y, x⟩))) - ∑ τ : Fin 2, bitP τ
    have hevb : ∀ (u : LocalCoordS β β' S d sl D prog progQ → ℂ) (τ : Fin 2), evc u (bitP τ) =
        Strand.kern parQ ((reprog progQ (coordQS u) (q, τ)).map Prod.fst) (iy q y).1 (ix q x).1 *
          localBitPart (eqn q τ) (fx q τ) (resMat (coordRS u) q τ) (iy q y).2 (ix q x).2 := by
      intro u τ
      simp only [bitP, localBitPart, Matrix.of_apply, resMat, coordRS]
      split_ifs
      · simp only [evc_mul, evc_C, hX]
        rw [evc_kernPoly]
        unfold coordQS
        ring
      · simp [evc]
    have hev : ∀ u : LocalCoordS β β' S d sl D prog progQ → ℂ, evc u P = u (Sum.inl (.inl ⟨cl q, y, x⟩)) -
        ∑ τ : Fin 2, Strand.kern parQ ((reprog progQ (coordQS u) (q, τ)).map Prod.fst) (iy q y).1 (ix q x).1 *
          localBitPart (eqn q τ) (fx q τ) (resMat (coordRS u) q τ) (iy q y).2 (ix q x).2 := by
      intro u
      simp only [P, evc_sub, evc_sum, hX, hevb]
    have hb : ∀ τ, AlgPoly (bitP τ) := by
      intro τ
      simp only [bitP]
      split_ifs
      · exact algPoly_C_mul (isAlgebraic_I_pow _) (algPoly_mul_X (algPoly_map_int _) _)
      · exact fun _ => by simp [isAlgebraic_zero]
    have key := pres P (algPoly_sub (algPoly_X _) (algPoly_sum _ fun τ => hb τ)) (by
      rw [hev, hzQ, hzR, resMat_resEntries]
      simp only [reprog_progEntries]
      exact sub_eq_zero.mpr (hQ q y x))
    rw [hev] at key
    exact sub_eq_zero.mp key
  · -- (d) the relations of the values
    have hv := renT (valuePoly (Strand.strandDim (d := d) sl) D e) κ₁ κ₂ (algPoly_map_int _) h₁ h₂ (by
      rw [valuePoly_eval, hzT, vecMat_tableVec]
      exact h)
    rwa [valuePoly_eval] at hv
  · -- (d) the records with algebraic values
    have hr := renT (recordPoly (Strand.strandDim (d := d) sl) D e d' t) 1 c (recordPoly_alg _ D e d' t) isAlgebraic_one hc (by
      rw [one_mul, recordPoly_eval, hzT, vecMat_tableVec, vecTag_tableVec]
      exact h)
    rwa [one_mul, recordPoly_eval] at hr

end MainS

/-! ## Lemma 17.29 as printed, on slots -/

section PrintedS

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) (sl : Fin n → ℕ) (D : ℕ)
  {κ : Type} [Fintype κ] [DecidableEq κ] {β β' : κ → Type} [∀ q, Fintype (β q)] [∀ q, DecidableEq (β q)]
  [∀ q, Fintype (β' q)] [∀ q, DecidableEq (β' q)]
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **A table of the scheme of Section 17.7, in the unknowns of the local forms**: at each tuple of `n` labels a
polynomial with algebraic coefficients in the unknowns and their conjugates, whose value at the given unknowns `z` is
a reading of the code legs at the face label `x₀` or a mean of readings over the face labels. -/
abbrev LocalSchemeTableS {dQ : ℕ} (prog : Fin S.coupons → List (Move ℂ d × ZMod 2))
    (progQ : κ × Fin 2 → List (Move ℂ dQ × ZMod 2)) (z : LocalCoordS β β' S d sl D prog progQ → ℂ)
    (C : CodeFibre Φ Dp) (e : Fin D ≃ Fin Dp) (x₀ : J₀) : Type :=
  {τ : Σ m : ℕ, (Fin m → Fin D) →
      MvPolynomial (LocalCoordS β β' S d sl D prog progQ ⊕ LocalCoordS β β' S d sl D prog progQ) ℂ //
    (∀ t, AlgPoly (τ.2 t)) ∧
      ((fun t => evc z (τ.2 t)) ∈ complexReadings C e x₀ τ.1 ∨ (fun t => evc z (τ.2 t)) ∈ complexMeans C e τ.1)}

/-- The record of a closed expression, in the unknowns of the local forms. -/
def recordLocalPolyS {dQ : ℕ} (prog : Fin S.coupons → List (Move ℂ d × ZMod 2))
    (progQ : κ × Fin 2 → List (Move ℂ dQ × ZMod 2)) (ex : Expr S [] []) (t : Fin (tagCount ex) → Fin D) :
    MvPolynomial (LocalCoordS β β' S d sl D prog progQ ⊕ LocalCoordS β β' S d sl D prog progQ) ℂ :=
  rename (Sum.map Sum.inl Sum.inl) (recordPoly (Strand.strandDim (d := d) sl) D ex D t)

theorem evc_recordLocalPolyS {dQ : ℕ} (prog : Fin S.coupons → List (Move ℂ d × ZMod 2))
    (progQ : κ × Fin 2 → List (Move ℂ dQ × ZMod 2)) (u : LocalCoordS β β' S d sl D prog progQ → ℂ)
    (ex : Expr S [] []) (t : Fin (tagCount ex) → Fin D) :
    evc u (recordLocalPolyS sl D prog progQ ex t) =
      recordTable (Strand.strandDim (d := d) sl) D (vecMat (coordTS u)) (vecTag (coordTS u)) ex D t := by
  unfold recordLocalPolyS
  rw [evc_rename_inl, recordPoly_eval]
  rfl

theorem evc_recordLocalPolyS_localPointS {dQ : ℕ} (prog : Fin S.coupons → List (Move ℂ d × ZMod 2))
    (progQ : κ × Fin 2 → List (Move ℂ dQ × ZMod 2))
    (matC : ∀ k, Matrix (WordIdx (Strand.strandDim (d := d) sl) (S.output k)) (WordIdx (Strand.strandDim (d := d) sl) (S.input k)) ℂ)
    (tagC : ∀ a, Fin D → Matrix (Fin (Strand.strandDim (d := d) sl a)) (Fin (Strand.strandDim (d := d) sl a)) ℂ) (RC : ∀ q, Fin 2 → Matrix (β' q) (β q) ℂ)
    (ex : Expr S [] []) (t : Fin (tagCount ex) → Fin D) :
    evc (localPointS (prog := prog) (progQ := progQ) matC tagC RC) (recordLocalPolyS sl D prog progQ ex t) =
      recordTable (Strand.strandDim (d := d) sl) D matC tagC ex D t := by
  rw [evc_recordLocalPolyS]
  show recordTable (Strand.strandDim (d := d) sl) D (vecMat (tableVec matC tagC)) (vecTag (tableVec matC tagC)) ex D t = _
  rw [vecMat_tableVec, vecTag_tableVec]

/-- **The record of a closed expression is a table of the scheme** when its value at the given arrays is a mean of
readings over the face labels, as for the table `F` and the tables of the tests. -/
def recordLocalTableS {dQ : ℕ} (prog : Fin S.coupons → List (Move ℂ d × ZMod 2))
    (progQ : κ × Fin 2 → List (Move ℂ dQ × ZMod 2))
    (matC : ∀ k, Matrix (WordIdx (Strand.strandDim (d := d) sl) (S.output k)) (WordIdx (Strand.strandDim (d := d) sl) (S.input k)) ℂ)
    (tagC : ∀ a, Fin D → Matrix (Fin (Strand.strandDim (d := d) sl a)) (Fin (Strand.strandDim (d := d) sl a)) ℂ) (RC : ∀ q, Fin 2 → Matrix (β' q) (β q) ℂ)
    (C : CodeFibre Φ Dp) (e : Fin D ≃ Fin Dp) (x₀ : J₀) (ex : Expr S [] [])
    (hm : recordTable (Strand.strandDim (d := d) sl) D matC tagC ex D ∈ complexMeans C e (tagCount ex)) :
    LocalSchemeTableS sl D prog progQ (localPointS matC tagC RC) C e x₀ :=
  ⟨⟨tagCount ex, recordLocalPolyS sl D prog progQ ex⟩,
    fun t => algPoly_rename (Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inl_injective⟩)
      (recordPoly_alg _ D ex D t),
    Or.inr (by
      have h : (fun t => evc (localPointS (prog := prog) (progQ := progQ) matC tagC RC)
          (recordLocalPolyS sl D prog progQ ex t)) = recordTable (Strand.strandDim (d := d) sl) D matC tagC ex D :=
        funext fun t => evc_recordLocalPolyS_localPointS sl D prog progQ matC tagC RC ex t
      rw [h]
      exact hm)⟩

/-- **Lemma 17.29 (one number field), as printed.** Let the arrays of the tensors of the list (`matC`) and the
operators of the labels (`tagC`, summing to the identity at each position) be complex, with the slot forms and the
local forms of Lemma 17.29 (`prog`, `progQ`, `RC`, as in `one_number_field_local_form`), and let the tables of the
scheme of the section be read in a fibre of code legs (Lemma 17.29) whose alphabet has finitely many rays of
diagrams at every boundary, with the loop average at `x₀`. There are algebraic values `w` of the unknowns with:

* every polynomial identity with algebraic coefficients in the unknowns and their conjugates kept;
* (a) the operators of the labels at each position sum to the identity, and each self-adjoint one stays so;
* (b) every array keeps its slot form and, on Clifford summands, its local form, with new fixed matrices of the same
  degrees and new residual matrices;
* (c) every table of the scheme (`LocalSchemeTableS`), computed with the new arrays, is a multiple of the same table
  computed with the old ones, by a number that may be zero and is not zero for the tables of `keep`; in particular so
  is the record of every closed expression whose record is a mean of readings over the face labels (the table `F`
  and the tables of the tests, taken as they are computed);
* (d) every relation `κ₁ · val(D) = κ₂` with algebraic `κ₁`, `κ₂` is kept, and every algebraic entry of a record. -/
theorem lemma_17_29_printed_strands_core
    (matC : ∀ k, Matrix (WordIdx (Strand.strandDim (d := d) sl) (S.output k)) (WordIdx (Strand.strandDim (d := d) sl) (S.input k)) ℂ)
    (tagC : ∀ a, Fin D → Matrix (Fin (Strand.strandDim (d := d) sl a)) (Fin (Strand.strandDim (d := d) sl a)) ℂ) (hC : ∀ a, ∑ i, tagC a i = 1)
    -- the slot form of every array
    (prog : Fin S.coupons → List (Move ℂ d × ZMod 2))
    (hR : Strand.RibbonFormS par sl matC fun k => (prog k).map Prod.fst)
    (hH : ∀ k, ∀ μ ∈ prog k, Strand.MoveHomog par μ)
    -- the local form on Clifford summands
    (cl : κ → Fin S.coupons) {dQ : ℕ} [NeZero dQ] (parQ : Fin dQ → ZMod 2)
    (progQ : κ × Fin 2 → List (Move ℂ dQ × ZMod 2)) (hHQ : ∀ p, ∀ μ ∈ progQ p, Strand.MoveHomog parQ μ)
    {Ω Ω' : κ → Type}
    (ix : ∀ q, WordIdx (Strand.strandDim (d := d) sl) (S.input (cl q)) → List (Fin dQ) × (Ω q × β q))
    (iy : ∀ q, WordIdx (Strand.strandDim (d := d) sl) (S.output (cl q)) → List (Fin dQ) × (Ω' q × β' q))
    (eqn : ∀ q, Fin 2 → Ω' q × β' q → Ω q × β q → Bool) (fx : ∀ q, Fin 2 → Ω' q × β' q → Ω q × β q → ZMod 4)
    (RC : ∀ q, Fin 2 → Matrix (β' q) (β q) ℂ)
    (hQ : ∀ q y x, matC (cl q) y x = ∑ τ : Fin 2,
      Strand.kern parQ ((progQ (q, τ)).map Prod.fst) (iy q y).1 (ix q x).1 *
        localBitPart (eqn q τ) (fx q τ) (RC q τ) (iy q y).2 (ix q x).2)
    -- the scheme of the section, read in the code legs (Lemma 17.29)
    (C : CodeFibre Φ Dp) (e : Fin D ≃ Fin Dp) (x₀ : J₀) {O : CodeOps F} (hO : OpsLiteral C O)
    (finite : ∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite)
    (hL : LoopAverage C x₀)
    -- finitely many tables of the scheme that are not zero
    (keep : List (LocalSchemeTableS sl D prog progQ (localPointS matC tagC RC) C e x₀))
    (hkeep : ∀ τ ∈ keep, ∃ t, evc (localPointS matC tagC RC) (τ.1.2 t) ≠ 0) :
    ∃ w : LocalCoordS β β' S d sl D prog progQ → ℂ, (∀ s, IsAlgebraic ℚ (w s)) ∧
      -- the identities with algebraic coefficients
      (∀ P : MvPolynomial (LocalCoordS β β' S d sl D prog progQ ⊕ LocalCoordS β β' S d sl D prog progQ) ℂ, AlgPoly P →
        evc (localPointS matC tagC RC) P = 0 → evc w P = 0) ∧
      (∀ s s', localPointS matC tagC RC s' = starRingEnd ℂ (localPointS matC tagC RC s) →
        w s' = starRingEnd ℂ (w s)) ∧
      -- (a)
      (∀ a, ∑ i, vecTag (coordTS w) a i = 1) ∧
      (∀ a i, (tagC a i)ᴴ = tagC a i → (vecTag (coordTS w) a i)ᴴ = vecTag (coordTS w) a i) ∧
      -- (b) the slot form
      (∀ k, (reprog prog (coordPS w) k).map (fun μ => (moveSkel μ.1, μ.2)) =
        (prog k).map (fun μ => (moveSkel μ.1, μ.2))) ∧
      (∀ k, ∀ μ ∈ reprog prog (coordPS w) k, Strand.MoveHomog par μ) ∧
      Strand.RibbonFormS par sl (vecMat (coordTS w)) (fun k => (reprog prog (coordPS w) k).map Prod.fst) ∧
      -- (b) the local form on Clifford summands
      (∀ p, (reprog progQ (coordQS w) p).map (fun μ => (moveSkel μ.1, μ.2)) =
        (progQ p).map (fun μ => (moveSkel μ.1, μ.2))) ∧
      (∀ p, ∀ μ ∈ reprog progQ (coordQS w) p, Strand.MoveHomog parQ μ) ∧
      (∀ q y x, vecMat (coordTS w) (cl q) y x = ∑ τ : Fin 2,
        Strand.kern parQ ((reprog progQ (coordQS w) (q, τ)).map Prod.fst) (iy q y).1 (ix q x).1 *
          localBitPart (eqn q τ) (fx q τ) (resMat (coordRS w) q τ) (iy q y).2 (ix q x).2) ∧
      -- (c) every table of the scheme
      (∀ τ : LocalSchemeTableS sl D prog progQ (localPointS matC tagC RC) C e x₀, ∃ μ : ℂ, (τ ∈ keep → μ ≠ 0) ∧
        ∀ t, evc w (τ.1.2 t) = μ * evc (localPointS matC tagC RC) (τ.1.2 t)) ∧
      -- (c) in particular the table `F` and the tables of the tests, as they are computed
      (∀ (ex : Expr S [] []) (hm : recordTable (Strand.strandDim (d := d) sl) D matC tagC ex D ∈ complexMeans C e (tagCount ex)),
        ∃ μ : ℂ, (recordLocalTableS sl D prog progQ matC tagC RC C e x₀ ex hm ∈ keep → μ ≠ 0) ∧ ∀ t,
          recordTable (Strand.strandDim (d := d) sl) D (vecMat (coordTS w)) (vecTag (coordTS w)) ex D t =
            μ * recordTable (Strand.strandDim (d := d) sl) D matC tagC ex D t) ∧
      -- (d)
      (∀ (ex : Expr S [] []) (κ₁ κ₂ : ℂ), IsAlgebraic ℚ κ₁ → IsAlgebraic ℚ κ₂ →
        κ₁ * Expr.value (Strand.strandDim (d := d) sl) matC ex () () = κ₂ →
        κ₁ * Expr.value (Strand.strandDim (d := d) sl) (vecMat (coordTS w)) ex () () = κ₂) ∧
      (∀ (ex : Expr S [] []) (d' : ℕ) (t : Fin (tagCount ex) → Fin d') (c : ℂ), IsAlgebraic ℚ c →
        recordTable (Strand.strandDim (d := d) sl) D matC tagC ex d' t = c →
        recordTable (Strand.strandDim (d := d) sl) D (vecMat (coordTS w)) (vecTag (coordTS w)) ex d' t = c) := by
  classical
  -- (EQ4): every table of the scheme is zero or has algebraic quotients at a pivot (Lemmas 17.29 and 12.3(a))
  have hSch : ∀ τ : LocalSchemeTableS sl D prog progQ (localPointS matC tagC RC) C e x₀, (fun _ => True) τ →
      (∀ t, evc (localPointS matC tagC RC) (τ.1.2 t) = 0) ∨
        ∃ r, evc (localPointS matC tagC RC) (τ.1.2 r) ≠ 0 ∧
          ∀ s, IsAlgebraic ℚ (evc (localPointS matC tagC RC) (τ.1.2 s) /
            evc (localPointS matC tagC RC) (τ.1.2 r)) := by
    intro τ _
    rcases τ.2.2 with h | h
    · exact complexReadings_ratios hO finite h
    · exact complexReadings_ratios hO finite (complexMeans_sub_readings hL τ.1.1 h)
  obtain ⟨w, walg, pres, conjE, ha1, ha2, hb1, hb2, hb3, hb4, hb5, hb6, hc, hd1, hd2⟩ :=
    one_number_field_local_form_strands par sl D matC tagC hC prog hR hH cl parQ progQ hHQ ix iy eqn fx RC hQ
      (fun τ : LocalSchemeTableS sl D prog progQ (localPointS matC tagC RC) C e x₀ => τ.1.1) (fun _ => D)
      (fun τ => τ.1.2) (fun τ t => τ.2.1 t) (fun _ => True) hSch keep (fun τ hτ => ⟨trivial, hkeep τ hτ⟩)
  refine ⟨w, walg, pres, conjE, ha1, ha2, hb1, hb2, hb3, hb4, hb5, hb6, fun τ => hc τ trivial,
    fun ex hm => ?_, hd1, hd2⟩
  obtain ⟨μ, hμ, hm'⟩ := hc (recordLocalTableS sl D prog progQ matC tagC RC C e x₀ ex hm) trivial
  refine ⟨μ, hμ, fun t => ?_⟩
  have h1 := hm' t
  simp only [recordLocalTableS] at h1
  rw [evc_recordLocalPolyS, evc_recordLocalPolyS_localPointS] at h1
  exact h1

end PrintedS

end SymPlGH.Paper.Section17
