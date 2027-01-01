module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QRoleValues
public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitEntries
public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.BlockKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainFramesL

/-!
# The strand matrices of the root, the counit and the plain roles as values of their letters

See Lemma 17.27. At every pair of strand coordinates the strand matrix of the root is the value of its
cup matrix (`root_atomMatAt_posVal`), that of the counit the value of its cap matrix when its tag reads the unit
transition (`counit_atomMatAt_posVal`); the strand matrix of a line swap read at its faces is its gate times the sign of
its crossings times the value of its letter (`swap_atomMatAtP_posVal`), and that of a collected block its gate times
the value of its letters (`block_atomMatAtP_posVal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} [NeZero n] {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- **The strand matrix of the root is the value of its cup matrix** at every pair of strand coordinates, when its
letter is the graded letter at the unit transition of the cup matrix. -/
theorem root_atomMatAt_posVal (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs)
    (l : J₀) (U : Matrix (Fin n) (Fin n) Lp.K) (hplain : plainML .rootU l = gradedL crd (moveL 1 1 U))
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root)))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon .root), refs) y x =
      posVal (rootCond crd) (rootPos crd) (fun _ => U) (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) := by
  classical
  have hy : (toListS (sOf ρ) _ y).length = 2 := by
    rw [length_toListS, root_output ρ]
    simp [strandLen, sOf_even]
  have hx : toListS (sOf ρ) _ x = [] := List.eq_nil_of_length_eq_zero (by
    rw [length_toListS, root_input ρ]
    rfl)
  obtain ⟨y₀, y₁, hy'⟩ := list_eq_of_length_two hy
  rw [root_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj t refs l y x y₀ y₁ hy' hx,
    hplain, gradedL_moveL_any, hy', hx]
  unfold posVal rootCond rootPos
  simp only [crdAt, List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true, Fin.prod_univ_one]
  exact if_congr and_comm rfl rfl

/-- **The strand matrix of the counit is the value of its cap matrix** at every pair of strand coordinates when its
tag reads the unit transition, and zero otherwise. -/
theorem counit_atomMatAt_posVal (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (t : Fin kt → Fin d)
    (refs : TagRefs) (l : J₀)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit)))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon .counit), refs) y x =
      posVal (fun ys xs => tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1 = 1 ∧ CounitCond crd ys xs)
        (counitPos crd)
        (fun _ => frL .counitU (refConfig (List.ofFn t, List.ofFn t) refs).1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.1 (refConfig (List.ofFn t, List.ofFn t) refs).2.2 l)
        (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) := by
  classical
  have hy : toListS (sOf ρ) _ y = [] := List.eq_nil_of_length_eq_zero (by
    rw [length_toListS, counit_output ρ]
    rfl)
  have hx : (toListS (sOf ρ) _ x).length = 2 := by
    rw [length_toListS, counit_input ρ]
    simp [strandLen, sOf_even]
  obtain ⟨x₀, x₁, hx'⟩ := list_eq_of_length_two hx
  rw [counit_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj t refs l y x x₀ x₁ hy hx',
    hy, hx']
  unfold counitLetter cfgL
  by_cases hg : tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1 = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg), gradedL_moveL_any]
    unfold posVal CounitCond counitPos
    simp only [hg, true_and, frAt, crdAt, List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true,
      Fin.prod_univ_one]
    exact if_congr and_comm rfl rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hg), Matrix.zero_apply]
    unfold posVal
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hg h.1)]

/-- **The strand matrix of a line swap read at its faces is its gate times the sign of its crossings times the value
of its letter** at every pair of strand coordinates, when its letter keeps the transitions with the matrices `Mg`,
the readers it reads are diagonal, those of the second line vanish off the unit transition and those of the lines
admit only the strands `cs` of the lines at the labels. -/
theorem swap_atomMatAtP_posVal (hinj : ∀ k, roleOf (ρ.coupon k) = k) (ℓ ℓ' : LineLetter N) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) (Mg : G → Fin 1 → Matrix (Fin n) (Fin n) Lp.K)
    (hPl : plainML (.swap ℓ ℓ') l = gradedL crd (blockL id fun h => Mg h 0))
    (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag)
    (hLT : ∀ (j : Fin 4) v h l', h ≠ 1 → frRL (.reader (ρ.letter (.ofLine ℓ')) j) v h l' = 0)
    (cs : LineLetter N → J₀ → Fin sd × Fin sd)
    (hL : ∀ m v l' z, (rdDiag crd frRL (.reader (ρ.letter (.ofLine m)) ⟨0, by norm_num⟩) v l' z ≠ 0 →
      z = (cs m l').1) ∧ (rdDiag crd frRL (.reader (ρ.letter (.ofLine m)) ⟨1, by norm_num⟩) v l' z ≠ 0 →
      z = (cs m l').2))
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))) :
    atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) y x =
      swapGate ρ lineR crd frRL ℓ ℓ' t refs l (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) *
        (swapSg par (toListS (sOf ρ) _ x) *
          posVal (SwapCond crd 1 (cs ℓ l).1 (cs ℓ l).2 (cs ℓ' (lineR ℓ l)).2) (swapPos crd) (Mg 1)
            (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x)) := by
  have hy : (toListS (sOf ρ) _ y).length = 4 := by
    rw [length_toListS, swap_output ρ]
    simp [strandLen, sOf_ofLine]
  have hx : (toListS (sOf ρ) _ x).length = 4 := by
    rw [length_toListS, swap_input ρ]
    simp [strandLen, sOf_ofLine]
  rw [atomMatAtP_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.swap ℓ ℓ') t refs l y x,
    ← swapVal_eq_posVal ρ lineR crd frRL plainML par ℓ ℓ' t refs l Mg hPl hLT cs hL _ _ hy hx]
  obtain ⟨y₀, y₁, y₂, y₃, hy'⟩ := list_eq_of_length_four hy
  obtain ⟨x₀, x₁, x₂, x₃, hx'⟩ := list_eq_of_length_four hx
  rw [hy', hx']
  exact swapProgram_kern_four ρ tagTr lineR trXL crd frL frRL frSh plainML par ℓ ℓ' t refs l hRd y₀ y₁ y₂ y₃ x₀ x₁ x₂ x₃

omit [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] [CommGroup G] [Fintype G] [DecidableEq G] [NeZero d]
  [NeZero n] in
/-- The output strands of a collected block are two per line and two of `A`. -/
theorem block_strandLen (w : W) :
    strandLen (sOf ρ) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))) =
      2 * (ρ.words w).length + 2 := by
  have h2 : ∀ L : List (LineLetter N),
      (L.map fun ℓ => sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ))).sum = 2 * L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.map_cons, List.sum_cons, ih, sOf_ofLine, List.length_cons]
      ring
  rw [block_output ρ w, strandLen, List.map_append, List.map_map, List.sum_append,
    show (sOf ρ ∘ fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) =
      fun ℓ => sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)) from rfl, h2]
  simp [sOf_even]

/-- **The strand matrix of a collected block read at its faces is its gate times the value of its letters** at every
pair of strand coordinates, when its letters keep the transitions with the matrices `Mg`, its grade readers of `A`
vanish off the transition of the tag, its reader letters are diagonal and its cups admit only the strands of the
lines. -/
theorem block_atomMatAtP_posVal (hinj : ∀ k, roleOf (ρ.coupon k) = k) (w : W) {kt : ℕ} (t : Fin kt → Fin d)
    (refs : TagRefs) (l : J₀)
    (cL : ∀ ℓ : LineLetter N, J₀ → Fin (strandDim (d := sd) (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ))))
    (Mg : G → Fin 2 → Matrix (Fin n) (Fin n) Lp.K)
    (hPl : ∀ j, plainML (.blockA (ρ.coupon (.block w)) j) l = gradedL crd (blockL id fun h => Mg h j))
    (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag)
    (hRA : ∀ (j : Fin 4) v h, h ≠ tagTr v → frRL (.gradeReader (ρ.letter .even) j) v h l = 0)
    (hcup : ∀ (l' : J₀) ℓ y x, plainML (.lineCup ℓ) l' y x ≠ 0 →
      [x, y] = digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)) (cL ℓ l'))
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w))))) :
    atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) y x =
      blockGate ρ lineR crd frRL plainML cL w t refs l (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) *
        (1 * posVal (BlockCond crd (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1) (blockCodes ρ lineR cL w l))
          (blockPos crd (2 * (ρ.words w).length)) (Mg (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1))
          (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x)) := by
  have hy : (toListS (sOf ρ) _ y).length = 2 * (ρ.words w).length + 2 := by
    rw [length_toListS, block_strandLen]
  have hx : (toListS (sOf ρ) _ x).length = 2 := by
    rw [length_toListS, block_input ρ]
    simp [strandLen, sOf_even]
  rw [atomMatAtP_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.block w) t refs l y x]
  exact blockProgram_kern_eq_posVal ρ tagTr lineR trXL crd frL frRL frSh plainML par cL w t refs l Mg hPl hRd hRA hcup _ _
    hy hx

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
