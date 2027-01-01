module

public import SymPlGH.Paper.Section15StepsSymmetryCDualsFamily
public import SymPlGH.Paper.Section15StepsSymmetryCInstanceWords
public import SymPlGH.Paper.Section15GradeZeroStringBank
public import SymPlGH.Paper.Section15GradeZeroEmbedding

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii): the cups of the letters with the numbering adjoined are images of maps of `𝔉₀`

For the string `X` of copies of one fine class and their duals with the dual flags `δ`, the dual string `X̄` is the
reversed string of the dual letters. The cups `Σ_x x ⊗ x̄` of `X X̄` and `Σ_x x̄ ⊗ x` of `X̄ X` (`sideCupStr`,
`sideCupDStr`) are nested cups of the letters: the cup of the first letter of `X` and the last letter of `X̄` around
the cup of the rest, and the cup of the last letter of `X̄` and the first letter of `X` inside the cup of the rest.
So they are maps of `𝔉₁` (`fineMap_sideCupStr`, `fineMap_sideCupDStr`). Cut by the anchored projections
`P_X ⊗ P_X̄` and `P_X̄ ⊗ P_X`, they give the cups and caps of the letters with the numbering adjoined (`famCupM_eq`,
`famCapM_eq`), for every numbering adjoined; so these are maps between the words that have lifts
(`isF0WordMap_famCupM`, `isF0WordMap_famCapM`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.Section15Steps.NumberedCalculus
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.CopyPartition
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Coordinates

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

variable {d}

theorem strCast_comp {A B C : List FineLetter} (h : A = B) (h' : B = C) (h'' : A = C) (z : stringWire d A) :
    strCast d h' (strCast d h z) = strCast d h'' z := by
  subst h; subst h'; rfl

theorem strCast_pair (l : FineLetter) {A B : List FineLetter} (h : l :: A = l :: B) (z : fineWire d l.1)
    (t : stringWire d A) :
    strCast d h ((z, t) : stringWire d (l :: A)) = ((z, strCast d (List.cons.inj h).2 t) : stringWire d (l :: B)) := by
  obtain rfl := (List.cons.inj h).2
  rfl

theorem strCast_append_right (A : List FineLetter) {B B' : List FineLetter} (h : B = B')
    (h' : A ++ B = A ++ B') (z : stringWire d (A ++ B)) :
    stringAppendEquiv d A B' (strCast d h' z) = ((stringAppendEquiv d A B z).1, strCast d h (stringAppendEquiv d A B z).2) := by
  subst h; rfl

theorem strCast_append_left {A A' : List FineLetter} (B : List FineLetter) (h : A = A')
    (h' : A ++ B = A' ++ B) (z : stringWire d (A ++ B)) :
    stringAppendEquiv d A' B (strCast d h' z) = (strCast d h (stringAppendEquiv d A B z).1, (stringAppendEquiv d A B z).2) := by
  subst h; rfl

/-- **The coordinates of a juxtaposition of three strings, regrouped.** -/
theorem strCast_assoc : ∀ (A B C : List FineLetter) (h : A ++ (B ++ C) = A ++ B ++ C) (z : stringWire d (A ++ (B ++ C))),
    stringAppendEquiv d (A ++ B) C (strCast d h z) =
      ((stringAppendEquiv d A B).symm ((stringAppendEquiv d A (B ++ C) z).1,
        (stringAppendEquiv d B C (stringAppendEquiv d A (B ++ C) z).2).1),
        (stringAppendEquiv d B C (stringAppendEquiv d A (B ++ C) z).2).2)
  | [], B, C, h, z => rfl
  | l :: A, B, C, h, z => by
    obtain ⟨x, z⟩ := z
    have e := strCast_pair (d := d) l (A := A ++ (B ++ C)) (B := A ++ B ++ C) h x z
    rw [e]
    have ih := strCast_assoc A B C (List.cons.inj h).2 z
    erw [stringAppendEquiv_cons_apply (d := d) l (A ++ B) C x _, ih]
    rfl

/-- The regrouped coordinates, the other way. -/
theorem strCast_assoc' : ∀ (A B C : List FineLetter) (h : A ++ B ++ C = A ++ (B ++ C)) (z : stringWire d (A ++ B ++ C)),
    stringAppendEquiv d A (B ++ C) (strCast d h z) =
      ((stringAppendEquiv d A B (stringAppendEquiv d (A ++ B) C z).1).1,
        (stringAppendEquiv d B C).symm ((stringAppendEquiv d A B (stringAppendEquiv d (A ++ B) C z).1).2,
          (stringAppendEquiv d (A ++ B) C z).2))
  | [], B, C, h, z => by
    show ((), z) = ((), (stringAppendEquiv d B C).symm ((stringAppendEquiv d B C z).1, (stringAppendEquiv d B C z).2))
    simp
  | l :: A, B, C, h, z => by
    obtain ⟨x, z⟩ := z
    have e := strCast_pair (d := d) l (A := A ++ B ++ C) (B := A ++ (B ++ C)) h x z
    rw [e]
    have ih := strCast_assoc' A B C (List.cons.inj h).2 z
    erw [stringAppendEquiv_cons_apply (d := d) l A (B ++ C) x _, ih]
    rfl

variable (b : Bool)

/-- **The coordinates of a juxtaposition of two strings of one side** are those of the juxtaposed string. -/
theorem strCast_sideAppend : ∀ (δ₁ δ₂ : List Bool) (h : sideString b (δ₁ ++ δ₂) = sideString b δ₁ ++ sideString b δ₂)
    (z : stringWire d (sideString b (δ₁ ++ δ₂))),
    stringAppendEquiv d (sideString b δ₁) (sideString b δ₂) (strCast d h z) = sideAppendEquiv d b δ₁ δ₂ z
  | [], δ₂, h, z => rfl
  | du :: δ₁, δ₂, h, z => by
    obtain ⟨x, z⟩ := z
    have e := strCast_pair (d := d) (b, du) (A := sideString b (δ₁ ++ δ₂))
      (B := sideString b δ₁ ++ sideString b δ₂) h x z
    rw [e]
    erw [stringAppendEquiv_cons_apply (d := d) (b, du) (sideString b δ₁) (sideString b δ₂) x _,
      strCast_sideAppend δ₁ δ₂ (List.cons.inj h).2 z]
    rfl

/-! ### The cups of a string of one side, nested -/

variable (d) in
/-- **The cup of a string of one side and its dual**, `Σ_x x ⊗ x̄` on `X X̄`. -/
def sideCupStr (δ : List Bool) :
    Matrix (stringWire d (sideString b δ ++ sideString b (revFlags δ))) (stringWire d []) ℂ :=
  Matrix.of fun z _ => eqCup (sideRev d b δ) (stringAppendEquiv d _ _ z) ()

variable (d) in
/-- **The cup of the dual of a string of one side and the string**, `Σ_x x̄ ⊗ x` on `X̄ X`. -/
def sideCupDStr (δ : List Bool) :
    Matrix (stringWire d (sideString b (revFlags δ) ++ sideString b δ)) (stringWire d []) ℂ :=
  Matrix.of fun z _ => eqCupD (sideRev d b δ) (stringAppendEquiv d _ _ z) ()

variable (d) in
/-- The cup of the dual of a letter and the letter. -/
def strCupRev (du : Bool) : Matrix (stringWire d [(b, !du), (b, du)]) (stringWire d []) ℂ :=
  Matrix.of fun y _ => if y.1 = y.2.1 then 1 else 0

variable (d) in
/-- **A cup around a vector**: the cup of a letter and its dual, with the vector `g` inserted between them. -/
def cupAroundSide (du : Bool) {W : List FineLetter} (g : Matrix (stringWire d W) (stringWire d []) ℂ) :
    Matrix (stringWire d ([(b, du)] ++ (W ++ [(b, !du)]))) (stringWire d []) ℂ :=
  (((1 : Matrix (stringWire d [(b, du)]) (stringWire d [(b, du)]) ℂ) ⊗ₖ
      ((g ⊗ₖ (1 : Matrix (stringWire d [(b, !du)]) (stringWire d [(b, !du)]) ℂ)).submatrix
        (stringAppendEquiv d W [(b, !du)]) (stringAppendEquiv d [] [(b, !du)]))).submatrix
    (stringAppendEquiv d [(b, du)] (W ++ [(b, !du)])) (stringAppendEquiv d [(b, du)] ([] ++ [(b, !du)])) :
      Matrix (stringWire d ([(b, du)] ++ (W ++ [(b, !du)]))) (stringWire d [(b, du), (b, !du)]) ℂ) *
    strCup d b du

variable (d) in
/-- **A cup inside a vector**: the cup of the dual of a letter and the letter, inserted into the vector `g` of
`W₁ W₂` between `W₁` and `W₂`. -/
def cupInside (du : Bool) {W₁ W₂ : List FineLetter} (g : Matrix (stringWire d (W₁ ++ W₂)) (stringWire d []) ℂ) :
    Matrix (stringWire d (W₁ ++ ([(b, !du), (b, du)] ++ W₂))) (stringWire d []) ℂ :=
  (((1 : Matrix (stringWire d W₁) (stringWire d W₁) ℂ) ⊗ₖ
      ((strCupRev d b du ⊗ₖ (1 : Matrix (stringWire d W₂) (stringWire d W₂) ℂ)).submatrix
        (stringAppendEquiv d [(b, !du), (b, du)] W₂) (stringAppendEquiv d [] W₂))).submatrix
    (stringAppendEquiv d W₁ ([(b, !du), (b, du)] ++ W₂)) (stringAppendEquiv d W₁ ([] ++ W₂)) :
      Matrix (stringWire d (W₁ ++ ([(b, !du), (b, du)] ++ W₂))) (stringWire d (W₁ ++ W₂)) ℂ) * g

theorem cupAroundSide_apply (du : Bool) {W : List FineLetter} (g : Matrix (stringWire d W) (stringWire d []) ℂ)
    (x : fineWire d b) (p : stringWire d W) (y : fineWire d b) (u : stringWire d []) :
    cupAroundSide d b du g ((x, (stringAppendEquiv d W [(b, !du)]).symm (p, (y, ()))) :
      stringWire d ((b, du) :: (W ++ [(b, !du)]))) u = (if x = y then 1 else 0) * g p () := by
  rw [cupAroundSide]
  erw [Matrix.mul_apply]
  let E : fineWire d b × fineWire d b ≃ stringWire d [(b, du), (b, !du)] :=
    { toFun := fun t => (t.1, (t.2, ())), invFun := fun j => (j.1, j.2.1), left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  refine (Fintype.sum_equiv E.symm _ (fun t : fineWire d b × fineWire d b =>
    (1 : Matrix (fineWire d b × Unit) (fineWire d b × Unit) ℂ) (x, ()) (t.1, ()) *
      ((g ⊗ₖ (1 : Matrix (fineWire d b × Unit) (fineWire d b × Unit) ℂ))
        (stringAppendEquiv d W [(b, !du)] ((stringAppendEquiv d W [(b, !du)]).symm (p, (y, ())))) ((), (t.2, ()))) *
        (if t.1 = t.2 then 1 else 0)) (fun j => rfl)).trans ?_
  rw [Equiv.apply_symm_apply]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']
  change g p () * (1 : Matrix (fineWire d b × Unit) (fineWire d b × Unit) ℂ) (y, ()) (x, ()) = _
  rw [Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

theorem cupInside_apply (du : Bool) {W₁ W₂ : List FineLetter} (g : Matrix (stringWire d (W₁ ++ W₂)) (stringWire d []) ℂ)
    (p : stringWire d W₁) (y x : fineWire d b) (r : stringWire d W₂) (u : stringWire d []) :
    cupInside d b du g ((stringAppendEquiv d W₁ ([(b, !du), (b, du)] ++ W₂)).symm
      (p, (stringAppendEquiv d [(b, !du), (b, du)] W₂).symm ((y, (x, ())), r))) u =
      (if y = x then 1 else 0) * g ((stringAppendEquiv d W₁ W₂).symm (p, r)) u := by
  rw [cupInside]
  erw [Matrix.mul_apply]
  refine (Fintype.sum_equiv (stringAppendEquiv d W₁ W₂).symm (fun t : stringWire d W₁ × stringWire d W₂ =>
    (1 : Matrix (stringWire d W₁) (stringWire d W₁) ℂ) (stringAppendEquiv d W₁ ([(b, !du), (b, du)] ++ W₂)
        ((stringAppendEquiv d W₁ ([(b, !du), (b, du)] ++ W₂)).symm
          (p, (stringAppendEquiv d [(b, !du), (b, du)] W₂).symm ((y, (x, ())), r)))).1
        (stringAppendEquiv d W₁ W₂ ((stringAppendEquiv d W₁ W₂).symm t)).1 *
      ((strCupRev d b du ⊗ₖ (1 : Matrix (stringWire d W₂) (stringWire d W₂) ℂ))
        (stringAppendEquiv d [(b, !du), (b, du)] W₂ (stringAppendEquiv d W₁ ([(b, !du), (b, du)] ++ W₂)
          ((stringAppendEquiv d W₁ ([(b, !du), (b, du)] ++ W₂)).symm
            (p, (stringAppendEquiv d [(b, !du), (b, du)] W₂).symm ((y, (x, ())), r)))).2)
        ((), (stringAppendEquiv d W₁ W₂ ((stringAppendEquiv d W₁ W₂).symm t)).2)) *
      g ((stringAppendEquiv d W₁ W₂).symm t) u) _ (fun t => rfl)).symm.trans ?_
  simp only [Equiv.apply_symm_apply]
  erw [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single (p, r)]
  · erw [Equiv.apply_symm_apply]
    change (1 : Matrix (stringWire d W₁) (stringWire d W₁) ℂ) p p *
      (strCupRev d b du ((y, (x, ())) : stringWire d [(b, !du), (b, du)]) () *
        (1 : Matrix (stringWire d W₂) (stringWire d W₂) ℂ) r r) * g ((stringAppendEquiv d W₁ W₂).symm (p, r)) u = _
    simp only [Matrix.one_apply_eq, one_mul, mul_one, strCupRev]
    rfl
  · intro t _ ht
    erw [Equiv.apply_symm_apply]
    change (1 : Matrix (stringWire d W₁) (stringWire d W₁) ℂ) p t.1 *
      (strCupRev d b du ((y, (x, ())) : stringWire d [(b, !du), (b, du)]) () *
        (1 : Matrix (stringWire d W₂) (stringWire d W₂) ℂ) r t.2) * g ((stringAppendEquiv d W₁ W₂).symm t) u = 0
    by_cases h1 : p = t.1
    · have h2 : r ≠ t.2 := fun h2 => ht (Prod.ext h1.symm h2.symm)
      simp [Matrix.one_apply, h2]
    · simp [Matrix.one_apply, h1]
  · simp

theorem sideCupStr_apply (δ : List Bool) (t : stringWire d (sideString b δ))
    (r : stringWire d (sideString b (revFlags δ))) (u : stringWire d []) :
    sideCupStr d b δ ((stringAppendEquiv d _ _).symm (t, r)) u = if sideRev d b δ t = r then 1 else 0 := by
  simp only [sideCupStr, Matrix.of_apply, Equiv.apply_symm_apply, eqCup]

theorem sideCupDStr_apply (δ : List Bool) (r : stringWire d (sideString b (revFlags δ)))
    (t : stringWire d (sideString b δ)) (u : stringWire d []) :
    sideCupDStr d b δ ((stringAppendEquiv d _ _).symm (r, t)) u = if r = sideRev d b δ t then 1 else 0 := by
  simp only [sideCupDStr, Matrix.of_apply, Equiv.apply_symm_apply, eqCupD]

theorem snocE_eq (δ : List Bool) (du : Bool) (r : stringWire d (sideString b (δ ++ [du]))) :
    snocE d b δ du r = ((sideAppendEquiv d b δ [du] r).1, (sideAppendEquiv d b δ [du] r).2.1) := rfl

theorem sideRev_cons_eq_iff (du : Bool) (δ : List Bool) (x : fineWire d b) (t : stringWire d (sideString b δ))
    (r : stringWire d (sideString b (revFlags δ ++ [!du]))) :
    @Eq (stringWire d (sideString b (revFlags δ ++ [!du])))
      (sideRev d b (du :: δ) ((x, t) : stringWire d (sideString b (du :: δ)))) r ↔
      sideRev d b δ t = (snocE d b (revFlags δ) (!du) r).1 ∧ x = (snocE d b (revFlags δ) (!du) r).2 := by
  have e : sideRev d b (du :: δ) ((x, t) : stringWire d (sideString b (du :: δ))) =
      (snocE d b (revFlags δ) (!du)).symm (sideRev d b δ t, x) := rfl
  rw [e]
  rw [Equiv.symm_apply_eq, Prod.ext_iff]

/-- **The cup of a string of one side with a first letter**: the cup of the first letter and its dual around the
cup of the rest. -/
theorem sideCupStr_cons (du : Bool) (δ : List Bool)
    (h : (b, du) :: (sideString b δ ++ sideString b (revFlags δ) ++ [(b, !du)]) =
      sideString b (du :: δ) ++ sideString b (revFlags (du :: δ))) :
    (cupAroundSide d b du (sideCupStr d b δ)).submatrix (strCast d h).symm id = sideCupStr d b (du :: δ) := by
  ext z u
  obtain ⟨x, z'⟩ : fineWire d b × stringWire d (sideString b δ ++ sideString b (revFlags δ ++ [!du])) := z
  have hB : sideString b δ ++ sideString b (revFlags δ ++ [!du]) =
      sideString b δ ++ (sideString b (revFlags δ) ++ [(b, !du)]) := by simp [List.map_append]
  have hA : sideString b δ ++ (sideString b (revFlags δ) ++ [(b, !du)]) =
      sideString b δ ++ sideString b (revFlags δ) ++ [(b, !du)] := (List.append_assoc _ _ _).symm
  have hC : sideString b (revFlags δ ++ [!du]) = sideString b (revFlags δ) ++ [(b, !du)] := by simp [List.map_append]
  set t := (stringAppendEquiv d (sideString b δ) (sideString b (revFlags δ ++ [!du])) z').1 with ht
  set r := (stringAppendEquiv d (sideString b δ) (sideString b (revFlags δ ++ [!du])) z').2 with hr
  have e1 : (strCast d h).symm ((x, z') : stringWire d (sideString b (du :: δ) ++ sideString b (revFlags (du :: δ)))) =
      ((x, strCast d (hB.trans hA) z') :
        stringWire d ((b, du) :: (sideString b δ ++ sideString b (revFlags δ) ++ [(b, !du)]))) := by
    rw [strCast_symm]
    exact strCast_pair (d := d) (b, du) (A := sideString b δ ++ sideString b (revFlags δ ++ [!du]))
      (B := sideString b δ ++ sideString b (revFlags δ) ++ [(b, !du)]) h.symm x z'
  have e3 : stringAppendEquiv d (sideString b (revFlags δ)) [(b, !du)] (strCast d hC r) =
      sideAppendEquiv d b (revFlags δ) [!du] r := strCast_sideAppend b (revFlags δ) [!du] hC r
  have e2 : stringAppendEquiv d (sideString b δ ++ sideString b (revFlags δ)) [(b, !du)]
      (strCast d hA (strCast d hB z')) =
      ((stringAppendEquiv d _ _).symm (t, (snocE d b (revFlags δ) (!du) r).1),
        (((snocE d b (revFlags δ) (!du) r).2, ()) : stringWire d [(b, !du)])) := by
    rw [strCast_assoc, strCast_append_right (sideString b δ) hC hB z', ← ht, ← hr, e3]
    rfl
  have e4 : strCast d (hB.trans hA) z' = (stringAppendEquiv d _ [(b, !du)]).symm
      ((stringAppendEquiv d _ _).symm (t, (snocE d b (revFlags δ) (!du) r).1),
        (((snocE d b (revFlags δ) (!du) r).2, ()) : stringWire d [(b, !du)])) := by
    rw [Equiv.eq_symm_apply, ← strCast_trans]
    exact e2
  show cupAroundSide d b du (sideCupStr d b δ) ((strCast d h).symm
    ((x, z') : stringWire d (sideString b (du :: δ) ++ sideString b (revFlags (du :: δ))))) u = _
  rw [e1, e4, cupAroundSide_apply]
  erw [sideCupStr_apply]
  have e5 : sideCupStr d b (du :: δ) ((x, z') : stringWire d (sideString b (du :: δ) ++ sideString b (revFlags (du :: δ)))) u =
      eqCup (sideRev d b (du :: δ)) (((x, t) : stringWire d (sideString b (du :: δ))), r) () := rfl
  refine Eq.trans ?_ e5.symm
  have key := sideRev_cons_eq_iff (d := d) b du δ x t r
  by_cases hk : @Eq (stringWire d (sideString b (revFlags δ ++ [!du])))
      (sideRev d b (du :: δ) ((x, t) : stringWire d (sideString b (du :: δ)))) r
  · obtain ⟨h1, h2⟩ := key.1 hk
    rw [if_pos h2, if_pos h1, mul_one]
    exact (if_pos hk).symm
  · refine Eq.trans ?_ (if_neg hk).symm
    by_cases h1 : sideRev d b δ t = (snocE d b (revFlags δ) (!du) r).1
    · have h2 : ¬ x = (snocE d b (revFlags δ) (!du) r).2 := fun h2 => hk (key.2 ⟨h1, h2⟩)
      rw [if_neg h2, zero_mul]
    · rw [if_neg h1, mul_zero]

/-- **The cup of the dual of a string of one side with a first letter and the string**: the cup of the dual of
the first letter and the letter inside the cup of the rest. -/
theorem sideCupDStr_cons (du : Bool) (δ : List Bool)
    (h : sideString b (revFlags δ) ++ ([(b, !du), (b, du)] ++ sideString b δ) =
      sideString b (revFlags (du :: δ)) ++ sideString b (du :: δ)) :
    (cupInside d b du (sideCupDStr d b δ)).submatrix (strCast d h).symm id = sideCupDStr d b (du :: δ) := by
  ext z' u
  have hC : sideString b (revFlags δ ++ [!du]) = sideString b (revFlags δ) ++ [(b, !du)] := by simp [List.map_append]
  have hA : sideString b (revFlags δ ++ [!du]) ++ (b, du) :: sideString b δ =
      sideString b (revFlags δ) ++ [(b, !du)] ++ (b, du) :: sideString b δ := by rw [hC]
  have hB : sideString b (revFlags δ) ++ [(b, !du)] ++ (b, du) :: sideString b δ =
      sideString b (revFlags δ) ++ ([(b, !du)] ++ (b, du) :: sideString b δ) := List.append_assoc _ _ _
  set r := (stringAppendEquiv d (sideString b (revFlags δ ++ [!du])) ((b, du) :: sideString b δ) z').1 with hr
  set w := (stringAppendEquiv d (sideString b (revFlags δ ++ [!du])) ((b, du) :: sideString b δ) z').2 with hw
  have e3 : stringAppendEquiv d (sideString b (revFlags δ)) [(b, !du)] (strCast d hC r) =
      sideAppendEquiv d b (revFlags δ) [!du] r := strCast_sideAppend b (revFlags δ) [!du] hC r
  have e1 : stringAppendEquiv d (sideString b (revFlags δ) ++ [(b, !du)]) ((b, du) :: sideString b δ)
      (strCast d hA z') = (strCast d hC r, w) :=
    strCast_append_left (d := d) ((b, du) :: sideString b δ) hC hA z'
  have e2 : stringAppendEquiv d (sideString b (revFlags δ)) ([(b, !du)] ++ (b, du) :: sideString b δ)
      (strCast d hB (strCast d hA z')) =
      ((sideAppendEquiv d b (revFlags δ) [!du] r).1,
        (stringAppendEquiv d [(b, !du)] ((b, du) :: sideString b δ)).symm ((sideAppendEquiv d b (revFlags δ) [!du] r).2, w)) := by
    rw [strCast_assoc', e1, e3]
  have e6 : (stringAppendEquiv d [(b, !du)] ((b, du) :: sideString b δ)).symm
      ((sideAppendEquiv d b (revFlags δ) [!du] r).2, w) =
      (stringAppendEquiv d [(b, !du), (b, du)] (sideString b δ)).symm
        (((snocE d b (revFlags δ) (!du) r).2, (w.1, ())), w.2) := rfl
  have e4 : (strCast d h).symm z' = (stringAppendEquiv d (sideString b (revFlags δ))
      ([(b, !du), (b, du)] ++ sideString b δ)).symm ((snocE d b (revFlags δ) (!du) r).1,
        (stringAppendEquiv d [(b, !du), (b, du)] (sideString b δ)).symm
          (((snocE d b (revFlags δ) (!du) r).2, (w.1, ())), w.2)) := by
    rw [strCast_symm, Equiv.eq_symm_apply, ← e6]
    refine Eq.trans ?_ e2
    exact congrArg (stringAppendEquiv d _ _) (strCast_comp hA hB h.symm z').symm
  show cupInside d b du (sideCupDStr d b δ) ((strCast d h).symm z') u = _
  rw [e4, cupInside_apply]
  erw [sideCupDStr_apply]
  have e5 : sideCupDStr d b (du :: δ) z' u =
      eqCupD (sideRev d b (du :: δ)) (r, ((w.1, w.2) : stringWire d (sideString b (du :: δ)))) () := rfl
  refine Eq.trans ?_ e5.symm
  have key := sideRev_cons_eq_iff (d := d) b du δ w.1 w.2 r
  by_cases hk : @Eq (stringWire d (sideString b (revFlags δ ++ [!du]))) r
      (sideRev d b (du :: δ) ((w.1, w.2) : stringWire d (sideString b (du :: δ))))
  · obtain ⟨h1, h2⟩ := key.1 hk.symm
    rw [if_pos h2.symm, if_pos h1.symm, one_mul]
    exact (if_pos hk).symm
  · refine Eq.trans ?_ (if_neg hk).symm
    by_cases h1 : (snocE d b (revFlags δ) (!du) r).1 = sideRev d b δ w.2
    · have h2 : ¬ (snocE d b (revFlags δ) (!du) r).2 = w.1 := fun h2 => hk (key.2 ⟨h1.symm, h2.symm⟩).symm
      rw [if_neg h2, zero_mul]
    · rw [if_neg h1, mul_zero]

/-! ### The cups cut by the parts of grade zero -/

/-- The cup cut by the parts of grade zero, on the string `X X̄`. -/
theorem juxtProj_mul_sideCupStr (δ : List Bool) :
    juxtProj d (sideString b δ) (sideString b (revFlags δ)) * sideCupStr d b δ =
      ((gradeZeroProj d (sideString b δ) ⊗ₖ gradeZeroProj d (sideString b (revFlags δ))) *
        eqCup (sideRev d b δ)).submatrix (stringAppendEquiv d _ _) id := by
  have e : sideCupStr d b δ = (eqCup (sideRev d b δ)).submatrix (stringAppendEquiv d _ _) id := by ext z u; rfl
  rw [e, juxtProj]
  ext z u
  erw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv (stringAppendEquiv d _ _) _ _ (fun w => rfl)

/-- The cup of the dual cut by the parts of grade zero, on the string `X̄ X`. -/
theorem juxtProj_mul_sideCupDStr (δ : List Bool) :
    juxtProj d (sideString b (revFlags δ)) (sideString b δ) * sideCupDStr d b δ =
      ((gradeZeroProj d (sideString b (revFlags δ)) ⊗ₖ gradeZeroProj d (sideString b δ)) *
        eqCupD (sideRev d b δ)).submatrix (stringAppendEquiv d _ _) id := by
  have e : sideCupDStr d b δ = (eqCupD (sideRev d b δ)).submatrix (stringAppendEquiv d _ _) id := by ext z u; rfl
  rw [e, juxtProj]
  ext z u
  erw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv (stringAppendEquiv d _ _) _ _ (fun w => rfl)

/-- The coordinates of the word of two letters, read on the juxtaposition of their strings. -/
theorem stringAppendEquiv_wordString (A B : List FineLetter) (h : A ++ B = A ++ (B ++ [])) (x : stringWire d A)
    (y : stringWire d B) :
    stringAppendEquiv d A B ((strCast d h).symm ((stringAppendEquiv d A (B ++ [])).symm
      (x, (stringAppendEquiv d B []).symm (y, ())))) = (x, y) := by
  have h' : B = B ++ [] := (List.append_nil B).symm
  have e1 : (stringAppendEquiv d B []).symm (y, ()) = strCast d h' y := by
    rw [Equiv.symm_apply_eq, stringAppendEquiv_nil, strCast_comp h' (List.append_nil B) rfl]
    rfl
  have e2 : (stringAppendEquiv d A (B ++ [])).symm (x, strCast d h' y) =
      strCast d (congrArg (A ++ ·) h') ((stringAppendEquiv d A B).symm (x, y)) :=
    (stringAppendEquiv_cast_right d A h' x y).symm
  rw [e1, e2, strCast_symm, strCast_comp _ h.symm rfl]
  exact Equiv.apply_symm_apply _ _

/-- The part projection of a word of two letters, on the coordinates of the two letters. -/
theorem wordPartProj_two (a c : Bool × List Bool) :
    wordPartProj d [a, c] = (famProj d a ⊗ₖ famProj d c).submatrix (wordPairEquiv d a c) (wordPairEquiv d a c) := by
  ext ⟨x, y, u⟩ ⟨x', y', u'⟩
  show famProj d a x x' * (famProj d c y y' * (1 : Matrix Unit Unit ℂ) u u') = famProj d a x x' * famProj d c y y'
  rw [show (1 : Matrix Unit Unit ℂ) u u' = 1 from Matrix.one_apply_eq (), mul_one]

/-- The cut cup is fixed by the parts of grade zero. -/
theorem proj_mul_cutCup (a : Bool × List Bool) :
    (gradeZeroProj d (sideString a.1 a.2) ⊗ₖ gradeZeroProj d (sideString a.1 (revFlags a.2))) * ((gradeZeroProj d (sideString a.1 a.2) ⊗ₖ gradeZeroProj d (sideString a.1 (revFlags a.2))) * eqCup (sideRev d a.1 a.2)) =
      (gradeZeroProj d (sideString a.1 a.2) ⊗ₖ gradeZeroProj d (sideString a.1 (revFlags a.2))) * eqCup (sideRev d a.1 a.2) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, gradeZeroProj_idem, gradeZeroProj_idem]

/-- The cut cap is fixed by the parts of grade zero. -/
theorem cutCap_mul_proj (a : Bool × List Bool) :
    ((eqCupD (sideRev d a.1 a.2))ᴴ * (gradeZeroProj d (sideString a.1 (revFlags a.2)) ⊗ₖ gradeZeroProj d (sideString a.1 a.2))) * (gradeZeroProj d (sideString a.1 (revFlags a.2)) ⊗ₖ gradeZeroProj d (sideString a.1 a.2)) =
      (eqCupD (sideRev d a.1 a.2))ᴴ * (gradeZeroProj d (sideString a.1 (revFlags a.2)) ⊗ₖ gradeZeroProj d (sideString a.1 a.2)) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, gradeZeroProj_idem, gradeZeroProj_idem]

variable (F : NumFactor (famX d) (famProj d)) (E : NumCut F)

/-- **The cup of a letter with the numbering adjoined, on the coordinates of the two letters.** -/
theorem famCupM_eq (a : Bool × List Bool) :
    famCupM F E a = ((gradeZeroProj d (sideString a.1 a.2) ⊗ₖ gradeZeroProj d (sideString a.1 (revFlags a.2))) * eqCup (sideRev d a.1 a.2)).submatrix
      (wordPairEquiv d a (famConj a)) id := by
  rw [← eqCupT_gradeZeroProj d a.1 a.2]
  ext w u
  rfl

/-- **The cap of a letter with the numbering adjoined, on the coordinates of the two letters.** -/
theorem famCapM_eq (a : Bool × List Bool) :
    famCapM F E a = ((eqCupD (sideRev d a.1 a.2))ᴴ * (gradeZeroProj d (sideString a.1 (revFlags a.2)) ⊗ₖ gradeZeroProj d (sideString a.1 a.2))).submatrix id
      (wordPairEquiv d (famConj a) a) := by
  rw [← eqCupT_gradeZeroProj d a.1 a.2]
  ext u w
  rfl

end Coordinates

section Maps

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

private theorem fineMap_castTarget {L A B : List FineLetter} (h : A = B) {g : Matrix (stringWire d A) (stringWire d L) ℂ}
    (hg : FineMap M d sort pc FP L A g) : FineMap M d sort pc FP L B (g.submatrix (strCast d h).symm id) := by
  subst h
  exact hg.of_eq (by ext; rfl)

/-- **The cup of the dual of a letter and the letter is a map of `𝔉₁`.** -/
theorem fineMap_strCupRev (b du : Bool) : FineMap M d sort pc FP [] [(b, !du), (b, du)] (strCupRev d b du) := by
  cases du
  · exact (FineMap.cup b true).of_eq (by ext y u; rfl)
  · exact (FineMap.cup b false).of_eq (by ext y u; rfl)

/-- **The cup of a string of one side and its dual is a map of `𝔉₁`**: nested cups of the letters. -/
theorem fineMap_sideCupStr (b : Bool) :
    ∀ δ : List Bool, FineMap M d sort pc FP [] (sideString b δ ++ sideString b (revFlags δ)) (sideCupStr d b δ)
  | [] => (FineMap.id []).of_eq (by ext u v; rfl)
  | du :: δ => by
    have h1 : FineMap M d sort pc FP [] ([(b, du)] ++ (sideString b δ ++ sideString b (revFlags δ) ++ [(b, !du)]))
        (cupAroundSide d b du (sideCupStr d b δ)) :=
      FineMap.comp (FineMap.cup b du) (FineMap.juxt (FineMap.id [(b, du)])
        (FineMap.juxt (fineMap_sideCupStr b δ) (FineMap.id [(b, !du)])))
    have h : (b, du) :: (sideString b δ ++ sideString b (revFlags δ) ++ [(b, !du)]) =
        sideString b (du :: δ) ++ sideString b (revFlags (du :: δ)) := by simp [revFlags, List.map_append]
    exact (fineMap_castTarget h h1).of_eq (sideCupStr_cons b du δ h)

/-- **The cup of the dual of a string of one side and the string is a map of `𝔉₁`**: nested cups of the letters. -/
theorem fineMap_sideCupDStr (b : Bool) :
    ∀ δ : List Bool, FineMap M d sort pc FP [] (sideString b (revFlags δ) ++ sideString b δ) (sideCupDStr d b δ)
  | [] => (FineMap.id []).of_eq (by ext u v; rfl)
  | du :: δ => by
    have h1 : FineMap M d sort pc FP [] (sideString b (revFlags δ) ++ ([(b, !du), (b, du)] ++ sideString b δ))
        (cupInside d b du (sideCupDStr d b δ)) :=
      FineMap.comp (fineMap_sideCupDStr b δ) (FineMap.juxt (FineMap.id (sideString b (revFlags δ)))
        (FineMap.juxt (fineMap_strCupRev b du) (FineMap.id (sideString b δ))))
    have h : sideString b (revFlags δ) ++ ([(b, !du), (b, du)] ++ sideString b δ) =
        sideString b (revFlags (du :: δ)) ++ sideString b (du :: δ) := by simp [revFlags, List.map_append]
    exact (fineMap_castTarget h h1).of_eq (sideCupDStr_cons b du δ h)

/-- **The cup of a letter with the numbering adjoined has a lift** (a map of `𝔉₀` between the words `∅` and
`X X̄`): it is the cup of the strings cut by the parts of grade zero, a map of `𝔉₁` (Lemma 15.44(iii)). -/
theorem isF0WordMap_famCupM (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (F : NumFactor (famX d) (famProj d)) (E : NumCut F) (a : Bool × List Bool) :
    IsF0WordMap M d sort pc FP [] [a, famConj a] (famCupM F E a) := by
  obtain ⟨b, δ⟩ := a
  have hn : sideString b δ ++ sideString b (revFlags δ) = sideString b δ ++ (sideString b (revFlags δ) ++ []) := by
    rw [List.append_nil]
  have hW : ((juxtProj d (sideString b δ) (sideString b (revFlags δ)) * sideCupStr d b δ).submatrix
      (strCast d hn).symm id).submatrix (wordStringEquiv d [(b, δ), famConj (b, δ)]) (wordStringEquiv d []) =
      famCupM F E (b, δ) := by
    rw [famCupM_eq, juxtProj_mul_sideCupStr]
    ext ⟨x, y, ⟨⟩⟩ u
    show ((gradeZeroProj d (sideString b δ) ⊗ₖ gradeZeroProj d (sideString b (revFlags δ))) * eqCup (sideRev d b δ))
        (stringAppendEquiv d (sideString b δ) (sideString b (revFlags δ)) ((strCast d hn).symm
          ((stringAppendEquiv d (sideString b δ) (sideString b (revFlags δ) ++ [])).symm
            (x, (stringAppendEquiv d (sideString b (revFlags δ)) []).symm (y, ()))))) u =
      ((gradeZeroProj d (sideString b δ) ⊗ₖ gradeZeroProj d (sideString b (revFlags δ))) * eqCup (sideRev d b δ))
        (x, y) u
    exact congrFun (congrArg _ (stringAppendEquiv_wordString _ _ hn x y)) u
  have hP : wordPartProj d [(b, δ), famConj (b, δ)] * famCupM F E (b, δ) = famCupM F E (b, δ) := by
    rw [wordPartProj_two, famCupM_eq]
    ext w u
    have key := congrFun (congrFun (congrArg (fun K => Matrix.submatrix K (wordPairEquiv d (b, δ) (famConj (b, δ))) id)
      (proj_mul_cutCup (d := d) (b, δ))) w) u
    erw [Matrix.mul_apply]
    exact (Fintype.sum_equiv (wordPairEquiv d (b, δ) (famConj (b, δ))) _ _ (fun v => rfl)).trans key
  refine ⟨(juxtProj d (sideString b δ) (sideString b (revFlags δ)) * sideCupStr d b δ).submatrix
    (strCast d hn).symm id, ?_, ?_, ?_⟩
  · exact fineMap_castTarget hn (FineMap.comp (fineMap_sideCupStr b δ)
      (FineMap.anchored _ _ (anchored_juxtProj xfer (sideString b δ) (sideString b (revFlags δ)))))
  · erw [hW, Matrix.mul_one, hP]
  · erw [hW, Matrix.mul_one, hP]

/-- **The cap of a letter with the numbering adjoined has a lift** (a map of `𝔉₀` between the words `X̄ X` and
`∅`): it is the adjoint of the cup of the strings `X̄ X` cut by the parts of grade zero, a map of `𝔉₁`
(Lemma 15.44(iii)). -/
theorem isF0WordMap_famCapM (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (F : NumFactor (famX d) (famProj d)) (E : NumCut F) (a : Bool × List Bool) :
    IsF0WordMap M d sort pc FP [famConj a, a] [] (famCapM F E a) := by
  obtain ⟨b, δ⟩ := a
  have hn : sideString b (revFlags δ) ++ sideString b δ = sideString b (revFlags δ) ++ (sideString b δ ++ []) := by
    rw [List.append_nil]
  have hadj : (eqCupD (sideRev d b δ))ᴴ * (gradeZeroProj d (sideString b (revFlags δ)) ⊗ₖ gradeZeroProj d (sideString b δ)) =
      ((gradeZeroProj d (sideString b (revFlags δ)) ⊗ₖ gradeZeroProj d (sideString b δ)) * eqCupD (sideRev d b δ))ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, gradeZeroProj_herm, gradeZeroProj_herm]
  have hW : ((juxtProj d (sideString b (revFlags δ)) (sideString b δ) * sideCupDStr d b δ).submatrix
      (strCast d hn).symm id)ᴴ.submatrix (wordStringEquiv d []) (wordStringEquiv d [famConj (b, δ), (b, δ)]) =
      famCapM F E (b, δ) := by
    rw [famCapM_eq, juxtProj_mul_sideCupDStr]
    ext u ⟨y, x, ⟨⟩⟩
    show star (((gradeZeroProj d (sideString b (revFlags δ)) ⊗ₖ gradeZeroProj d (sideString b δ)) *
        eqCupD (sideRev d b δ)) (stringAppendEquiv d (sideString b (revFlags δ)) (sideString b δ) ((strCast d hn).symm
          ((stringAppendEquiv d (sideString b (revFlags δ)) (sideString b δ ++ [])).symm
            (y, (stringAppendEquiv d (sideString b δ) []).symm (x, ()))))) u) =
      ((eqCupD (sideRev d b δ))ᴴ * (gradeZeroProj d (sideString b (revFlags δ)) ⊗ₖ gradeZeroProj d (sideString b δ)))
        u (y, x)
    rw [hadj]
    exact congrArg star (congrFun (congrArg _ (stringAppendEquiv_wordString _ _ hn y x)) u)
  have hP : famCapM F E (b, δ) * wordPartProj d [famConj (b, δ), (b, δ)] = famCapM F E (b, δ) := by
    rw [wordPartProj_two, famCapM_eq]
    ext u w
    have key := congrFun (congrFun (congrArg (fun K => Matrix.submatrix K id (wordPairEquiv d (famConj (b, δ)) (b, δ)))
      (cutCap_mul_proj (d := d) (b, δ))) u) w
    erw [Matrix.mul_apply]
    exact (Fintype.sum_equiv (wordPairEquiv d (famConj (b, δ)) (b, δ)) _ _ (fun v => rfl)).trans key
  refine ⟨((juxtProj d (sideString b (revFlags δ)) (sideString b δ) * sideCupDStr d b δ).submatrix
    (strCast d hn).symm id)ᴴ, ?_, ?_, ?_⟩
  · exact FineMap.adjoint (fineMap_castTarget hn (FineMap.comp (fineMap_sideCupDStr b δ)
      (FineMap.anchored _ _ (anchored_juxtProj xfer (sideString b (revFlags δ)) (sideString b δ)))))
  · erw [hW, Matrix.one_mul, hP]
  · erw [hW, Matrix.one_mul, hP]

end Maps

end SymPlGH.Paper.Section15Steps
