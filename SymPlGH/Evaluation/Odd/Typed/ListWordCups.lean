module

public import SymPlGH.Evaluation.Odd.Typed.ListWords
public import SymPlGH.Evaluation.Frames.WordIntertwine

/-!
# Nested cups and mirrors on the typed words of lists (Section 44)

Theorem 43.4,
Lemma 15.6 (the cups of the charge objects `V_(s,u)`, `V_(s,-u)`).

On the typed words of lists of letters (`lstWord`):

* `lstDual`, `lstDualRev`: the dual letter (the same shore, the opposite current) and the reversed list of the duals;
* `lstNestCup`, `isPaletteMap_lstNestCup`: **the nested coordinate cup** on the reversed duals of a list followed by
  the list, one exactly when the colours of the first part are those of the second reversed: the cups of the letters
  inserted one inside the other;
* `lstMirror`, `isPaletteMap_lstMirror`, `lstMirror_apply`: **the mirror of a state**, `w ↦ conj (S (w reversed))` on
  the reversed duals: the adjoint of the state closed by the nested cup;
* `lstColours_surj`, `sum_lstColours_indicator`: every colour list of the right length is read by one coordinate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Typed

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}

/-- The dual letter: the same shore and the opposite current. -/
def lstDual (a : Letter R) : Letter R := (a.1, -a.2)

/-- The reversed list of the dual letters of a list. -/
def lstDualRev (l : List (Letter R)) : List (Letter R) := (l.map lstDual).reverse

/-- The reversed dual of `a :: l` is the reversed dual of `l` followed by the dual of `a`. -/
theorem lstDualRev_cons (a : Letter R) (l : List (Letter R)) :
    lstDualRev (a :: l) = lstDualRev l ++ [lstDual a] := by
  simp [lstDualRev]

/-- The reversed dual list has the length of the list. -/
theorem length_lstDualRev (l : List (Letter R)) : (lstDualRev l).length = l.length := by
  simp [lstDualRev]

/-- **Every colour list of the length of a list is read by a coordinate** of its typed word. -/
theorem lstColours_surj : ∀ (l : List (Letter R)) (c : List (Fin q)), c.length = l.length →
    ∃ w : Index (fun _ : Letter R => q) (lstWord l), lstColours l w = c
  | [], c, h => ⟨(), (List.eq_nil_of_length_eq_zero h).symm⟩
  | _ :: _, [], h => absurd h (by simp)
  | _ :: l, x :: c, h => by
    obtain ⟨w, hw⟩ := lstColours_surj l c (by simpa using h)
    exact ⟨(x, w), by rw [lstColours_cons, hw]⟩

/-- **A sum against the indicator of a colour list** reads one coordinate. -/
theorem sum_lstColours_indicator (l : List (Letter R)) (c : List (Fin q)) (hc : c.length = l.length)
    (F : List (Fin q) → ℂ) :
    ∑ w : Index (fun _ : Letter R => q) (lstWord l), (if c = lstColours l w then (1 : ℂ) else 0) * F (lstColours l w) =
      F c := by
  obtain ⟨w₀, hw₀⟩ := lstColours_surj l c hc
  rw [Finset.sum_eq_single_of_mem w₀ (Finset.mem_univ _) fun w _ hw => by
    rw [ite_eq_right fun h => hw (lstColours_injective l (h.symm.trans hw₀.symm)), zero_mul]]
  rw [hw₀, ite_eq_left rfl, one_mul]

/-! ### Identity matrices beside permutations -/

/-- The Kronecker product of the identity with a permutation matrix is the permutation matrix of
    the product equivalence. -/
alias lstOne_kron_ofEquiv := SymPlGH.Evaluation.Frames.WordOpening.one_kronecker_ofEquiv

/-- The Kronecker product of a permutation matrix with the identity is the permutation matrix of
    the product equivalence. -/
alias lstOfEquiv_kron_one := SymPlGH.Evaluation.Frames.WordOpening.ofEquiv_kronecker_one

/-! ### The nested cup -/

/-- **The nested coordinate cup** of a list of letters: the state on the reversed duals followed by the list, one
exactly when the colours of the first part are those of the second reversed. -/
def lstNestCup (l : List (Letter R)) :
    Matrix (Index (fun _ : Letter R => q) (lstWord (lstDualRev l)) × Index (fun _ : Letter R => q) (lstWord l))
      Unit ℂ :=
  Matrix.of fun w _ => if lstColours (lstDualRev l) w.1 = (lstColours l w.2).reverse then 1 else 0

/-- The insertion of the cup of a letter between the two parts of a state. -/
def lstCupInsert (D l : List (Letter R)) :
    Matrix (Index (fun _ : Letter R => q) (lstWord D) × ((Fin q × Fin q) × Index (fun _ : Letter R => q) (lstWord l)))
      (Index (fun _ : Letter R => q) (lstWord D) × Index (fun _ : Letter R => q) (lstWord l)) ℂ :=
  (1 : Matrix (Index (fun _ : Letter R => q) (lstWord D)) (Index (fun _ : Letter R => q) (lstWord D)) ℂ) ⊗ₖ
    (((Matrix.of fun yy (_ : Unit) => if yy.1 = yy.2 then (1 : ℂ) else 0 : Matrix (Fin q × Fin q) Unit ℂ) ⊗ₖ
      (1 : Matrix (Index (fun _ : Letter R => q) (lstWord l)) (Index (fun _ : Letter R => q) (lstWord l)) ℂ)) *
      ofEquiv (Equiv.uniqueProd (Index (fun _ : Letter R => q) (lstWord l)) Unit).symm)

/-- Entry formula for inserting a coordinate cup into a list word: a product of Kronecker deltas. -/
theorem lstCupInsert_apply (D l : List (Letter R)) (x x' : Index (fun _ : Letter R => q) (lstWord D))
    (c₁ c₂ : Fin q) (y y' : Index (fun _ : Letter R => q) (lstWord l)) :
    lstCupInsert D l (x, ((c₁, c₂), y)) (x', y') =
      (if x = x' then 1 else 0) * ((if c₁ = c₂ then 1 else 0) * (if y = y' then 1 else 0)) := by
  rw [lstCupInsert, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ofEquiv]
  congr 1

/-- The cup of a letter inserted between the two parts of a state is a palette map. -/
theorem isPaletteMap_lstCupInsert (T : ThetaData R emb) (D l : List (Letter R)) (a : Letter R) :
    IsPaletteMap emb (X := .tensor (lstWord D) (lstWord l))
      (Y := .tensor (lstWord D) (.tensor (.tensor (.letter (lstDual a)) (.letter a)) (lstWord l)))
      (lstCupInsert D l) := by
  have hcup := isPaletteMap_cup (emb := emb) T a.1 (-a.2)
  rw [neg_neg] at hcup
  have hL : IsPaletteMap emb (X := lstWord l) (Y := .tensor .empty (lstWord l))
      (ofEquiv (Equiv.uniqueProd (Index (fun _ : Letter R => q) (lstWord l)) Unit).symm) := by
    have h := isPaletteMap_read' emb (Diagram.adjoint (Diagram.unitL (lstWord l)))
    rwa [show (typedAlphabet R emb).read' (Diagram.adjoint (Diagram.unitL (lstWord l))) =
      (ofEquiv (Equiv.uniqueProd (Index (fun _ : Letter R => q) (lstWord l)) Unit))ᴴ from rfl, ofEquiv_adj] at h
  exact (isPaletteMap_one (emb := emb) (lstWord D)).tensor (hL.comp (hcup.tensor (isPaletteMap_one (lstWord l))))

/-- The regrouping of the inserted cup: the dual letter joins the first part, the letter the second. -/
def lstCupRegroup (l : List (Letter R)) (a : Letter R) :
    Index (fun _ : Letter R => q) (lstWord (lstDualRev l)) ×
        ((Fin q × Fin q) × Index (fun _ : Letter R => q) (lstWord l)) ≃
      Index (fun _ : Letter R => q) (lstWord (lstDualRev (a :: l))) ×
        Index (fun _ : Letter R => q) (lstWord (a :: l)) :=
  ((((Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc (Fin q) (Fin q) _)).trans
    (Equiv.prodAssoc _ (Fin q) (Fin q × _)).symm).trans
      (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.prodUnique (Fin q) Unit).symm) (Equiv.refl _))).trans
        (Equiv.prodCongr (lstAppend (lstDualRev l) [lstDual a]).symm (Equiv.refl _))).trans
          (Equiv.prodCongr (lstCast (lstDualRev_cons a l).symm) (Equiv.refl _))

/-- The regrouping is a palette map: associators, a unitor, the join of a concatenation and an identification of
equal lists. -/
theorem isPaletteMap_lstCupRegroup (l : List (Letter R)) (a : Letter R) :
    IsPaletteMap emb (X := .tensor (lstWord (lstDualRev l)) (.tensor (.tensor (.letter (lstDual a)) (.letter a))
      (lstWord l))) (Y := .tensor (lstWord (lstDualRev (a :: l))) (lstWord (a :: l)))
      (ofEquiv (lstCupRegroup l a)) := by
  have h1 : IsPaletteMap emb (X := .tensor (lstWord (lstDualRev l))
      (.tensor (.tensor (.letter (lstDual a)) (.letter a)) (lstWord l)))
      (Y := .tensor (lstWord (lstDualRev l)) (.tensor (.letter (lstDual a)) (.tensor (.letter a) (lstWord l))))
      (ofEquiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc (Fin q) (Fin q) _))) := by
    have h := isPaletteMap_read' emb (Diagram.tensor (Diagram.id (lstWord (lstDualRev l)))
      (Diagram.assoc (.letter (lstDual a)) (.letter a) (lstWord l)))
    rwa [show (typedAlphabet R emb).read' (Diagram.tensor (Diagram.id (lstWord (lstDualRev l)))
        (Diagram.assoc (.letter (lstDual a)) (.letter a) (lstWord l))) =
      (1 : Matrix (Index (fun _ : Letter R => q) (lstWord (lstDualRev l)))
        (Index (fun _ : Letter R => q) (lstWord (lstDualRev l))) ℂ) ⊗ₖ
        ofEquiv (Equiv.prodAssoc (Fin q) (Fin q) (Index (fun _ : Letter R => q) (lstWord l))) from rfl,
      lstOne_kron_ofEquiv] at h
  have h2 : IsPaletteMap emb
      (X := .tensor (lstWord (lstDualRev l)) (.tensor (.letter (lstDual a)) (.tensor (.letter a) (lstWord l))))
      (Y := .tensor (.tensor (lstWord (lstDualRev l)) (.letter (lstDual a))) (.tensor (.letter a) (lstWord l)))
      (ofEquiv (Equiv.prodAssoc (Index (fun _ : Letter R => q) (lstWord (lstDualRev l))) (Fin q)
        (Fin q × Index (fun _ : Letter R => q) (lstWord l))).symm) := by
    have h := isPaletteMap_read' emb (Diagram.adjoint (Diagram.assoc (lstWord (lstDualRev l)) (.letter (lstDual a))
      (.tensor (.letter a) (lstWord l))))
    rwa [show (typedAlphabet R emb).read' (Diagram.adjoint (Diagram.assoc (lstWord (lstDualRev l))
        (.letter (lstDual a)) (.tensor (.letter a) (lstWord l)))) =
      (ofEquiv (Equiv.prodAssoc (Index (fun _ : Letter R => q) (lstWord (lstDualRev l))) (Fin q)
        (Fin q × Index (fun _ : Letter R => q) (lstWord l))))ᴴ from rfl, ofEquiv_adj] at h
  have h3 : IsPaletteMap emb
      (X := .tensor (.tensor (lstWord (lstDualRev l)) (.letter (lstDual a))) (.tensor (.letter a) (lstWord l)))
      (Y := .tensor (.tensor (lstWord (lstDualRev l)) (lstWord [lstDual a])) (.tensor (.letter a) (lstWord l)))
      (ofEquiv (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.prodUnique (Fin q) Unit).symm)
        (Equiv.refl (Fin q × Index (fun _ : Letter R => q) (lstWord l))))) := by
    have hU : IsPaletteMap emb (X := .letter (lstDual a)) (Y := lstWord [lstDual a])
        (ofEquiv (Equiv.prodUnique (Fin q) Unit).symm) := by
      have h := isPaletteMap_read' emb (Diagram.adjoint (Diagram.unitR (.letter (lstDual a))))
      rwa [show (typedAlphabet R emb).read' (Diagram.adjoint (Diagram.unitR (.letter (lstDual a)))) =
        (ofEquiv (Equiv.prodUnique (Fin q) Unit))ᴴ from rfl, ofEquiv_adj] at h
    have h := ((isPaletteMap_one (emb := emb) (lstWord (lstDualRev l))).tensor hU).tensor
      (isPaletteMap_one (emb := emb) (.tensor (.letter a) (lstWord l)))
    rwa [lstOne_kron_ofEquiv, lstOfEquiv_kron_one] at h
  have h4 : IsPaletteMap emb
      (X := .tensor (.tensor (lstWord (lstDualRev l)) (lstWord [lstDual a])) (.tensor (.letter a) (lstWord l)))
      (Y := .tensor (lstWord (lstDualRev l ++ [lstDual a])) (.tensor (.letter a) (lstWord l)))
      (ofEquiv (Equiv.prodCongr (lstAppend (lstDualRev l) [lstDual a]).symm
        (Equiv.refl (Fin q × Index (fun _ : Letter R => q) (lstWord l))))) := by
    have h := (isPaletteMap_lstAppend_symm (emb := emb) (lstDualRev l) [lstDual a]).tensor
      (isPaletteMap_one (emb := emb) (.tensor (.letter a) (lstWord l)))
    rwa [lstOfEquiv_kron_one] at h
  have h5 : IsPaletteMap emb
      (X := .tensor (lstWord (lstDualRev l ++ [lstDual a])) (.tensor (.letter a) (lstWord l)))
      (Y := .tensor (lstWord (lstDualRev (a :: l))) (.tensor (.letter a) (lstWord l)))
      (ofEquiv (Equiv.prodCongr (lstCast (q := q) (lstDualRev_cons a l).symm)
        (Equiv.refl (Fin q × Index (fun _ : Letter R => q) (lstWord l))))) := by
    have h := (isPaletteMap_lstCast (emb := emb) (q := q) (lstDualRev_cons a l).symm).tensor
      (isPaletteMap_one (emb := emb) (.tensor (.letter a) (lstWord l)))
    rwa [lstOfEquiv_kron_one] at h
  have h := (((h1.comp h2).comp h3).comp h4).comp h5
  rwa [ofEquiv_trans, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans] at h

/-- Entry formula for the inverse of the regrouping used to insert a cup at the head of a list
    word. -/
theorem lstCupRegroup_symm_apply (l : List (Letter R)) (a : Letter R)
    (u : Index (fun _ : Letter R => q) (lstWord (lstDualRev (a :: l)))) (c : Fin q)
    (y : Index (fun _ : Letter R => q) (lstWord l)) :
    (lstCupRegroup l a).symm (u, (c, y)) =
      ((lstAppend (lstDualRev l) [lstDual a] ((lstCast (lstDualRev_cons a l).symm).symm u)).1,
        (((lstAppend (lstDualRev l) [lstDual a] ((lstCast (lstDualRev_cons a l).symm).symm u)).2.1, c), y)) := by
  rfl

/-- The step of the nested cup on colour lists. -/
theorem nestCup_list_step {α : Type} (X Y : List α) (c₁ c : α) (hlen : X.length = Y.length) :
    (X ++ [c₁] = (c :: Y).reverse) ↔ (X = Y.reverse ∧ c₁ = c) := by
  rw [List.reverse_cons]
  constructor
  · intro e
    have h := List.append_inj e (by rw [hlen, List.length_reverse])
    exact ⟨h.1, by simpa using h.2⟩
  · rintro ⟨h₁, rfl⟩
    rw [h₁]

/-- **The nested coordinate cup is a palette map**: the cups of the letters inserted one inside the other. -/
theorem isPaletteMap_lstNestCup (T : ThetaData R emb) : ∀ l : List (Letter R),
    IsPaletteMap emb (X := .empty) (Y := .tensor (lstWord (lstDualRev l)) (lstWord l)) (lstNestCup l)
  | [] => by
    have h := isPaletteMap_read' emb (Diagram.adjoint (Diagram.unitL (.empty : Word (Letter R))))
    refine IsPaletteMap.of_eq h ?_
    ext ⟨u, v⟩ w
    change (if lstColours (lstDualRev ([] : List (Letter R))) u = (lstColours [] v).reverse then (1 : ℂ) else 0) =
      (ofEquiv (Equiv.uniqueProd Unit Unit))ᴴ (u, v) w
    rw [ofEquiv_adj, ofEquiv_apply]
    have h1 : lstColours (lstDualRev ([] : List (Letter R))) u = (lstColours [] v).reverse :=
      (List.eq_nil_of_length_eq_zero (by rw [length_lstColours, length_lstDualRev]; rfl)).trans rfl
    rw [ite_eq_left h1]
    exact (ite_eq_left (Prod.ext (Subsingleton.elim (α := Unit) _ _) (Subsingleton.elim (α := Unit) _ _))).symm
  | a :: l => by
    have H := (((isPaletteMap_lstNestCup T l).comp (isPaletteMap_lstCupInsert T (lstDualRev l) l a)).comp
      (isPaletteMap_lstCupRegroup (emb := emb) l a))
    refine IsPaletteMap.of_eq H ?_
    ext ⟨u, c, y⟩ ⟨⟩
    rw [ofEquiv_mul, Matrix.submatrix_apply, lstCupRegroup_symm_apply, Matrix.mul_apply]
    set p := lstAppend (lstDualRev l) [lstDual a] ((lstCast (lstDualRev_cons a l).symm).symm u) with hp
    obtain ⟨x, c₁, ⟨⟩⟩ := p
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x (fun x' _ hx' => Finset.sum_eq_zero fun y' _ => by
        rw [lstCupInsert_apply, ite_eq_right (Ne.symm hx'), zero_mul, zero_mul]) (by simp),
      Finset.sum_eq_single y (fun y' _ hy' => by
        rw [lstCupInsert_apply, ite_eq_right (Ne.symm hy'), mul_zero, mul_zero, zero_mul]) (by simp),
      lstCupInsert_apply, ite_eq_left rfl, ite_eq_left rfl, one_mul, mul_one]
    have hu : lstColours (lstDualRev (a :: l)) u = lstColours (lstDualRev l) x ++ [c₁] := by
      rw [← lstColours_lstCast_symm (lstDualRev_cons a l).symm u, lstColours_append, ← hp]
      rfl
    have hlen : (lstColours (lstDualRev l) x).length = (lstColours l y).length := by
      rw [length_lstColours, length_lstColours, length_lstDualRev]
    have key := nestCup_list_step (lstColours (lstDualRev l) x) (lstColours l y) c₁ c hlen
    show (if lstColours (lstDualRev (a :: l)) u = (c :: lstColours l y).reverse then (1 : ℂ) else 0) =
      (if c₁ = c then 1 else 0) * (if lstColours (lstDualRev l) x = (lstColours l y).reverse then 1 else 0)
    rw [hu]
    by_cases h₁ : lstColours (lstDualRev l) x = (lstColours l y).reverse
    · by_cases h₂ : c₁ = c
      · rw [ite_eq_left (key.mpr ⟨h₁, h₂⟩), ite_eq_left h₂, ite_eq_left h₁, one_mul]
      · rw [ite_eq_right fun e => h₂ (key.mp e).2, ite_eq_right h₂, zero_mul]
    · rw [ite_eq_right fun e => h₁ (key.mp e).1, ite_eq_right h₁, mul_zero]

/-! ### Mirrors -/

/-- **The mirror of a state**: its adjoint closed by the nested cup, a state on the reversed duals. -/
def lstMirror (l : List (Letter R)) (S : Matrix (Index (fun _ : Letter R => q) (lstWord l)) Unit ℂ) :
    Matrix (Index (fun _ : Letter R => q) (lstWord (lstDualRev l))) Unit ℂ :=
  ofEquiv (Equiv.prodUnique (Index (fun _ : Letter R => q) (lstWord (lstDualRev l))) Unit) *
    (((1 : Matrix (Index (fun _ : Letter R => q) (lstWord (lstDualRev l)))
      (Index (fun _ : Letter R => q) (lstWord (lstDualRev l))) ℂ) ⊗ₖ Sᴴ) * lstNestCup l)

/-- The mirror of a palette state is a palette state. -/
theorem isPaletteMap_lstMirror (T : ThetaData R emb) {l : List (Letter R)}
    {S : Matrix (Index (fun _ : Letter R => q) (lstWord l)) Unit ℂ}
    (hS : IsPaletteMap emb (X := .empty) (Y := lstWord l) S) :
    IsPaletteMap emb (X := .empty) (Y := lstWord (lstDualRev l)) (lstMirror l S) := by
  have hR : IsPaletteMap emb (X := .tensor (lstWord (lstDualRev l)) .empty) (Y := lstWord (lstDualRev l))
      (ofEquiv (Equiv.prodUnique (Index (fun _ : Letter R => q) (lstWord (lstDualRev l))) Unit)) :=
    isPaletteMap_read' emb (Diagram.unitR (lstWord (lstDualRev l)))
  exact ((isPaletteMap_lstNestCup T l).comp ((isPaletteMap_one (emb := emb) (lstWord (lstDualRev l))).tensor
    hS.adjoint)).comp hR

/-- **The entries of a mirror**: the conjugate entry of the state at the reversed colours. -/
theorem lstMirror_apply (l : List (Letter R)) (S : Matrix (Index (fun _ : Letter R => q) (lstWord l)) Unit ℂ)
    (F : List (Fin q) → ℂ) (hF : ∀ w, S w () = F (lstColours l w))
    (w : Index (fun _ : Letter R => q) (lstWord (lstDualRev l))) :
    lstMirror l S w () = star (F (lstColours (lstDualRev l) w).reverse) := by
  rw [lstMirror, ofEquiv_mul, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single ((Equiv.prodUnique _ Unit).symm w).1 (fun w' _ hw' => Finset.sum_eq_zero fun v _ => by
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_eq_right (fun h => hw' (h.symm)), zero_mul, zero_mul])
      (by simp)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.conjTranspose_apply, hF, lstNestCup,
    Matrix.of_apply, Equiv.prodUnique_symm_apply, id]
  have hc : (lstColours (lstDualRev l) w).reverse.length = l.length := by
    rw [List.length_reverse, length_lstColours, length_lstDualRev]
  have e : ∀ v : Index (fun _ : Letter R => q) (lstWord l),
      star (F (lstColours l v)) * (if lstColours (lstDualRev l) w = (lstColours l v).reverse then (1 : ℂ) else 0) =
        (if (lstColours (lstDualRev l) w).reverse = lstColours l v then 1 else 0) * star (F (lstColours l v)) := by
    intro v
    rw [mul_comm]
    by_cases h : lstColours (lstDualRev l) w = (lstColours l v).reverse
    · rw [ite_eq_left h, ite_eq_left (by rw [h, List.reverse_reverse])]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (by rw [← h', List.reverse_reverse])]
  rw [Finset.sum_congr rfl fun v _ => e v]
  exact sum_lstColours_indicator l _ hc fun c => star (F c)

end SymPlGH.Evaluation.Odd.Typed
