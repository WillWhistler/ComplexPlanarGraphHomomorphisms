module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootReal

@[expose] public section

attribute [local simp] Function.swap

/-!
# Rebracketing shapes, realized with no leg

The associators of shapes and the splitting of a word `u ++ v` into the words `u` and `v` are realized by the
corresponding reindexings of the frame coordinates (`realized_assoc`, `realized_assoc_symm`, `realized_append`,
`realized_append_symm`): a reindexing that matches the openings is realized as soon as the reindexed identity is a
member (`Realized.perm`).

The statements hold at any line placement with a frame and any opening `ι` (`LinePlacement.realized_assoc`, …,
`LinesPlacement.appendMem`, `lineOpenR_assoc`); at the placement of a code family they are read with the regular
isometry of the slot resolution (`SlotPlacementData.realized_assoc`, …).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Open

variable {L : ExactFieldPresentation} {D : RecordDatum L} {T : Type} [Fintype T] [DecidableEq T]
  (ι : Matrix T D.Reg ℂ)

/-- The line opening of `a (b c)` is that of `(a b) c` reindexed by the associator. -/
theorem lineOpenR_assoc (a b c : Shape D.letters) :
    lineOpenR ι (.prod a (.prod b c)) =
      (lineOpenR ι (.prod (.prod a b) c)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
  ext ⟨x, y, z⟩ ⟨x', y', z'⟩
  simp only [lineOpenR, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_symm_apply]
  ring

end Open

namespace LinesPlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (Lp : LinesPlacement D sortP (Rp := Rp))

/-- **Splitting a word into two words is a member**: the identity of the word `u ++ v`, read on the coordinates of
`u` and of `v`. -/
theorem appendMem : ∀ u v : List (Fin D.letters),
    (1 : Matrix (WordIdx D.letterDim (u ++ v)) (WordIdx D.letterDim (u ++ v)) ℂ).submatrix
        (appendEquiv D.letterDim u v).symm id ∈ Rp.currentCodeMapBank (shores (Lp.wordW (u ++ v)))
      (Fin.append (shores (Lp.wordW u)) (shores (Lp.wordW v))) (currents (Lp.wordW (u ++ v)))
      (Fin.append (currents (Lp.wordW u)) (currents (Lp.wordW v))) (Lp.wordCh (u ++ v))
      (orderedProductChart (Lp.wordCh u) (Lp.wordCh v))
  | [], v => by
    have h := bank_emptyOutputLeft (shores (.empty : Word (Letter Rp))) (currents (.empty : Word (Letter Rp)))
      (Lp.wordCh_wire v)
    exact h
  | a :: u, v => by
    have pair := Rp.currentCodeMapBank_parallel (Lp.letterWire a) (appendMem u v)
    have h := Rp.currentCodeMapBank_assocOutputLeft pair
    have r := Rp.currentCodeMapBank_recastCuts
      (u' := shores (Lp.wordW (a :: u ++ v)))
      (v' := Fin.append (shores (Lp.wordW (a :: u))) (shores (Lp.wordW v)))
      (p' := currents (Lp.wordW (a :: u ++ v)))
      (q' := Fin.append (currents (Lp.wordW (a :: u))) (currents (Lp.wordW v)))
      (A' := Lp.wordCh (a :: u ++ v)) (B' := orderedProductChart (Lp.wordCh (a :: u)) (Lp.wordCh v)) h rfl rfl
      (shores_tensor _ _).symm
      (congrArg (fun x => Fin.append x (shores (Lp.wordW v))) (shores_tensor _ _).symm)
      (currents_tensor _ _).symm
      (congrArg (fun x => Fin.append x (currents (Lp.wordW v))) (currents_tensor _ _).symm)
      (Equiv.refl _) (Equiv.refl _) (by ext z x; rfl) (by ext z x; rfl)
    refine (congrArg (· ∈ _) ?_).mpr r
    ext ⟨⟨ia, iu⟩, iv⟩ ⟨ja, j⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_apply, Equiv.refl_apply, id,
      Matrix.one_apply]
    change (if (appendEquiv D.letterDim (a :: u) v).symm ((ia, iu), iv) = (ja, j) then (1 : ℂ) else 0) = _
    simp only [appendEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm, Equiv.refl_apply, Prod.mk.injEq]
    by_cases h1 : ia = ja <;> by_cases h2 : (appendEquiv D.letterDim u v).symm (iu, iv) = j <;> simp [h1, h2]

end LinesPlacement

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) (ι : Matrix T D.Reg ℂ)

/-- **A reindexing matching the openings is realized** when the reindexed identity is a member. -/
theorem Realized.perm {s t : Shape D.letters} (eR : RIdx t ≃ RIdx s)
    (eP : Shape.Idx T D.letterDim t ≃ Shape.Idx T D.letterDim s) (hO : lineOpenR ι t = (lineOpenR ι s).submatrix eR eP)
    (hM : Lp.ShapeMem s t ((1 : Matrix (Shape.Idx T D.letterDim s) (Shape.Idx T D.letterDim s) ℂ).submatrix eP id)) :
    Lp.Realized ι s t ((1 : Matrix (RIdx s) (RIdx s) ℂ).submatrix eR id) := by
  have one_r : ∀ {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] (N : Matrix X Z ℂ) (e : Y ≃ X) (i : Y)
      (j : Z), ((1 : Matrix X X ℂ).submatrix e id * N) i j = N (e i) j := by
    intro X Y Z _ _ _ N e i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have one_l : ∀ {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] (N : Matrix Z Y ℂ) (e : Y ≃ X) (i : Z)
      (j : X), (N * (1 : Matrix X X ℂ).submatrix e id) i j = N i (e.symm j) := by
    intro X Y Z _ _ _ N e i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_eq_single (e.symm j) (fun k hk => ite_eq_right_of_eq_false _ _
      (eq_false (fun h => hk (by rw [← h, Equiv.symm_apply_apply]))))]
    simp
  refine ⟨_, hM, ?_, ?_⟩
  · rw [hO]
    ext i j
    rw [one_l, one_r]
    simp
  · have hP : lineProjR ι t = (lineProjR ι s).submatrix eP eP := by
      simp only [lineProjR, hO, Matrix.conjTranspose_submatrix]
      rw [Matrix.submatrix_mul_equiv]
    rw [hP]
    ext i j
    rw [one_l, one_r]
    simp

/-- The associator from `(a b) c` to `a (b c)` is a shape member. -/
theorem shapeMem_assoc (a b c : Shape D.letters) :
    Lp.ShapeMem (.prod (.prod a b) c) (.prod a (.prod b c))
      ((1 : Matrix (Shape.Idx T D.letterDim (.prod (.prod a b) c)) (Shape.Idx T D.letterDim (.prod (.prod a b) c))
        ℂ).submatrix (Equiv.prodAssoc _ _ _).symm id) := by
  right
  have w := Lp.shapeChart_wire (.prod (.prod a b) c)
  have w1 := Rp.currentCodeMapBank_recastCuts
    (u' := shores (Lp.shapeWord (.prod (.prod a b) c)))
    (v' := Fin.append (Fin.append (shores (Lp.shapeWord a)) (shores (Lp.shapeWord b)))
      (shores (Lp.shapeWord c)))
    (p' := currents (Lp.shapeWord (.prod (.prod a b) c)))
    (q' := Fin.append (Fin.append (currents (Lp.shapeWord a)) (currents (Lp.shapeWord b)))
      (currents (Lp.shapeWord c)))
    (A' := Lp.shapeChart (.prod (.prod a b) c))
    (B' := orderedProductChart (orderedProductChart (Lp.shapeChart a) (Lp.shapeChart b))
      (Lp.shapeChart c)) w rfl rfl rfl
    (by change shores (.tensor (.tensor _ _) _) = _; rw [shores_tensor, shores_tensor]; exact rfl) rfl
    (by change currents (.tensor (.tensor _ _) _) = _; rw [currents_tensor, currents_tensor]; exact rfl)
    (Equiv.refl _) (Equiv.refl _) rfl rfl
  have w2 := Rp.currentCodeMapBank_assocOutputRight w1
  have w3 := Rp.currentCodeMapBank_recastCuts
    (u' := shores (Lp.shapeWord (.prod (.prod a b) c)))
    (v' := shores (Lp.shapeWord (.prod a (.prod b c))))
    (p' := currents (Lp.shapeWord (.prod (.prod a b) c)))
    (q' := currents (Lp.shapeWord (.prod a (.prod b c))))
    (A' := Lp.shapeChart (.prod (.prod a b) c)) (B' := Lp.shapeChart (.prod a (.prod b c))) w2 rfl rfl rfl
    (by change _ = shores (.tensor _ (.tensor _ _)); rw [shores_tensor, shores_tensor]; rfl) rfl
    (by change _ = currents (.tensor _ (.tensor _ _)); rw [currents_tensor, currents_tensor]; rfl)
    (Equiv.refl _) (Equiv.refl _) rfl rfl
  exact ResiduePalette.scaledMem_of_mem w3

/-- The associator from `a (b c)` to `(a b) c` is a shape member. -/
theorem shapeMem_assoc_symm (a b c : Shape D.letters) :
    Lp.ShapeMem (.prod a (.prod b c)) (.prod (.prod a b) c)
      ((1 : Matrix (Shape.Idx T D.letterDim (.prod a (.prod b c))) (Shape.Idx T D.letterDim (.prod a (.prod b c)))
        ℂ).submatrix (Equiv.prodAssoc _ _ _) id) := by
  right
  have w := Lp.shapeChart_wire (.prod a (.prod b c))
  have w1 := Rp.currentCodeMapBank_recastCuts
    (u' := shores (Lp.shapeWord (.prod a (.prod b c))))
    (v' := Fin.append (shores (Lp.shapeWord a))
      (Fin.append (shores (Lp.shapeWord b)) (shores (Lp.shapeWord c))))
    (p' := currents (Lp.shapeWord (.prod a (.prod b c))))
    (q' := Fin.append (currents (Lp.shapeWord a))
      (Fin.append (currents (Lp.shapeWord b)) (currents (Lp.shapeWord c))))
    (A' := Lp.shapeChart (.prod a (.prod b c)))
    (B' := orderedProductChart (Lp.shapeChart a)
      (orderedProductChart (Lp.shapeChart b) (Lp.shapeChart c))) w rfl rfl rfl
    (by change shores (.tensor _ (.tensor _ _)) = _; rw [shores_tensor, shores_tensor]; exact rfl) rfl
    (by change currents (.tensor _ (.tensor _ _)) = _; rw [currents_tensor, currents_tensor]; exact rfl)
    (Equiv.refl _) (Equiv.refl _) rfl rfl
  have w2 := Rp.currentCodeMapBank_assocOutputLeft w1
  have w3 := Rp.currentCodeMapBank_recastCuts
    (u' := shores (Lp.shapeWord (.prod a (.prod b c))))
    (v' := shores (Lp.shapeWord (.prod (.prod a b) c)))
    (p' := currents (Lp.shapeWord (.prod a (.prod b c))))
    (q' := currents (Lp.shapeWord (.prod (.prod a b) c)))
    (A' := Lp.shapeChart (.prod a (.prod b c))) (B' := Lp.shapeChart (.prod (.prod a b) c)) w2 rfl rfl rfl
    (by change _ = shores (.tensor (.tensor _ _) _); rw [shores_tensor, shores_tensor]; rfl) rfl
    (by change _ = currents (.tensor (.tensor _ _) _); rw [currents_tensor, currents_tensor]; rfl)
    (Equiv.refl _) (Equiv.refl _) rfl rfl
  exact ResiduePalette.scaledMem_of_mem w3

/-- **The associator of shapes is realized.** -/
theorem realized_assoc (a b c : Shape D.letters) :
    Lp.Realized ι (.prod (.prod a b) c) (.prod a (.prod b c))
      ((1 : Matrix (RIdx (.prod (.prod a b) c)) (RIdx (.prod (.prod a b) c)) ℂ).submatrix
        (Equiv.prodAssoc _ _ _).symm id) :=
  Realized.perm Lp ι _ _ (lineOpenR_assoc ι a b c) (Lp.shapeMem_assoc a b c)

/-- **The inverse associator of shapes is realized.** -/
theorem realized_assoc_symm (a b c : Shape D.letters) :
    Lp.Realized ι (.prod a (.prod b c)) (.prod (.prod a b) c)
      ((1 : Matrix (RIdx (.prod a (.prod b c))) (RIdx (.prod a (.prod b c))) ℂ).submatrix
        (Equiv.prodAssoc _ _ _) id) := by
  refine Realized.perm Lp ι _ _ ?_ (Lp.shapeMem_assoc_symm a b c)
  rw [lineOpenR_assoc]
  ext ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩
  rfl

/-- The splitting of a word `u ++ v` into the pair of words `u` and `v` is a shape member. -/
theorem shapeMem_append (u v : List (Fin D.letters)) :
    Lp.ShapeMem (.word (u ++ v)) (.prod (.word u) (.word v))
      ((1 : Matrix (WordIdx D.letterDim (u ++ v)) (WordIdx D.letterDim (u ++ v)) ℂ).submatrix
        (appendEquiv D.letterDim u v).symm id) := by
  right
  have r := Rp.currentCodeMapBank_recastCuts (u' := shores (Lp.shapeWord (.word (u ++ v))))
    (v' := shores (Lp.shapeWord (.prod (.word u) (.word v))))
    (p' := currents (Lp.shapeWord (.word (u ++ v))))
    (q' := currents (Lp.shapeWord (.prod (.word u) (.word v))))
    (A' := Lp.shapeChart (.word (u ++ v))) (B' := Lp.shapeChart (.prod (.word u) (.word v)))
    (Lp.appendMem u v) rfl rfl rfl (shores_tensor _ _).symm rfl (currents_tensor _ _).symm
    (Equiv.refl _) (Equiv.refl _) rfl rfl
  exact ResiduePalette.scaledMem_of_mem r

/-- **Splitting a word into two words is realized.** -/
theorem realized_append (u v : List (Fin D.letters)) :
    Lp.Realized ι (.word (u ++ v)) (.prod (.word u) (.word v))
      ((1 : Matrix (WordIdx D.letterDim (u ++ v)) (WordIdx D.letterDim (u ++ v)) ℂ).submatrix
        (appendEquiv D.letterDim u v).symm id) := by
  refine Realized.perm Lp ι _ _ ?_ (Lp.shapeMem_append u v)
  change (1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ) ⊗ₖ
      (1 : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim v) ℂ) =
    (1 : Matrix (WordIdx D.letterDim (u ++ v)) (WordIdx D.letterDim (u ++ v)) ℂ).submatrix
      (appendEquiv D.letterDim u v).symm (appendEquiv D.letterDim u v).symm
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **Joining two words into one word is realized** when the palette is closed under adjoints. -/
theorem realized_append_symm {ι} (hι : ιᴴ * ι = 1) (adj : Rp.AdjointClosed) (u v : List (Fin D.letters)) :
    Lp.Realized ι (.prod (.word u) (.word v)) (.word (u ++ v))
      ((1 : Matrix (WordIdx D.letterDim u × WordIdx D.letterDim v) (WordIdx D.letterDim u × WordIdx D.letterDim v)
        ℂ).submatrix (appendEquiv D.letterDim u v) id) := by
  refine ((Lp.realized_append ι u v).adjoint Lp hι adj).congr Lp ι ?_
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
  by_cases h : (appendEquiv D.letterDim u v).symm j = i
  · subst h
    simp
  · have h' : ¬ appendEquiv D.letterDim u v i = j := fun h' => h (by rw [← h', Equiv.symm_apply_apply])
    simp [h, h']

end LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp)) (R : F.SlotResolution sort D.rdim)

namespace SlotPlacementData

/-- **A reindexing matching the openings is realized** when the reindexed identity is a member. -/
theorem Realized.perm {s t : Shape D.letters} (eR : RIdx t ≃ RIdx s) (eP : PIdx F sort t ≃ PIdx F sort s)
    (hO : openR sort R t = (openR sort R s).submatrix eR eP)
    (hM : S.ShapeMem sort s t ((1 : Matrix (PIdx F sort s) (PIdx F sort s) ℂ).submatrix eP id)) :
    S.Realized sort R s t ((1 : Matrix (RIdx s) (RIdx s) ℂ).submatrix eR id) :=
  LinePlacement.Realized.perm (S.toLine sort) R.ι eR eP hO hM

/-- The associator from `(a b) c` to `a (b c)` is a shape member. -/
theorem shapeMem_assoc (a b c : Shape D.letters) :
    S.ShapeMem sort (.prod (.prod a b) c) (.prod a (.prod b c))
      ((1 : Matrix (PIdx F sort (.prod (.prod a b) c)) (PIdx F sort (.prod (.prod a b) c)) ℂ).submatrix
        (Equiv.prodAssoc _ _ _).symm id) :=
  (S.toLine sort).shapeMem_assoc a b c

/-- The associator from `a (b c)` to `(a b) c` is a shape member. -/
theorem shapeMem_assoc_symm (a b c : Shape D.letters) :
    S.ShapeMem sort (.prod a (.prod b c)) (.prod (.prod a b) c)
      ((1 : Matrix (PIdx F sort (.prod a (.prod b c))) (PIdx F sort (.prod a (.prod b c))) ℂ).submatrix
        (Equiv.prodAssoc _ _ _) id) :=
  (S.toLine sort).shapeMem_assoc_symm a b c

/-- **The associator of shapes is realized.** -/
theorem realized_assoc (a b c : Shape D.letters) :
    S.Realized sort R (.prod (.prod a b) c) (.prod a (.prod b c))
      ((1 : Matrix (RIdx (.prod (.prod a b) c)) (RIdx (.prod (.prod a b) c)) ℂ).submatrix
        (Equiv.prodAssoc _ _ _).symm id) :=
  (S.toLine sort).realized_assoc R.ι a b c

/-- **The inverse associator of shapes is realized.** -/
theorem realized_assoc_symm (a b c : Shape D.letters) :
    S.Realized sort R (.prod a (.prod b c)) (.prod (.prod a b) c)
      ((1 : Matrix (RIdx (.prod a (.prod b c))) (RIdx (.prod a (.prod b c))) ℂ).submatrix
        (Equiv.prodAssoc _ _ _) id) :=
  (S.toLine sort).realized_assoc_symm R.ι a b c

/-- **Splitting a word into two words is a member**: the identity of the word `u ++ v`, read on the coordinates of
`u` and of `v`. -/
theorem appendMem (u v : List (Fin D.letters)) :
    (1 : Matrix (WordIdx D.letterDim (u ++ v)) (WordIdx D.letterDim (u ++ v)) ℂ).submatrix
        (appendEquiv D.letterDim u v).symm id ∈ Rp.currentCodeMapBank (shores (S.wordW (u ++ v)))
      (Fin.append (shores (S.wordW u)) (shores (S.wordW v))) (currents (S.wordW (u ++ v)))
      (Fin.append (currents (S.wordW u)) (currents (S.wordW v))) (S.wordCh (u ++ v))
      (orderedProductChart (S.wordCh u) (S.wordCh v)) :=
  S.toLines.appendMem u v

/-- The splitting of a word `u ++ v` into the pair of words `u` and `v` is a shape member. -/
theorem shapeMem_append (u v : List (Fin D.letters)) :
    S.ShapeMem sort (.word (u ++ v)) (.prod (.word u) (.word v))
      ((1 : Matrix (WordIdx D.letterDim (u ++ v)) (WordIdx D.letterDim (u ++ v)) ℂ).submatrix
        (appendEquiv D.letterDim u v).symm id) :=
  (S.toLine sort).shapeMem_append u v

/-- **Splitting a word into two words is realized.** -/
theorem realized_append (u v : List (Fin D.letters)) :
    S.Realized sort R (.word (u ++ v)) (.prod (.word u) (.word v))
      ((1 : Matrix (WordIdx D.letterDim (u ++ v)) (WordIdx D.letterDim (u ++ v)) ℂ).submatrix
        (appendEquiv D.letterDim u v).symm id) :=
  (S.toLine sort).realized_append R.ι u v

/-- **Joining two words into one word is realized** when the palette is closed under adjoints. -/
theorem realized_append_symm (adj : Rp.AdjointClosed) (u v : List (Fin D.letters)) :
    S.Realized sort R (.prod (.word u) (.word v)) (.word (u ++ v))
      ((1 : Matrix (WordIdx D.letterDim u × WordIdx D.letterDim v) (WordIdx D.letterDim u × WordIdx D.letterDim v)
        ℂ).submatrix (appendEquiv D.letterDim u v) id) :=
  (S.toLine sort).realized_append_symm R.iso adj u v

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
