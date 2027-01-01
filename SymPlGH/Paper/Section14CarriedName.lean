module

public import SymPlGH.Evaluation.Odd.Record.ProbeForcing

/-!
# The name carried by a run (Lemma 14.46)

In the labelled frame of Section 14.10 (lifted letters `T`, the twists `A` of the resolutions, the readers of the
letters at their lifts), a run of a letter `a` passes the discs whose edges are led through it: the letter stands on
the left of the term `G` of the disc, `id_a ⊗ G`, and the edge of the disc, with its list `𝐠_Δ = top G`, is led through
the letter (`armVal`). Between two such edges the letter passes identities only. The projection onto the numbered
part of the number `j` of the letter at a place of the run is the reader `read_j a ⊗ id` there (`readVal`); at the
start of the run it is the projection of the label.

* `unitL_read_tensor_eq`: a reader beside the term of a disc is the reader after the disc;
* `readVal_sum`: the projections of all numbers at a place sum to the identity;
* `carried_step`: across one edge the number is moved by the list of the disc at the lift of the letter;
* `runName`, `carriedName`: **Lemma 14.46**: the label `i` at the start of a run determines a name of the letter at
  every place of the run (`runName`), which changes only where the edge of a disc is led through the letter, and there
  by its list; inserting the projection of the number so obtained at a further place does not change the labelled
  diagram, and the projection of any other number gives zero. `carriedName_backward`: read from the end of the run,
  the number at an earlier place is the one that the lists carry to the number at the end, so the name changes there
  by the inverse of the list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The projection of the number `j` on the letter `a`** at a place of its run, beside the identity of the word
`w` on its right: the reader `read_j a ⊗ id_w` at the right offset `ρ`. -/
def readVal (ρ : H) (a : Fin n) (w : List (Fin n)) (j : Fin (readers a)) :
    Matrix (R.Reg × WordIdx T.dim ([a] ++ w)) (R.Reg × WordIdx T.dim ([a] ++ w)) L.K :=
  T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.read (S := S) a) (Expr.id w))
    ((1 : R.Perms), ((1 : R.Perms), j), (1 : R.Perms))

/-- **The letter `a` passing the edge of a disc** with the term `G` on its right: `id_a ⊗ G` at the right offset `ρ`,
at the consistent label. -/
def armVal (ρ : H) (a : Fin n) {u v : List (Fin n)} (G : Expr S u v) (ℓ : Expr.Labels R.Perms readers G) :
    Matrix (R.Reg × WordIdx T.dim ([a] ++ v)) (R.Reg × WordIdx T.dim ([a] ++ u)) L.K :=
  T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id [a]) G) (Expr.top G ℓ, (1 : R.Perms), ℓ)

variable {laws T mat A readers hreaders} {act : H → R.Perms → R.Perms}

/-- **A reader beside the term of a disc is the reader after the edge of the disc** (the interchange of the tensor
rule at two lifts): `read_j a ⊗ G = (read_j a ⊗ id) ∘ (id_a ⊗ G)` at the consistent labels. -/
theorem unitL_read_tensor_eq (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    {u v : List (Fin n)} (G : Expr S u v) (ℓ : Expr.Labels R.Perms readers G) (j : Fin (readers a)) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.read a) G) (Expr.top G ℓ, ((1 : R.Perms), j), ℓ) =
      readVal laws T mat A readers hreaders ρ a v j * armVal laws T mat A readers hreaders ρ a G ℓ := by
  have hr : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) (leftLift T.σ v ρ)
      (Expr.read (S := S) a) ((1 : R.Perms), j)) =
        T.liftedReader readers hreaders (leftLift T.σ [a] (leftLift T.σ v ρ)) a j := by
    have h := T.unitL_read_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
      (leftLift T.σ v ρ) a ((1 : R.Perms), j)
    rw [ite_eq_left rfl] at h
    exact h
  have hi : ∀ (ρ' : H) (w : List (Fin n)), atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ
      (T.passage laws) mat (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) ρ'
      (Expr.id (S := S) w) (1 : R.Perms)) = 1 := fun ρ' w => by
    have h := T.unitL_id_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ' w
      (1 : R.Perms)
    rw [ite_eq_left rfl] at h
    exact h
  have h1 : ∀ t : H, act t (1 : R.Perms) = 1 := fun t => RecordDatum.act_one_right laws hA t
  unfold readVal armVal
  rw [T.unitL_tensor_ite (mat := mat) (hreaders := hreaders) hA hT ρ (Expr.read a) G _ ((1 : R.Perms), j) ℓ,
    T.unitL_tensor_ite (mat := mat) (hreaders := hreaders) hA hT ρ (Expr.read (S := S) a) (Expr.id v) _
      ((1 : R.Perms), j) (1 : R.Perms),
    T.unitL_tensor_ite (mat := mat) (hreaders := hreaders) hA hT ρ (Expr.id [a]) G _ (1 : R.Perms) ℓ]
  rw [ite_eq_left (by
      rw [show Expr.top (Expr.read (S := S) a) ((1 : R.Perms), j) = 1 from rfl, nodeTwist_self,
        RecordDatum.one_act laws hA, one_mul]),
    ite_eq_left (by
      rw [show Expr.top (Expr.read (S := S) a) ((1 : R.Perms), j) = 1 from rfl,
        show Expr.top (Expr.id (S := S) v) (readers := readers) (1 : R.Perms) = 1 from rfl, h1, one_mul]),
    ite_eq_left (by
      rw [show Expr.top (Expr.id (S := S) [a]) (readers := readers) (1 : R.Perms) = 1 from rfl, nodeTwist_self,
        RecordDatum.one_act laws hA, one_mul])]
  rw [Matrix.submatrix_mul_equiv, tensorConjAt_eq, tensorConjAt_eq, tensorConjAt_eq, hr, hi, hi]
  congr 1
  rw [← leftLift_append T.σ [a] v ρ, Matrix.one_mul]
  change _ = onFirst (T.liftedReader readers hreaders (leftLift T.σ ([a] ++ v) ρ) a j *
      (wordPassageAt T.σ (T.passage laws) [a] (leftLift T.σ ([a] ++ v) ρ)).cinv) (WordIdx T.dim v) *
      onSecond (WordIdx T.dim [a]) 1 * passFirst (wordPassageAt T.σ (T.passage laws) [a]
        (leftLift T.σ ([a] ++ v) ρ)) (WordIdx T.dim v) *
      (passFirstInv (wordPassageAt T.σ (T.passage laws) [a] (leftLift T.σ ([a] ++ v) ρ)) (WordIdx T.dim v) *
        onSecond (WordIdx T.dim [a]) (T.unitL laws mat A readers hreaders ρ G ℓ) *
        passFirst (wordPassageAt T.σ (T.passage laws) [a] (leftLift T.σ ([a] ++ u) ρ)) (WordIdx T.dim u))
  rw [onSecond_one', Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (passFirst _ _) (passFirstInv _ _), passFirst_mul_inv, Matrix.one_mul]

/-- **The projections of all numbers at a place of a run sum to the identity.** -/
theorem readVal_sum (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    (w : List (Fin n)) : ∑ j, readVal laws T mat A readers hreaders ρ a w j = 1 := by
  unfold readVal
  simp only [T.unitL_read_tensor_id (mat := mat) (hreaders := hreaders) hA hT ρ a w]
  rw [← submatrix_finset_sum, ← firstOn_sum, T.liftedReader_sum laws readers hreaders, firstOn_one,
    Matrix.submatrix_one_equiv]

/-- **Across the edge of one disc the number is moved by the list of the disc**: after the projection of the number
`i` below the edge of the disc with the term `G`, the projection of the number `j` above it gives zero unless `j` is
`i` moved by the list `top G` of the disc at the lift of the letter, and does not change the diagram then. -/
theorem carried_step (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) (a : Fin n) {u v : List (Fin n)} (G : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers G) (i j : Fin (readers a)) :
    readVal laws T mat A readers hreaders ρ a v j * armVal laws T mat A readers hreaders ρ a G ℓ *
        readVal laws T mat A readers hreaders ρ a u i =
      if j = T.moveReader hreaders (Expr.top G ℓ) (leftLift T.σ [a] (leftLift T.σ v ρ)) a i then
        armVal laws T mat A readers hreaders ρ a G ℓ * readVal laws T mat A readers hreaders ρ a u i else 0 := by
  set m := T.moveReader hreaders (Expr.top G ℓ) (leftLift T.σ [a] (leftLift T.σ v ρ)) a i
  have hF : ∀ j', T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.read a) G)
      (Expr.top G ℓ, ((1 : R.Perms), j'), ℓ) * readVal laws T mat A readers hreaders ρ a u i =
      if j' = m then T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.read a) G)
        (Expr.top G ℓ, ((1 : R.Perms), j'), ℓ) else 0 :=
    fun j' => T.unitL_probe_mul hA hT hR ρ a G (Expr.top G ℓ) j' i ℓ
  have hZ : armVal laws T mat A readers hreaders ρ a G ℓ * readVal laws T mat A readers hreaders ρ a u i =
      T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.read a) G) (Expr.top G ℓ, ((1 : R.Perms), m), ℓ) := by
    calc armVal laws T mat A readers hreaders ρ a G ℓ * readVal laws T mat A readers hreaders ρ a u i
        = (∑ j', readVal laws T mat A readers hreaders ρ a v j') * armVal laws T mat A readers hreaders ρ a G ℓ *
            readVal laws T mat A readers hreaders ρ a u i := by rw [readVal_sum hA hT, Matrix.one_mul]
      _ = ∑ j', T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.read a) G)
            (Expr.top G ℓ, ((1 : R.Perms), j'), ℓ) * readVal laws T mat A readers hreaders ρ a u i := by
          rw [Matrix.sum_mul, Matrix.sum_mul]
          exact Finset.sum_congr rfl fun j' _ => by rw [unitL_read_tensor_eq hA hT]
      _ = _ := by simp only [hF, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← unitL_read_tensor_eq hA hT, hF j]
  split_ifs with hj
  · subst hj
    exact hZ.symm
  · rfl

/-! ## Runs -/

variable (S) in
/-- **A run of a letter** from the word `u` on its right to the word `w`: the terms of the discs whose edges are led
through the letter, in their order along the run, each with its labels; between two of them the letter passes
identities only. -/
inductive LetterRun (readers : Fin n → ℕ) (G₀ : Type) : List (Fin n) → List (Fin n) → Type
  | nil (w : List (Fin n)) : LetterRun readers G₀ w w
  | cons {u v w : List (Fin n)} (G : Expr S u v) (ℓ : Expr.Labels G₀ readers G) (rest : LetterRun readers G₀ v w) :
      LetterRun readers G₀ u w

variable (laws T mat A readers hreaders) in
/-- The labelled diagram of a run: the letter passing the edges of its discs, one after the other. -/
def runVal (ρ : H) (a : Fin n) : {u w : List (Fin n)} → LetterRun S readers R.Perms u w →
    Matrix (R.Reg × WordIdx T.dim ([a] ++ w)) (R.Reg × WordIdx T.dim ([a] ++ u)) L.K
  | _, _, .nil _ => 1
  | _, _, .cons G ℓ rest => runVal ρ a rest * armVal laws T mat A readers hreaders ρ a G ℓ

variable (T hreaders) in
/-- **The name carried by a run**: the label at the start, moved across the edge of every disc of the run by the list
of the disc at the lift of the letter there. -/
def runName (ρ : H) (a : Fin n) : {u w : List (Fin n)} → LetterRun S readers R.Perms u w → Fin (readers a) →
    Fin (readers a)
  | _, _, .nil _ => fun i => i
  | _, _, .cons (v := v) G ℓ rest => fun i =>
      runName ρ a rest (T.moveReader hreaders (Expr.top G ℓ) (leftLift T.σ [a] (leftLift T.σ v ρ)) a i)

theorem moveReader_one (l : H) (a : Fin n) (i : Fin (readers a)) : T.moveReader hreaders 1 l a i = i := by
  apply Fin.ext
  simp [LiftedLetters.moveReader, RecordDatum.moveAt]

theorem moveReader_injective (h : R.Perms) (l : H) (a : Fin n) :
    Function.Injective (T.moveReader hreaders h l a) := by
  intro i i' e
  have hi : i.val < R.readerCount (T.lo l a) := by rw [hreaders]; exact i.isLt
  have hi' : i'.val < R.readerCount (T.lo l a) := by rw [hreaders]; exact i'.isLt
  have e' := congrArg Fin.val e
  simp only [LiftedLetters.moveReader, RecordDatum.moveAt, hi, hi', ↓reduceDIte] at e'
  have := (R.readerAct h (T.lo l a)).injective (Fin.ext e')
  exact Fin.ext (by simpa using congrArg Fin.val this)

theorem runName_injective (ρ : H) (a : Fin n) : ∀ {u w : List (Fin n)} (r : LetterRun S readers R.Perms u w),
    Function.Injective (runName T hreaders ρ a r)
  | _, _, .nil _ => fun _ _ e => e
  | _, _, .cons _ _ rest => fun _ _ e =>
      moveReader_injective _ _ _ (runName_injective ρ a rest e)

/-- **Lemma 14.46, the name carried by a run.** The label `i` at the start of a run (the projection of the number
`i`, inserted at the start) is the name of its letter there, and it determines a name `runName … r i` of the letter
at the end of every part `r` of the run, which changes only where the edge of a disc is led through the letter, and
there by the list of the disc (`runName`). Inserting the projection onto the numbered part of the number so obtained
at the further place does not change the labelled diagram; the projection of any other number gives zero. -/
theorem carriedName (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders)
    (ρ : H) (a : Fin n) : ∀ {u w : List (Fin n)} (r : LetterRun S readers R.Perms u w) (i j : Fin (readers a)),
    readVal laws T mat A readers hreaders ρ a w j * runVal laws T mat A readers hreaders ρ a r *
        readVal laws T mat A readers hreaders ρ a u i =
      if j = runName T hreaders ρ a r i then
        runVal laws T mat A readers hreaders ρ a r * readVal laws T mat A readers hreaders ρ a u i else 0
  | _, _, .nil w, i, j => by
      have h := T.unitL_probe_mul (mat := mat) hA hT hR ρ a (Expr.id w) 1 j i (1 : R.Perms)
      rw [show Expr.top (Expr.id (S := S) w) (readers := readers) (1 : R.Perms) = 1 from rfl,
        moveReader_one] at h
      change readVal laws T mat A readers hreaders ρ a w j * 1 * readVal laws T mat A readers hreaders ρ a w i =
        if j = i then 1 * readVal laws T mat A readers hreaders ρ a w i else 0
      rw [Matrix.mul_one, Matrix.one_mul]
      refine h.trans ?_
      split_ifs with hj
      · subst hj
        rfl
      · rfl
  | _, _, .cons (u := u) (v := v) (w := w) G ℓ rest, i, j => by
      set m := T.moveReader hreaders (Expr.top G ℓ) (leftLift T.σ [a] (leftLift T.σ v ρ)) a i
      have hm : armVal laws T mat A readers hreaders ρ a G ℓ * readVal laws T mat A readers hreaders ρ a u i =
          readVal laws T mat A readers hreaders ρ a v m *
            (armVal laws T mat A readers hreaders ρ a G ℓ * readVal laws T mat A readers hreaders ρ a u i) := by
        rw [← Matrix.mul_assoc, carried_step hA hT hR ρ a G ℓ i m, ite_eq_left rfl]
      have ih := carriedName hA hT hR ρ a rest m j
      change readVal laws T mat A readers hreaders ρ a w j *
          (runVal laws T mat A readers hreaders ρ a rest * armVal laws T mat A readers hreaders ρ a G ℓ) *
          readVal laws T mat A readers hreaders ρ a u i =
        if j = runName T hreaders ρ a rest m then
          runVal laws T mat A readers hreaders ρ a rest * armVal laws T mat A readers hreaders ρ a G ℓ *
            readVal laws T mat A readers hreaders ρ a u i else 0
      have e1 : readVal laws T mat A readers hreaders ρ a w j *
          (runVal laws T mat A readers hreaders ρ a rest * armVal laws T mat A readers hreaders ρ a G ℓ) *
          readVal laws T mat A readers hreaders ρ a u i =
          readVal laws T mat A readers hreaders ρ a w j * runVal laws T mat A readers hreaders ρ a rest *
            readVal laws T mat A readers hreaders ρ a v m *
            (armVal laws T mat A readers hreaders ρ a G ℓ * readVal laws T mat A readers hreaders ρ a u i) := by
        conv_lhs => rw [Matrix.mul_assoc, Matrix.mul_assoc (runVal _ _ _ _ _ _ _ _ _), hm]
        simp only [Matrix.mul_assoc]
      rw [e1, ih]
      split_ifs
      · rw [Matrix.mul_assoc, ← hm, Matrix.mul_assoc]
      · rw [Matrix.zero_mul]

/-- **Lemma 14.46 read from the end of the run**: with the projection of the number `j` at the end, the projection of
the number `i` at the start gives zero unless the lists of the discs carry `i` to `j`, and does not change the labelled
diagram then: going back along the run the name changes, at every edge, by the inverse of the list. -/
theorem carriedName_backward (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) (a : Fin n) {u w : List (Fin n)}
    (r : LetterRun S readers R.Perms u w) (i j : Fin (readers a)) :
    readVal laws T mat A readers hreaders ρ a w j * runVal laws T mat A readers hreaders ρ a r *
        readVal laws T mat A readers hreaders ρ a u i =
      if runName T hreaders ρ a r i = j then
        readVal laws T mat A readers hreaders ρ a w j * runVal laws T mat A readers hreaders ρ a r else 0 := by
  rw [carriedName hA hT hR ρ a r i j]
  by_cases hj : runName T hreaders ρ a r i = j
  · rw [ite_eq_left hj.symm, ite_eq_left hj]
    calc runVal laws T mat A readers hreaders ρ a r * readVal laws T mat A readers hreaders ρ a u i
        = ∑ i', readVal laws T mat A readers hreaders ρ a w j * runVal laws T mat A readers hreaders ρ a r *
            readVal laws T mat A readers hreaders ρ a u i' := by
          simp only [carriedName hA hT hR ρ a r _ j]
          rw [Finset.sum_eq_single i]
          · rw [ite_eq_left hj.symm]
          · intro i' _ hi'
            rw [ite_eq_right]
            intro e
            exact hi' (runName_injective ρ a r (e.symm.trans hj.symm))
          · simp
      _ = _ := by rw [← Matrix.mul_sum, readVal_sum hA hT, Matrix.mul_one]
  · rw [ite_eq_right (fun e => hj e.symm), ite_eq_right hj]

end SymPlGH.Paper.StepsDiscs
