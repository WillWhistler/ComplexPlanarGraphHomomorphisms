module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3Bend
public import SymPlGH.Paper.Section14PlusDiscLink
public import SymPlGH.Evaluation.Odd.Record.RowsSummed
public import SymPlGH.Evaluation.Odd.Record.Row.RowMapSig

/-!
# A disc read into the numbers of its front (proof of Lemma 14.36)

The value of a disc is projected to the space of its front, the letters of the front having the numbers that are fixed
for the disc (Section 14.10, 'The value of a disc'). Written in the expression, the projection is a layer of readers on
the front at these numbers after the term of the disc (`frontReadE`, with the labels `frontReadLab`, the readers at the numbers
`frontOfNums`). At the value of the labels of the term, the projected term has its image in the selected part of the
front (`frontRead_selectedIn`), and its value at every station is the value of the term itself, read at the same numbers
(`stationRow_frontRead`).

* `frontOfNums`: the numbers of a front as a selected word;
* `readsLabN`: the consistent labels of a layer of readers at given numbers;
* `unitL_comp_of_top`: the value of a composite whose own label is consistent, whatever the labels of its arms;
* `typedVal_frontRead`: **the projected term is the transported readers at the numbers after the term**;
* `stationRow_frontRead`, `frontRead_selectedIn`: **the value at a station is unchanged, and the image is selected**;
* `frontReadLabG`, `stationRow_frontReadG`, `frontRead_selectedInG`: the same after any expression on the front whose value is the
  transported readers at the numbers, as the image of the readers along a map of coupon types
  (`mapSig_readsLabN_sigma`, `unitL_mapSig_readsLabN`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum LiftedLetters
open SymPlGH.Record.Direct (readsOn)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}

/-! ## The numbers of a front and the readers at them -/

/-- **The numbers of a front as a selected word**: the letter at position `k` with the number `f k` of its letter. -/
def frontOfNums : (ls : List (Fin n)) → (ℕ → ∀ a, Fin (readers a)) → TSel readers
  | [], _ => []
  | a :: w, f => ⟨a, f 0 a⟩ :: frontOfNums w (fun k => f (k + 1))

theorem frontOfNums_letters : ∀ (ls : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a)),
    (frontOfNums ls f).letters = ls
  | [], _ => rfl
  | a :: w, f => by
      change a :: (frontOfNums w (fun k => f (k + 1))).letters = a :: w
      rw [frontOfNums_letters w]

variable (T S act) in
/-- **The consistent labels of a layer of readers at given numbers**: the reader at position `k` at the number `f k`,
the list `1` at every reader, the identity and the juxtapositions the lists their arms force. -/
def readsLabN (ρ : H) : (ls : List (Fin n)) → (ℕ → ∀ a, Fin (readers a)) →
    Expr.Labels R.Perms readers (readsOn (S := S) ls)
  | [], _ => (1 : R.Perms)
  | a :: w, f => ((1 : R.Perms) * act (nodeTwist T.σ [a] [a] (leftLift T.σ w ρ))
        (Expr.top (readsOn (S := S) w) (readsLabN ρ w (fun k => f (k + 1)))),
      ((1 : R.Perms), f 0 a), readsLabN ρ w (fun k => f (k + 1)))

theorem readsLabN_consistent (ρ : H) : ∀ (ls : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a)),
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readsOn (S := S) ls)
      (readsLabN T S act ρ ls f)
  | [], _ => rfl
  | _ :: w, f => ⟨rfl, readsLabN_consistent ρ w (fun k => f (k + 1)), rfl⟩

theorem readsPosL_readsLabN (ρ : H) : ∀ (ls : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a)),
    readsPosL readers ls (readsLabN T S act ρ ls f) = (frontOfNums ls f).pos
  | [], _ => by
      funext k
      simp [readsPosL, frontOfNums, TSel.pos]
  | a :: w, f => by
      funext k
      cases k with
      | zero => simp [readsPosL, readsLabN, frontOfNums, TSel.pos]
      | succ k =>
          have ih := congrFun (readsPosL_readsLabN ρ w (fun k => f (k + 1))) k
          simp only [TSel.pos] at ih ⊢
          simpa [readsPosL, readsLabN, frontOfNums] using ih

/-- **A layer of readers at given numbers is the transported readers at the numbers.** -/
theorem unitL_readsLabN (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (ls : List (Fin n))
    (f : ℕ → ∀ a, Fin (readers a)) :
    T.unitL laws mat A readers hreaders ρ (readsOn (S := S) ls) (readsLabN T S act ρ ls f) =
      T.selAtL laws ls (leftLift T.σ ls ρ) (frontOfNums ls f).pos := by
  rw [T.unitL_readsOn readers hreaders hA hT ρ ls _ (readsLabN_consistent ρ ls f), readsPosL_readsLabN]

/-- **The value of a composite whose own label is the list its arms force** is the product of the values of its arms,
whatever the labels of the arms. -/
theorem unitL_comp_of_top (hA : TwistLaws R A act) (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp f g))
    (htop : ℓ.1 = Expr.top g ℓ.2.2 * act (nodeTwist T.σ v w ρ) (Expr.top f ℓ.2.1)) :
    T.unitL laws mat A readers hreaders ρ (Expr.comp f g) ℓ =
      T.unitL laws mat A readers hreaders ρ g ℓ.2.2 * T.unitL laws mat A readers hreaders ρ f ℓ.2.1 := by
  change atUnit (R.regAlgebra laws) (Expr.resolve (R.conjResolution (A (nodeTwist T.σ u w ρ)) ℓ.1)
    (compNode (R.regAlgebra laws)
      (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => R.conjResolution (A t) g) readers
        (T.liftedReader readers hreaders) ρ g ℓ.2.2)
      (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => R.conjResolution (A t) g) readers
        (T.liftedReader readers hreaders) ρ f ℓ.2.1))) = _
  rw [R.compNode_liftTerm_eq laws T.dim T.σ (T.passage laws) mat A readers (T.liftedReader readers hreaders) ρ g ℓ.2.2
    f ℓ.2.1, R.atUnit_resolve_twistedBy (hA.mul_adj _)
    (R.liftComp_twistedBy laws T.dim T.σ (T.passage laws) mat A act readers (T.liftedReader readers hreaders) hA.mul
      hA.mul_hom hA.slotAction ρ f g ℓ.2.1 ℓ.2.2) ℓ.1]
  simp [htop]

/-! ## The term read into the numbers of its front -/

/-- **The term read into the numbers of its front**: the term followed by a layer of readers on its front. -/
abbrev frontReadE {u v : List (Fin n)} (e : Expr S u v) : Expr S u v := Expr.comp e (readsOn v)

variable (T act) in
/-- **The labels of the term read into the numbers `f` of its front**: the labels `μ` of the term, the consistent labels
of the readers at the numbers, and the list the two force at the composite. -/
def frontReadLab (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (μ : Expr.Labels R.Perms readers e)
    (f : ℕ → ∀ a, Fin (readers a)) : Expr.Labels R.Perms readers (frontReadE e) :=
  (Expr.top (readsOn (S := S) v) (readsLabN T S act ρ v f) * act (nodeTwist T.σ v v ρ) (Expr.top e μ), μ,
    readsLabN T S act ρ v f)

/-- **The term read into the numbers of its front is the transported readers at the numbers after the term.** -/
theorem unitL_frontRead (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {u v : List (Fin n)}
    (e : Expr S u v) (μ : Expr.Labels R.Perms readers e) (f : ℕ → ∀ a, Fin (readers a)) :
    T.unitL laws mat A readers hreaders ρ (frontReadE e) (frontReadLab T act ρ e μ f) =
      T.selAtL laws v (leftLift T.σ v ρ) (frontOfNums v f).pos * T.unitL laws mat A readers hreaders ρ e μ := by
  rw [unitL_comp_of_top hA ρ e (readsOn v) (frontReadLab T act ρ e μ f) rfl]
  rw [show (frontReadLab T act ρ e μ f).2.2 = readsLabN T S act ρ v f from rfl,
    show (frontReadLab T act ρ e μ f).2.1 = μ from rfl, unitL_readsLabN hA hT]

/-- **The typed value of the term read into the numbers of its front**: the transported readers of the typed front at
the numbers after the typed value of the term. -/
theorem typedVal_frontRead (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (lin ρ : H) {u v : List (Fin n)}
    (e : Expr S u v) (μ : Expr.Labels R.Perms readers e) (f : ℕ → ∀ a, Fin (readers a)) :
    T.typedVal laws mat A readers hreaders lin ρ (frontReadE e) (frontReadLab T act ρ e μ f) 1 1 =
      R.selAt laws (T.word v (leftLift T.σ v ρ)) (frontOfNums v f).pos *
        T.typedVal laws mat A readers hreaders lin ρ e μ 1 1 := by
  rw [T.typedVal_one hA, T.typedVal_one hA, unitL_frontRead hA hT]
  rw [← Matrix.submatrix_mul_equiv _ _ _
    (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv v (leftLift T.σ v ρ))) _]
  congr 1
  unfold LiftedLetters.selAtL
  rw [Matrix.submatrix_submatrix]
  convert Matrix.submatrix_id_id _ using 2 <;> funext x <;> rcases x with ⟨r, y⟩ <;>
    exact Prod.ext rfl (Equiv.symm_apply_apply _ y)

section Station

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The value of the term read into the numbers of its front at a station is the value of the term** at the same
numbers. -/
theorem stationRow_frontRead (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {u v : List (Fin n)}
    (e : Expr S u v) (μ : Expr.Labels R.Perms readers e) (f : ℕ → ∀ a, Fin (readers a))
    (hw : (frontOfNums v f).letters = v) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (frontReadE e) (frontReadLab T act ρ e μ f) (frontOfNums v f) hw c =
      stationRow ML T mat A readers hreaders ρ e μ (frontOfNums v f) hw c := by
  unfold stationRow
  rw [typedVal_frontRead hA hT, mrow_selAt_mul ML, T.posOf_selWord readers hreaders]
  have h : R.Agree (T.word v (leftLift T.σ v ρ)) (frontOfNums v f).pos (frontOfNums v f).pos := fun _ _ => rfl
  simp only [h, ↓reduceIte]

end Station

/-- **The image of the term read into the numbers of its front lies in the selected part of the front.** -/
theorem frontRead_selectedIn (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (lin ρ : H) {u v : List (Fin n)}
    (e : Expr S u v) (μ : Expr.Labels R.Perms readers e) (f : ℕ → ∀ a, Fin (readers a)) :
    SymPlGH.Paper.Section14Record.SelectedIn laws
      (T.typedVal laws mat A readers hreaders lin ρ (frontReadE e) (frontReadLab T act ρ e μ f) 1 1)
      (T.selWord readers hreaders (frontOfNums v f) (leftLift T.σ v ρ)) := by
  unfold SymPlGH.Paper.Section14Record.SelectedIn
  have h : R.Agree (T.word v (leftLift T.σ v ρ)) (frontOfNums v f).pos (frontOfNums v f).pos := fun _ _ => rfl
  rw [T.posOf_selWord readers hreaders, typedVal_frontRead hA hT, ← Matrix.mul_assoc, R.selAt_mul laws]
  simp only [h, ↓reduceIte]

/-! ## After any layer whose value is the transported readers at the numbers -/

variable (T act) in
/-- **The labels of a term followed by an expression `g` on its front**: the labels `μ` of the term, labels `ℓg` of
`g`, and the list the two force at the composite. -/
def frontReadLabG (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (μ : Expr.Labels R.Perms readers e) (g : Expr S v v)
    (ℓg : Expr.Labels R.Perms readers g) : Expr.Labels R.Perms readers (Expr.comp e g) :=
  (Expr.top g ℓg * act (nodeTwist T.σ v v ρ) (Expr.top e μ), μ, ℓg)

/-- **A term followed by the transported readers at positions `q`** has the typed value of the readers of the typed
front at `q` after the typed value of the term. -/
theorem typedVal_frontReadG (hA : TwistLaws R A act) (lin ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (μ : Expr.Labels R.Perms readers e) (g : Expr S v v) (ℓg : Expr.Labels R.Perms readers g) (q : ℕ → ℕ)
    (hg : T.unitL laws mat A readers hreaders ρ g ℓg = T.selAtL laws v (leftLift T.σ v ρ) q) :
    T.typedVal laws mat A readers hreaders lin ρ (Expr.comp e g) (frontReadLabG T act ρ e μ g ℓg) 1 1 =
      R.selAt laws (T.word v (leftLift T.σ v ρ)) q * T.typedVal laws mat A readers hreaders lin ρ e μ 1 1 := by
  rw [T.typedVal_one hA, T.typedVal_one hA, unitL_comp_of_top hA ρ e g (frontReadLabG T act ρ e μ g ℓg) rfl]
  rw [show (frontReadLabG T act ρ e μ g ℓg).2.2 = ℓg from rfl, show (frontReadLabG T act ρ e μ g ℓg).2.1 = μ from rfl, hg]
  rw [← Matrix.submatrix_mul_equiv _ _ _
    (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv v (leftLift T.σ v ρ))) _]
  congr 1
  unfold LiftedLetters.selAtL
  rw [Matrix.submatrix_submatrix]
  convert Matrix.submatrix_id_id _ using 2 <;> funext x <;> rcases x with ⟨r, y⟩ <;>
    exact Prod.ext rfl (Equiv.symm_apply_apply _ y)

section StationG

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The value at a station of a term followed by the transported readers at the numbers of the front** is the value
of the term. -/
theorem stationRow_frontReadG (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (μ : Expr.Labels R.Perms readers e) (g : Expr S v v) (ℓg : Expr.Labels R.Perms readers g) (q : ℕ → ℕ)
    (hg : T.unitL laws mat A readers hreaders ρ g ℓg = T.selAtL laws v (leftLift T.σ v ρ) q)
    (tw : TSel readers) (hw : tw.letters = v) (hag : R.Agree (T.word v (leftLift T.σ v ρ)) tw.pos q)
    (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (Expr.comp e g) (frontReadLabG T act ρ e μ g ℓg) tw hw c =
      stationRow ML T mat A readers hreaders ρ e μ tw hw c := by
  unfold stationRow
  rw [typedVal_frontReadG hA _ ρ e μ g ℓg q hg, mrow_selAt_mul ML, T.posOf_selWord readers hreaders]
  simp only [hag, ↓reduceIte]

end StationG

/-- **The image of a term followed by the transported readers at the numbers of the front lies in the selected part
of the front.** -/
theorem frontRead_selectedInG (hA : TwistLaws R A act) (lin ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (μ : Expr.Labels R.Perms readers e) (g : Expr S v v) (ℓg : Expr.Labels R.Perms readers g) (q : ℕ → ℕ)
    (hg : T.unitL laws mat A readers hreaders ρ g ℓg = T.selAtL laws v (leftLift T.σ v ρ) q)
    (tw : TSel readers) (hag : R.Agree (T.word v (leftLift T.σ v ρ)) tw.pos q) :
    SymPlGH.Paper.Section14Record.SelectedIn laws
      (T.typedVal laws mat A readers hreaders lin ρ (Expr.comp e g) (frontReadLabG T act ρ e μ g ℓg) 1 1)
      (T.selWord readers hreaders tw (leftLift T.σ v ρ)) := by
  unfold SymPlGH.Paper.Section14Record.SelectedIn
  have hself : R.Agree (T.word v (leftLift T.σ v ρ)) tw.pos tw.pos := fun _ _ => rfl
  rw [T.posOf_selWord readers hreaders, typedVal_frontReadG hA lin ρ e μ g ℓg q hg,
    ← selAt_eq_of_agree laws _ hag, ← Matrix.mul_assoc, R.selAt_mul laws]
  simp only [hself, ↓reduceIte]

/-! ## The readers at the numbers along a map of coupon types -/

section MapSig

variable {S' : CouponSignature n} (fm : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (fm k) = S.input k)
  (hout : ∀ k, S'.output (fm k) = S.output k)

/-- **The readers at the numbers read along a map of coupon types are the readers at the numbers.** -/
theorem mapSig_readsLabN_sigma (ρ : H) : ∀ (ls : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a)),
    (⟨Expr.mapSig fm hin hout (readsOn (S := S) ls),
        Expr.labelsMap R.Perms readers fm hin hout _ (readsLabN T S act ρ ls f)⟩ :
      Σ e : Expr S' ls ls, Expr.Labels R.Perms readers e) = ⟨readsOn (S := S') ls, readsLabN T S' act ρ ls f⟩
  | [], _ => rfl
  | a :: w, f => by
      have ih := mapSig_readsLabN_sigma ρ w (fun k => f (k + 1))
      have htop : Expr.top (readsOn (S := S) w) (readsLabN T S act ρ w (fun k => f (k + 1))) =
          Expr.top (readsOn (S := S') w) (readsLabN T S' act ρ w (fun k => f (k + 1))) := by
        rw [← Expr.top_labelsMap fm hin hout]
        exact congrArg (fun x : Σ e : Expr S' w w, Expr.Labels R.Perms readers e => Expr.top x.1 x.2) ih
      have key : ∀ (G : Expr S' w w) (y : Expr.Labels R.Perms readers G),
          (⟨G, y⟩ : Σ e : Expr S' w w, Expr.Labels R.Perms readers e) =
            ⟨readsOn (S := S') w, readsLabN T S' act ρ w (fun k => f (k + 1))⟩ →
          (⟨Expr.tensor (Expr.read (S := S') a) G,
              ((1 : R.Perms) * act (nodeTwist T.σ [a] [a] (leftLift T.σ w ρ))
                (Expr.top (readsOn (S := S) w) (readsLabN T S act ρ w (fun k => f (k + 1)))),
                ((1 : R.Perms), f 0 a), y)⟩ :
            Σ e : Expr S' ([a] ++ w) ([a] ++ w), Expr.Labels R.Perms readers e) =
          ⟨Expr.tensor (Expr.read (S := S') a) (readsOn (S := S') w), readsLabN T S' act ρ (a :: w) f⟩ := by
        intro G y h
        cases h
        rw [htop]
        rfl
      exact key _ _ ih

/-- **The value of the readers at the numbers read along a map of coupon types** is the transported readers at the
numbers. -/
theorem unitL_mapSig_readsLabN (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {mat' : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K} (ls : List (Fin n))
    (f : ℕ → ∀ a, Fin (readers a)) :
    T.unitL laws mat' A readers hreaders ρ (Expr.mapSig fm hin hout (readsOn (S := S) ls))
        (Expr.labelsMap R.Perms readers fm hin hout _ (readsLabN T S act ρ ls f)) =
      T.selAtL laws ls (leftLift T.σ ls ρ) (frontOfNums ls f).pos := by
  have h := congrArg (fun x : Σ e : Expr S' ls ls, Expr.Labels R.Perms readers e =>
    T.unitL laws mat' A readers hreaders ρ x.1 x.2) (mapSig_readsLabN_sigma (T := T) (act := act) fm hin hout ρ ls f)
  exact h.trans (unitL_readsLabN hA hT ρ ls f)

/-- The root label of the readers at the numbers read along a map of coupon types. -/
theorem top_mapSig_readsLabN (ρ : H) (ls : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a)) :
    Expr.top (readsOn (S := S) ls) (readsLabN T S act ρ ls f) =
      Expr.top (Expr.mapSig fm hin hout (readsOn (S := S) ls))
        (Expr.labelsMap R.Perms readers fm hin hout _ (readsLabN T S act ρ ls f)) :=
  (Expr.top_labelsMap fm hin hout _ _).symm

end MapSig

end SymPlGH.Paper.StepsDiscs
