module

public import SymPlGH.Evaluation.Odd.Record.LiftedTensorCoherence
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripFlat

/-!
# The compressed word subdivision and its nested form at the lifts

Section 14,
read in the labelled frame of Section 14: the child of a word subdivision of an island core
can be twisted (it ends in a decoder leaf, Section 14).

In the compressed expression a word subdivision is one strip coupon on its whole word, `gateFold W Q`, followed by the
identities of the far word and of the reversed dual word around the child. At every right lift its value is that of
the nested subdivision `nestStrip W Q C`, at the labels built from those of the child and fixed consistent labels of
the gates (`nestLabL`), so the two have the same probe rows (`mrow_strip_eq_nest`):

* the nested subdivision is the nested identities around the child after the gate of the word (`unitL_nestStrip`): at
  each letter the sandwich of the composite is the composite of the sandwiches (`unitL_sandwich_comp`), the stored
  lists composing along the twists of the nodes (`nodeTwist_comp`, `storedList_mul`);
* the identities of the two outer words around the child are the nested identities (`heq_unitL_outer`): the outer
  identities split letter by letter (`heq_unitL_sandwich_assoc`), and the identities of the empty word drop
  (`heq_unitL_sandwich_nil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (castTarget)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R R₀ : RecordDatum L}

/-! ## The nested identities around a map -/

section Nested

variable {α π : Type} (far dualL : α → Fin R₀.letters) (nextPort : α → π → π) {portW : π → List (Fin R₀.letters)}
  (gate : ∀ (a : α) (Q : π), Expr R₀.signature (portW Q) ([far a] ++ (portW (nextPort a Q) ++ [dualL a])))

/-- **The nested identities of a word subdivision** around a map: the identities of the far letter and of the dual
letter around the nested identities of the rest of the word. -/
def outerN : (W : List α) → (Q : π) → {Z Y : List (Fin R₀.letters)} → Expr R₀.signature Z Y →
    Expr R₀.signature (stripOut far dualL nextPort W Q Z) (stripOut far dualL nextPort W Q Y)
  | [], _, _, _, X => X
  | a :: W, Q, _, _, X =>
      Expr.tensor (Expr.id [far a]) (Expr.tensor (outerN W (nextPort a Q) X) (Expr.id [dualL a]))

variable {readers : Fin R₀.letters → ℕ}

/-- **The labels of the nested identities** from the labels of the map (`sandLab` at every letter). -/
def outerLabL : (W : List α) → (Q : π) → {Z Y : List (Fin R₀.letters)} → (X : Expr R₀.signature Z Y) →
    Expr.Labels R.Perms readers X → Expr.Labels R.Perms readers (outerN far dualL nextPort W Q X)
  | [], _, _, _, _, ℓX => ℓX
  | a :: W, Q, _, _, X, ℓX =>
      LiftedLetters.sandLab [far a] [dualL a] (outerN far dualL nextPort W (nextPort a Q) X)
        (outerLabL W (nextPort a Q) X ℓX)

/-- **The labels of the nested subdivision at the lifts** from the labels of its child and fixed labels of the gates:
the top label of the child at the composite and tensor nodes, `1` at the identities. -/
def nestLabL (gl : ∀ a Q, Expr.Labels R.Perms readers (gate a Q)) :
    (W : List α) → (Q : π) → {Y : List (Fin R₀.letters)} →
      (eC : Expr R₀.signature (portW (innerPort nextPort W Q)) Y) → Expr.Labels R.Perms readers eC →
        Expr.Labels R.Perms readers (nestStrip far dualL nextPort gate W Q eC)
  | [], _, _, _, ℓC => ℓC
  | a :: W, Q, _, eC, ℓC =>
      (Expr.top eC ℓC, gl a Q, LiftedLetters.sandLab [far a] [dualL a]
        (nestStrip far dualL nextPort gate W (nextPort a Q) eC) (nestLabL gl W (nextPort a Q) eC ℓC))

/-- The top label of the outer nest of `X` is the top label of `X`. -/
theorem top_outerLabL : ∀ (W : List α) (Q : π) {Z Y : List (Fin R₀.letters)} (X : Expr R₀.signature Z Y)
    (ℓX : Expr.Labels R.Perms readers X),
    Expr.top (outerN far dualL nextPort W Q X) (outerLabL (R := R) far dualL nextPort W Q X ℓX) = Expr.top X ℓX
  | [], _, _, _, _, _ => rfl
  | a :: W, Q, _, _, X, ℓX => top_outerLabL W (nextPort a Q) X ℓX

/-- The top label of a nested word subdivision is the top label of its core. -/
theorem top_nestLabL (gl : ∀ a Q, Expr.Labels R.Perms readers (gate a Q)) (W : List α) (Q : π)
    {Y : List (Fin R₀.letters)} (eC : Expr R₀.signature (portW (innerPort nextPort W Q)) Y)
    (ℓC : Expr.Labels R.Perms readers eC) :
    Expr.top (nestStrip far dualL nextPort gate W Q eC) (nestLabL far dualL nextPort gate gl W Q eC ℓC) =
      Expr.top eC ℓC := by
  cases W <;> rfl

end Nested

/-! ## The nested form at the lifts -/

namespace LiftedLetters

variable {H : Type} [Group H] (T : LiftedLetters R R₀.letters H) (laws : R.Laws)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {α π : Type} (far dualL : α → Fin R₀.letters) (nextPort : α → π → π) {portW : π → List (Fin R₀.letters)}
  (gate : ∀ (a : α) (Q : π), Expr R₀.signature (portW Q) ([far a] ++ (portW (nextPort a Q) ++ [dualL a])))
  (gl : ∀ a Q, Expr.Labels R.Perms readers (gate a Q))

omit laws in
/-- The child of the nested form at the letter `a` sits at the left lift of the reversed dual word of the rest. -/
theorem leftLift_dualRev_cons (a : α) (W : List α) (ρ : H) :
    leftLift T.σ (W.map dualL).reverse (leftLift T.σ [dualL a] ρ) = leftLift T.σ ((a :: W).map dualL).reverse ρ := by
  rw [← leftLift_append]
  simp

/-- **The labels of the nested identities are consistent** when those of the map are, at the left lift of the
reversed dual word. -/
theorem outerLabL_consistent (hA : TwistLaws R A act) : ∀ (W : List α) (Q : π) {Z Y : List (Fin R₀.letters)}
    (X : Expr R₀.signature Z Y) (ρ : H) (ℓX : Expr.Labels R.Perms readers X),
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ (W.map dualL).reverse ρ) X ℓX →
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (outerN far dualL nextPort W Q X)
      (outerLabL far dualL nextPort W Q X ℓX)
  | [], _, _, _, _, ρ, _, h => by
      have e : leftLift T.σ (([] : List α).map dualL).reverse ρ = ρ := by simp
      rw [e] at h
      exact h
  | a :: W, Q, _, _, X, ρ, ℓX, h =>
      T.sandLab_consistent laws hA ρ [far a] [dualL a] _ _ (outerLabL_consistent hA W (nextPort a Q) X _ ℓX
        (by rw [T.leftLift_dualRev_cons dualL a W ρ]; exact h))

/-- **The labels of the nested subdivision are consistent at every right lift** when those of the child are, at the
left lift of the reversed dual word, and the fixed labels of the gates are consistent of top label `1`. -/
theorem nestLabL_consistent (hA : TwistLaws R A act)
    (hgl : ∀ ρ a Q, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) (gl a Q))
    (htop : ∀ ρ a Q ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      Expr.top (gate a Q) ℓg = 1) :
    ∀ (W : List α) (Q : π) {Y : List (Fin R₀.letters)} (eC : Expr R₀.signature (portW (innerPort nextPort W Q)) Y)
      (ρ : H) (ℓC : Expr.Labels R.Perms readers eC),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ (W.map dualL).reverse ρ)
        eC ℓC →
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (nestStrip far dualL nextPort gate W Q eC) (nestLabL far dualL nextPort gate gl W Q eC ℓC)
  | [], _, _, _, ρ, _, h => by
      have e : leftLift T.σ (([] : List α).map dualL).reverse ρ = ρ := by simp
      rw [e] at h
      exact h
  | a :: W, Q, _, eC, ρ, ℓC, h => by
      refine ⟨hgl ρ a Q, T.sandLab_consistent laws hA ρ [far a] [dualL a] _ _
        (nestLabL_consistent hA hgl htop W (nextPort a Q) eC _ ℓC
          (by rw [T.leftLift_dualRev_cons dualL a W ρ]; exact h)), ?_⟩
      have h₂ : Expr.top (nestStrip far dualL nextPort gate W (nextPort a Q) eC)
          (nestLabL far dualL nextPort gate gl W (nextPort a Q) eC ℓC) = Expr.top eC ℓC :=
        top_nestLabL far dualL nextPort gate gl W (nextPort a Q) eC ℓC
      have h₃ : ∀ t, act t (Expr.top (gate a Q) (gl a Q)) = 1 := fun t => by
        rw [htop ρ a Q (gl a Q) (hgl ρ a Q), RecordDatum.act_one_right laws hA]
      exact (mul_one _).symm.trans (congrArg₂ (· * ·) h₂.symm (h₃ _).symm)

/-- A matrix followed by the value of a consistent identity is the matrix. -/
theorem mul_unitL_id (hA : TwistLaws R A act) (ρ : H) (w : List (Fin R₀.letters)) {Z : Type}
    (M : Matrix Z (R.Reg × WordIdx T.dim w) L.K) (g : Expr.Labels R.Perms readers (Expr.id (S := R₀.signature) w))
    (hg : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.id w) g) :
    M * T.unitL laws mat A readers hreaders ρ (Expr.id w) g = M := by
  rw [T.unitL_id hA ρ w g hg, Matrix.mul_one]

/-- **The gate of a word has the top label `1`** at consistent labels, when every gate has. -/
theorem top_gateFold (hA : TwistLaws R A act)
    (htop : ∀ ρ a Q ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      Expr.top (gate a Q) ℓg = 1) :
    ∀ (W : List α) (Q : π) (ρ : H) (ℓ : Expr.Labels R.Perms readers (gateFold far dualL nextPort gate W Q)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (gateFold far dualL nextPort gate W Q) ℓ →
      Expr.top (gateFold far dualL nextPort gate W Q) ℓ = 1
  | [], _, _, _, h => h
  | a :: W, Q, ρ, ℓ, h => by
      have h₁ := T.top_sandwich laws hA ρ [far a] [dualL a] (gateFold far dualL nextPort gate W (nextPort a Q))
        ℓ.2.2 h.2.1
      have h₂ := top_gateFold hA htop W (nextPort a Q) _ ℓ.2.2.2.2.2.1 h.2.1.2.1.1
      have h₃ : ∀ t, act t (Expr.top (gate a Q) ℓ.2.1) = 1 := fun t => by
        rw [htop ρ a Q ℓ.2.1 h.1, RecordDatum.act_one_right laws hA]
      exact h.2.2.trans ((congrArg₂ (· * ·) (h₁.trans h₂) (h₃ _)).trans (mul_one 1))

/-- **The nested subdivision is the nested identities around the child after the gate of the word** (Section 14: the
composite of Section 14 over the letters of the word), at every right lift, at the labels `nestLabL`. -/
theorem unitL_nestStrip (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hgl : ∀ ρ a Q, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) (gl a Q))
    (hgate : ∀ ρ a Q ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      T.unitL laws mat A readers hreaders ρ (gate a Q) ℓg = T.unitL laws mat A readers hreaders ρ (gate a Q) (gl a Q))
    (htop : ∀ ρ a Q ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      Expr.top (gate a Q) ℓg = 1) :
    ∀ (W : List α) (Q : π) {Y : List (Fin R₀.letters)} (eC : Expr R₀.signature (portW (innerPort nextPort W Q)) Y)
      (ρ : H) (ℓC : Expr.Labels R.Perms readers eC),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ (W.map dualL).reverse ρ)
        eC ℓC →
      ∀ (ℓG : Expr.Labels R.Perms readers (gateFold far dualL nextPort gate W Q)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gateFold far dualL nextPort gate W Q)
        ℓG →
      T.unitL laws mat A readers hreaders ρ (nestStrip far dualL nextPort gate W Q eC)
          (nestLabL far dualL nextPort gate gl W Q eC ℓC) =
        T.unitL laws mat A readers hreaders ρ (outerN far dualL nextPort W Q eC)
            (outerLabL far dualL nextPort W Q eC ℓC) *
          T.unitL laws mat A readers hreaders ρ (gateFold far dualL nextPort gate W Q) ℓG
  | [], Q, _, eC, ρ, ℓC, _, ℓG, hG =>
      (T.mul_unitL_id laws hA ρ (portW Q) (T.unitL laws mat A readers hreaders ρ eC ℓC) ℓG hG).symm
  | a :: W, Q, Y, eC, ρ, ℓC, hC, ℓG, hG => by
      have hC' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers
          (leftLift T.σ (W.map dualL).reverse (leftLift T.σ [dualL a] ρ)) eC ℓC := by
        rw [T.leftLift_dualRev_cons dualL a W ρ]
        exact hC
      have hN := T.nestLabL_consistent laws far dualL nextPort gate gl hA hgl htop (a :: W) Q eC ρ ℓC hC
      have hO := T.outerLabL_consistent laws far dualL nextPort hA W (nextPort a Q) eC _ ℓC hC'
      have hG' := T.top_gateFold laws far dualL nextPort gate hA htop W (nextPort a Q) _ ℓG.2.2.2.2.2.1
        hG.2.1.2.1.1
      have hφ : storedList R A (Expr.top eC ℓC) (nodeTwist T.σ (portW (nextPort a Q))
            (stripOut far dualL nextPort W (nextPort a Q) Y) (leftLift T.σ [dualL a] ρ)) =
          storedList R A (Expr.top eC ℓC) (nodeTwist T.σ
            (stripOut far dualL nextPort W (nextPort a Q) (portW (innerPort nextPort W (nextPort a Q))))
            (stripOut far dualL nextPort W (nextPort a Q) Y) (leftLift T.σ [dualL a] ρ)) *
          storedList R A (Expr.top (gateFold far dualL nextPort gate W (nextPort a Q)) ℓG.2.2.2.2.2.1)
            (nodeTwist T.σ (portW (nextPort a Q))
              (stripOut far dualL nextPort W (nextPort a Q) (portW (innerPort nextPort W (nextPort a Q))))
              (leftLift T.σ [dualL a] ρ)) := by
        rw [hG', storedList_mul laws hA, RecordDatum.act_one_right laws hA, mul_one, ← nodeTwist_comp T.σ]
      have hS := T.unitL_sandwich_comp (hreaders := hreaders) laws hA hT ρ [far a] [dualL a]
        (nestStrip far dualL nextPort gate W (nextPort a Q) eC) (outerN far dualL nextPort W (nextPort a Q) eC)
        (gateFold far dualL nextPort gate W (nextPort a Q)) _
        (sandLab [far a] [dualL a] (outerN far dualL nextPort W (nextPort a Q) eC)
          (outerLabL far dualL nextPort W (nextPort a Q) eC ℓC)) ℓG.2.2 hN.2.1
        (T.sandLab_consistent laws hA ρ [far a] [dualL a] _ _ hO) hG.2.1
        (unitL_nestStrip hA hT hgl hgate htop W (nextPort a Q) eC _ ℓC hC' ℓG.2.2.2.2.2.1 hG.2.1.2.1.1)
        ((congrArg₂ (fun g t => storedList R A g t) (top_nestLabL far dualL nextPort gate gl W (nextPort a Q) eC ℓC)
          rfl).trans (hφ.trans (congrArg (· * _) (congrArg₂ (fun g t => storedList R A g t)
            (top_outerLabL far dualL nextPort W (nextPort a Q) eC ℓC).symm rfl))))
      have e₁ := T.unitL_comp (hreaders := hreaders) hA ρ (gate a Q) (Expr.tensor (Expr.id [far a])
        (Expr.tensor (nestStrip far dualL nextPort gate W (nextPort a Q) eC) (Expr.id [dualL a])))
        (nestLabL far dualL nextPort gate gl (a :: W) Q eC ℓC) hN
      have e₂ := T.unitL_comp (hreaders := hreaders) hA ρ (gate a Q) (Expr.tensor (Expr.id [far a])
        (Expr.tensor (gateFold far dualL nextPort gate W (nextPort a Q)) (Expr.id [dualL a]))) ℓG hG
      have e₃ := hgate ρ a Q ℓG.2.1 hG.1
      exact e₁.trans ((congrArg (· * _) hS).trans ((Matrix.mul_assoc _ _ _).trans
        (congrArg (_ * ·) ((congrArg (_ * ·) e₃.symm).trans e₂.symm))))

/-- **The identities of the two outer words around a map are the nested identities** (Section 14), at every right lift,
on the equal words. -/
theorem heq_unitL_outer (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    ∀ (W : List α) (Q : π) {Y : List (Fin R₀.letters)} (X : Expr R₀.signature (portW (innerPort nextPort W Q)) Y)
      (ρ : H) (ℓF : Expr.Labels R.Perms readers
        (Expr.tensor (Expr.id (S := R₀.signature) (W.map far)) (Expr.tensor X (Expr.id (W.map dualL).reverse)))),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (Expr.tensor (Expr.id (W.map far)) (Expr.tensor X (Expr.id (W.map dualL).reverse))) ℓF →
      HEq (T.unitL laws mat A readers hreaders ρ
          (Expr.tensor (Expr.id (W.map far)) (Expr.tensor X (Expr.id (W.map dualL).reverse))) ℓF)
        (T.unitL laws mat A readers hreaders ρ (outerN far dualL nextPort W Q X)
          (outerLabL far dualL nextPort W Q X ℓF.2.2.2.1))
  | [], _, _, X, ρ, ℓF, hF => T.heq_unitL_sandwich_nil laws hA hT ρ X ℓF hF
  | a :: W, Q, Y, X, ρ, ℓF, hF => by
      have hX : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers
          (leftLift T.σ (W.map dualL).reverse (leftLift T.σ [dualL a] ρ)) X ℓF.2.2.2.1 := by
        rw [T.leftLift_dualRev_cons dualL a W ρ]
        exact hF.2.1.1
      have hXs := T.sandLab_consistent laws hA (leftLift T.σ [dualL a] ρ) (W.map far) (W.map dualL).reverse X _ hX
      have h₁ := T.heq_unitL_sandwich_assoc (hreaders := hreaders) laws hA hT ρ [far a] (W.map far)
        (W.map dualL).reverse [dualL a] rfl
        (by simp) X ℓF hF _ (T.sandLab_consistent laws hA ρ [far a] [dualL a] _ _ hXs) rfl
      have h₂ := heq_unitL_outer hA hT W (nextPort a Q) X (leftLift T.σ [dualL a] ρ) _ hXs
      have h₃ := T.heq_unitL_sandwich (hreaders := hreaders) laws hA hT ρ [far a] [dualL a]
        (stripOut_eq far dualL nextPort W (nextPort a Q) (portW (innerPort nextPort W (nextPort a Q)))).symm
        (stripOut_eq far dualL nextPort W (nextPort a Q) Y).symm _ _ _ _
        (T.sandLab_consistent laws hA ρ [far a] [dualL a] _ _ hXs)
        (T.sandLab_consistent laws hA ρ [far a] [dualL a] _ _
          (T.outerLabL_consistent laws far dualL nextPort hA W (nextPort a Q) X _ ℓF.2.2.2.1 hX)) h₂
        (top_outerLabL far dualL nextPort W (nextPort a Q) X ℓF.2.2.2.1).symm
      exact h₁.trans h₃

/-! ## The probe rows of the compressed and the nested subdivision -/

omit far dualL nextPort in
/-- The value of an expression retyped along an equality of its target words is that of the expression, at the
corresponding labels. -/
theorem heq_unitL_castTarget (ρ : H) {u v v' : List (Fin R₀.letters)} (hv : v = v') (e : Expr R₀.signature u v)
    (ℓ : Expr.Labels R.Perms readers (castTarget hv e)) :
    ∃ ℓ₀ : Expr.Labels R.Perms readers e,
      (R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (castTarget hv e) ℓ ↔
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ₀) ∧
      HEq (T.unitL laws mat A readers hreaders ρ (castTarget hv e) ℓ) (T.unitL laws mat A readers hreaders ρ e ℓ₀) := by
  subst hv
  exact ⟨ℓ, Iff.rfl, HEq.rfl⟩

omit laws far dualL nextPort in
/-- Products of matrices on equal words. -/
theorem heq_matrix_mul {a a' b b' c c' : List (Fin R₀.letters)} (ha : a = a') (hb : b = b') (hc : c = c')
    (M : Matrix (R.Reg × WordIdx T.dim a) (R.Reg × WordIdx T.dim b) L.K)
    (N : Matrix (R.Reg × WordIdx T.dim b) (R.Reg × WordIdx T.dim c) L.K)
    (M' : Matrix (R.Reg × WordIdx T.dim a') (R.Reg × WordIdx T.dim b') L.K)
    (N' : Matrix (R.Reg × WordIdx T.dim b') (R.Reg × WordIdx T.dim c') L.K) (hM : HEq M M') (hN : HEq N N') :
    HEq (M * N) (M' * N') := by
  subst ha hb hc
  rw [eq_of_heq hM, eq_of_heq hN]

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

omit far dualL nextPort in
/-- **Expressions with the same value at the lifts have the same probe rows**, on equal output words. -/
theorem mrow_typedVal_heq {u v v' : List (Fin R₀.letters)} (hv : v = v') (lin ρ : H) (e : Expr R₀.signature u v)
    (e' : Expr R₀.signature u v') (ℓ : Expr.Labels R.Perms readers e) (ℓ' : Expr.Labels R.Perms readers e')
    (hU : HEq (T.unitL laws mat A readers hreaders ρ e ℓ) (T.unitL laws mat A readers hreaders ρ e' ℓ'))
    (h : R.Perms) (s : H) (sv : SelWord R) (ev : sv.letters = T.word v (leftLift T.σ v ρ))
    (ev' : sv.letters = T.word v' (leftLift T.σ v' ρ)) (c : Fin M.blocks) :
    ML.mrow (T.typedVal laws mat A readers hreaders lin ρ e ℓ h s) sv ev c =
      ML.mrow (T.typedVal laws mat A readers hreaders lin ρ e' ℓ' h s) sv ev' c := by
  subst hv
  have hV : T.typedVal laws mat A readers hreaders lin ρ e ℓ h s =
      T.typedVal laws mat A readers hreaders lin ρ e' ℓ' h s := by
    unfold typedVal
    rw [eq_of_heq hU]
  rw [hV]

/-- **The probe rows of the compressed word subdivision are those of the nested one at the lifts** (Section 14): the
strip coupon on the whole word followed by the identities of the outer words around the
child, at every consistent labelling and every right lift, has the probe rows of the nested subdivision at the labels
built from those of the child, whatever the twists of the child, when the gates have consistent fixed labels, one
value at all consistent labels and the top label `1`. -/
theorem mrow_strip_eq_nest (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hgl : ∀ ρ a Q, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) (gl a Q))
    (hgate : ∀ ρ a Q ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      T.unitL laws mat A readers hreaders ρ (gate a Q) ℓg = T.unitL laws mat A readers hreaders ρ (gate a Q) (gl a Q))
    (htop : ∀ ρ a Q ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      Expr.top (gate a Q) ℓg = 1)
    (W : List α) (Q : π) {Y : List (Fin R₀.letters)}
    (hv : stripOut far dualL nextPort W Q (portW (innerPort nextPort W Q)) =
      W.map far ++ (portW (innerPort nextPort W Q) ++ (W.map dualL).reverse))
    (eC : Expr R₀.signature (portW (innerPort nextPort W Q)) Y) (ρ lin : H)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp (castTarget hv (gateFold far dualL nextPort gate W Q))
      (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp (castTarget hv (gateFold far dualL nextPort gate W Q))
        (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))) ℓ)
    (h : R.Perms) (s : H) (sv : SelWord R)
    (ev : sv.letters = T.word (W.map far ++ (Y ++ (W.map dualL).reverse))
      (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ))
    (ev' : sv.letters = T.word (stripOut far dualL nextPort W Q Y) (leftLift T.σ (stripOut far dualL nextPort W Q Y) ρ))
    (c : Fin M.blocks) :
    ML.mrow (T.typedVal laws mat A readers hreaders lin ρ
        (Expr.comp (castTarget hv (gateFold far dualL nextPort gate W Q))
          (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))) ℓ h s) sv ev c =
      ML.mrow (T.typedVal laws mat A readers hreaders lin ρ (nestStrip far dualL nextPort gate W Q eC)
        (nestLabL far dualL nextPort gate gl W Q eC ℓ.2.2.2.2.2.1) h s) sv ev' c := by
  obtain ⟨ℓ₀, hiff, hcast⟩ := T.heq_unitL_castTarget (hreaders := hreaders) laws ρ hv
    (gateFold far dualL nextPort gate W Q) ℓ.2.1
  have hG := hiff.mp hc.1
  have hout := T.heq_unitL_outer (hreaders := hreaders) laws far dualL nextPort hA hT W Q eC ρ ℓ.2.2 hc.2.1
  have hnest := T.unitL_nestStrip (hreaders := hreaders) laws far dualL nextPort gate gl hA hT hgl hgate htop W Q eC
    ρ _ hc.2.1.2.1.1 ℓ₀ hG
  have hF := T.unitL_comp (hreaders := hreaders) hA ρ _ _ ℓ hc
  refine T.mrow_typedVal_heq laws ML (stripOut_eq far dualL nextPort W Q Y).symm lin ρ _ _ ℓ _ ?_ h s sv ev ev' c
  rw [hF, hnest]
  exact T.heq_matrix_mul (stripOut_eq far dualL nextPort W Q Y).symm hv.symm rfl _ _ _ _ hout hcast

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
