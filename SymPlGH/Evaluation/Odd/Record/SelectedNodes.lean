module

public import SymPlGH.Evaluation.Odd.Record.SelectedTransport

/-!
# The nodes of the reference tree keep the selected parts

Lemma 14.34 (along a strand from its start a
continuation keeps the position; at a branch with the list `h` only the position `h_c(i)`
survives on the output side), Lemmas 13.27 and 13.25.

On consistent labels the value at the unit of a labelled term is computed from those of its
children: the identity is `1`, a reader is its reader, a composite is the product of the values of
its two maps, and a tensor product is the tensor rule of the two values (`unitOf_comp`,
`unitOf_tensor`, `unitOf_id`, `unitOf_read`). Keeping the selected parts (`SelMap`) passes through
these nodes: through a composite with the positions in the middle shared (`selMap_comp`), and
through a tensor product with the input positions of the first map moved by the list of the
second branch (`selMap_tensor`, Lemma 13.27).

The node rules hold for the terms with lifts of the labelled frame (Lemmas 13.25 and 13.27),
the resolutions read through the twists: on labels consistent in `G ⋊ H` the value of a composite
is the product of the values of its maps and that of a tensor product is the tensor rule with the
left word passed at its two lifts (`liftUnitOf_comp`, `liftUnitOf_tensor`, `liftUnitOf_id`,
`liftUnitOf_read`). The rules of the datum are their cases at the trivial lifts
(`unitOf_eq_liftUnitOf`, `consistentNode_iff_lift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- The value at the unit of a labelled term. -/
abbrev unitOf (laws : R.Laws) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K :=
  atUnit (R.regAlgebra laws) (R.termOf laws e ℓ)

/-- The value at the unit of a labelled term with lifts, its resolutions read through the twists. -/
abbrev liftUnitOf (laws : R.Laws) {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {H : Type} [Group H]
    (σ : Fin n → H) (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
    (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
    Matrix (R.Reg × WordIdx dim v) (R.Reg × WordIdx dim u) L.K :=
  atUnit (R.regAlgebra laws)
    (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ e ℓ)

variable {R}

/-- The value at the unit of a labelled term of the datum is the value with lifts at the trivial lifts. -/
theorem unitOf_eq_liftUnitOf (laws : R.Laws) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    R.unitOf laws e ℓ = R.liftUnitOf laws R.letterDim (fun _ => (1 : Unit)) (fun _ => R.refPassage laws)
      R.signatureMat (fun _ => 1) R.readerCount (fun _ => R.wordReader) () e ℓ := by
  change atUnit (R.regAlgebra laws) (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat
    R.resolution R.readerCount R.wordReader e ℓ) = _
  rw [R.term_eq_liftTerm laws e ℓ]

section Lifted

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]

/-- **The value of a consistent composite with lifts is the product of the values of its maps.** -/
theorem liftUnitOf_comp (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
    (hBmul : ∀ t t', B (t * t') = B t * B t') (hBu : ∀ t, B t * R.adj (B t) = 1)
    (hBm : ∀ t, B t * R.mul = R.mul * (B t ⊗ₖ B t))
    (hact : ∀ t g, B t * R.slotAction g = R.slotAction (act t g) * B t) (ρ : H) {u v w : List (Fin n)}
    (f : Expr S u v) (g : Expr S v w) (ℓ : Expr.Labels R.Perms readers (Expr.comp f g))
    (hc : R.LiftConsistentNode laws dim σ P mat B act readers ρ (Expr.comp f g) ℓ) :
    R.liftUnitOf laws dim σ P mat B readers Θ ρ (Expr.comp f g) ℓ =
      R.liftUnitOf laws dim σ P mat B readers Θ ρ g ℓ.2.2 * R.liftUnitOf laws dim σ P mat B readers Θ ρ f ℓ.2.1 := by
  change atUnit (R.regAlgebra laws) (Expr.resolve (R.conjResolution (B (nodeTwist σ u w ρ)) ℓ.1)
    (compNode (R.regAlgebra laws)
      (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ g ℓ.2.2)
      (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ f ℓ.2.1))) = _
  rw [R.compNode_liftTerm_eq laws dim σ P mat B readers Θ ρ g ℓ.2.2 f ℓ.2.1, R.atUnit_resolve_twistedBy (hBu _)
    (R.liftComp_twistedBy laws dim σ P mat B act readers Θ hBmul hBm hact ρ f g ℓ.2.1 ℓ.2.2) ℓ.1]
  simp [hc.2.2]

/-- **The value of a consistent tensor product with lifts is the tensor rule of the values of its maps**, the left
word passed forward at its lift in the input and back at its lift in the completion of the first map
(Lemma 13.25). -/
theorem liftUnitOf_tensor (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
    (hBmul : ∀ t t', B (t * t') = B t * B t') (hBu : ∀ t, B t * R.adj (B t) = 1)
    (hBm : ∀ t, B t * R.mul = R.mul * (B t ⊗ₖ B t))
    (hact : ∀ t g, B t * R.slotAction g = R.slotAction (act t g) * B t)
    (hPL : ∀ l a, (P l a).PassLeft (R.regAlgebra laws))
    (hrel : ∀ (w : List (Fin n)) (b d : H) (g : R.Perms),
      (wordPassageAt σ P w d).cinv * ((1 : Matrix (WordIdx dim w) (WordIdx dim w) L.K) ⊗ₖ
        (R.slotAction g * B (d⁻¹ * b))) * (wordPassageAt σ P w b).c =
        (R.slotAction g * B (d⁻¹ * b)) ⊗ₖ (1 : Matrix (WordIdx dim w) (WordIdx dim w) L.K))
    (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g))
    (hc : R.LiftConsistentNode laws dim σ P mat B act readers ρ (Expr.tensor f g) ℓ) :
    R.liftUnitOf laws dim σ P mat B readers Θ ρ (Expr.tensor f g) ℓ =
      (tensorConjAt (R.regAlgebra laws) (wordPassageAt σ P u (leftLift σ (u ++ u') ρ))
          (wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ)))
          (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ
            (leftLift σ v' ρ) f ℓ.2.1)
          (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ g
            ℓ.2.2)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim v v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim u u')) := by
  change atUnit (R.regAlgebra laws) (Expr.resolve (R.conjResolution (B (nodeTwist σ (u ++ u') (v ++ v') ρ)) ℓ.1)
    ((tensorNodeAt (R.regAlgebra laws) (wordPassageAt σ P u (leftLift σ (u ++ u') ρ))
        (wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ)))
        (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ
          (leftLift σ v' ρ) f ℓ.2.1)
        (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ g
          ℓ.2.2)).submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim v v'))
      (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg)) (appendEquiv dim u u')))) = _
  rw [tensorNodeAt, R.leftExtend_submatrix laws, R.atUnit_resolve_twistedBy (hBu _)
    (R.liftTensor_twistedBy laws dim σ P mat B act readers Θ hBmul hBu hBm hact hPL hrel ρ f g ℓ.2.1 ℓ.2.2) ℓ.1]
  simp [hc.2.2]

/-- The value of a consistent identity with lifts is the identity. -/
theorem liftUnitOf_id (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
    (hB1 : B 1 = 1) (ρ : H) (w : List (Fin n)) (g : Expr.Labels R.Perms readers (Expr.id (S := S) w))
    (hc : R.LiftConsistentNode laws dim σ P mat B act readers ρ (Expr.id w) g) :
    R.liftUnitOf laws dim σ P mat B readers Θ ρ (Expr.id w) g = 1 := by
  change atUnit (R.regAlgebra laws) (Expr.resolve (R.conjResolution (B (nodeTwist σ w w ρ)) g)
    (leftExtend (R.regAlgebra laws)
      (conjugate (wordPassageAt σ P w (leftLift σ w ρ)) (wordPassageAt σ P w (leftLift σ w ρ)) 1))) = 1
  rw [conjugate_one, nodeTwist_self, hB1, R.conjResolution_one, R.atUnit_resolve_twisted (R.twisted_one_one laws) g]
  have h1 : (1 : R.Perms) = g := hc.symm
  simp [h1]

/-- The value of a consistent reader with lifts is its reader at its lift. -/
theorem liftUnitOf_read (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
    (hB1 : B 1 = 1) (hΘ : ∀ l a i, R.TwistedBy laws 1 (Θ l a i)) (ρ : H) (a : Fin n)
    (ℓ : Expr.Labels R.Perms readers (Expr.read (S := S) a))
    (hc : R.LiftConsistentNode laws dim σ P mat B act readers ρ (Expr.read a) ℓ) :
    R.liftUnitOf laws dim σ P mat B readers Θ ρ (Expr.read a) ℓ = Θ (leftLift σ [a] ρ) a ℓ.2 := by
  change atUnit (R.regAlgebra laws) (Expr.resolve (R.conjResolution (B (nodeTwist σ [a] [a] ρ)) ℓ.1)
    (leftExtend (R.regAlgebra laws) (Θ (leftLift σ [a] ρ) a ℓ.2))) = _
  have hΘa : R.Twisted laws 1 (Θ (leftLift σ [a] ρ) a ℓ.2) := by
    rw [twisted_iff_twistedBy, laws.slotAction_one]
    exact hΘ _ a ℓ.2
  rw [nodeTwist_self, hB1, R.conjResolution_one, R.atUnit_resolve_twisted hΘa ℓ.1]
  have h1 : (1 : R.Perms) = ℓ.1 := hc.symm
  simp [h1]

end Lifted

/-- **The value of a consistent composite is the product of the values of its maps.** -/
theorem unitOf_comp (laws : R.Laws) {u v w : List (Fin R.letters)} (f : Expr R.signature u v)
    (g : Expr R.signature v w) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f g))
    (hc : R.ConsistentNode laws (Expr.comp f g) ℓ) :
    R.unitOf laws (Expr.comp f g) ℓ = R.unitOf laws g ℓ.2.2 * R.unitOf laws f ℓ.2.1 := by
  rw [R.unitOf_eq_liftUnitOf laws, R.unitOf_eq_liftUnitOf laws, R.unitOf_eq_liftUnitOf laws]
  exact R.liftUnitOf_comp laws R.letterDim (fun _ => (1 : Unit)) (fun _ => R.refPassage laws) R.signatureMat
    (fun _ => 1) (fun _ g => g) R.readerCount (fun _ => R.wordReader) (fun _ _ => (Matrix.mul_one 1).symm)
    (fun _ => by rw [R.adj_one_reg, Matrix.mul_one])
    (fun _ => by rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one])
    (fun _ _ => by rw [Matrix.one_mul, Matrix.mul_one]) () f g ℓ ((R.consistentNode_iff_lift laws _ ℓ).mp hc)

/-- **The value of a consistent tensor product is the tensor rule of the values of its maps.** -/
theorem unitOf_tensor (laws : R.Laws) {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v)
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g))
    (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ) :
    R.unitOf laws (Expr.tensor f g) ℓ =
      (tensorConj (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (R.termOf laws f ℓ.2.1)
        (R.termOf laws g ℓ.2.2)).submatrix (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim v v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')) := by
  rw [R.unitOf_eq_liftUnitOf laws, R.liftUnitOf_tensor laws R.letterDim (fun _ => (1 : Unit))
    (fun _ => R.refPassage laws) R.signatureMat (fun _ => 1) (fun _ g => g) R.readerCount (fun _ => R.wordReader)
    (fun _ _ => (Matrix.mul_one 1).symm) (fun _ => by rw [R.adj_one_reg, Matrix.mul_one])
    (fun _ => by rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one])
    (fun _ _ => by rw [Matrix.one_mul, Matrix.mul_one]) (fun _ a => R.passLeft_letter laws a)
    (R.trivialLift_rel laws) () f g ℓ ((R.consistentNode_iff_lift laws _ ℓ).mp hc), wordPassageAt_const,
    tensorConjAt_self]
  dsimp only [termOf]
  rw [R.term_eq_liftTerm laws f ℓ.2.1, R.term_eq_liftTerm laws g ℓ.2.2]

/-- The value of a consistent identity is the identity. -/
theorem unitOf_id (laws : R.Laws) (w : List (Fin R.letters))
    (g : Expr.Labels R.Perms R.readerCount (Expr.id (S := R.signature) w))
    (hc : R.ConsistentNode laws (Expr.id w) g) : R.unitOf laws (Expr.id w) g = 1 := by
  rw [R.unitOf_eq_liftUnitOf laws]
  exact R.liftUnitOf_id laws R.letterDim (fun _ => (1 : Unit)) (fun _ => R.refPassage laws) R.signatureMat
    (fun _ => 1) (fun _ g => g) R.readerCount (fun _ => R.wordReader) rfl () w g
    ((R.consistentNode_iff_lift laws _ g).mp hc)

/-- The value of a consistent reader is the reader at its slot. -/
theorem unitOf_read (laws : R.Laws) (a : Fin R.letters)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.read (S := R.signature) a))
    (hc : R.ConsistentNode laws (Expr.read a) ℓ) : R.unitOf laws (Expr.read a) ℓ = R.wordReader a ℓ.2 := by
  rw [R.unitOf_eq_liftUnitOf laws]
  exact R.liftUnitOf_read laws R.letterDim (fun _ => (1 : Unit)) (fun _ => R.refPassage laws) R.signatureMat
    (fun _ => 1) (fun _ g => g) R.readerCount (fun _ => R.wordReader) rfl
    (fun _ a i => R.wordReader_twistedBy_one laws a i) () a ℓ ((R.consistentNode_iff_lift laws _ ℓ).mp hc)

end RecordDatum

/-! ## The node rules over typed letters -/

section Reindex

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ] {Y Y' : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

/-- The product law of a passage survives a renumbering of its carrier. -/
theorem RefPassage.PassLeft.reindex {A : RegAlgebra Λ 𝕜} {P : RefPassage Λ Y 𝕜} (hP : P.PassLeft A) (e : Y' ≃ Y) :
    (P.reindex e).PassLeft A := by
  intro x
  obtain ⟨K, ⟨w, hw⟩, hK⟩ := hP x
  refine ⟨K.submatrix (Prod.map e id) (Prod.map e id), ⟨fun y' y t => w (e y') (e y) t, fun y' v y s => hw _ _ _ _⟩, ?_⟩
  change P.c.submatrix (Prod.map e id) (Prod.map id e) * (leftMulR A x ⊗ₖ (1 : Matrix Y' Y' 𝕜)) =
    K.submatrix (Prod.map e id) (Prod.map e id) * P.c.submatrix (Prod.map e id) (Prod.map id e)
  rw [kron_one_submatrix e, show (Prod.map id ⇑e : Λ × Y' → Λ × Y) = ⇑((Equiv.refl Λ).prodCongr e) from rfl,
    Matrix.submatrix_mul_equiv, hK, show (Prod.map ⇑e id : Y' × Λ → Y × Λ) = ⇑(e.prodCongr (Equiv.refl Λ)) from rfl,
    Matrix.submatrix_mul_equiv]

/-- The unit law of a passage survives a renumbering of its carrier. -/
theorem RefPassage.PassUnit.reindex {A : RegAlgebra Λ 𝕜} {P : RefPassage Λ Y 𝕜} (hP : P.PassUnit A) (e : Y' ≃ Y) :
    (P.reindex e).PassUnit A := by
  intro y' v y
  have h := hP (e y') v (e y)
  simp only [e.injective.eq_iff] at h
  exact h

end Reindex

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- The passages of the typed letters satisfy the product law. -/
theorem passLeft_passage (laws : R.Laws) (l : H) (a : Fin n) : (T.passage laws l a).PassLeft (R.regAlgebra laws) :=
  (R.passLeft_letter laws (T.lo l a)).reindex _

/-- The passages of the typed letters satisfy the unit law. -/
theorem passUnit_passage (laws : R.Laws) (l : H) (a : Fin n) : (T.passage laws l a).PassUnit (R.regAlgebra laws) :=
  (R.passUnit_letter laws (T.lo l a)).reindex _

/-- The typed readers commute with left multiplication. -/
theorem twistedBy_liftedReader (laws : R.Laws) (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (l : H) (a : Fin n) (i : Fin (readers a)) :
    R.TwistedBy laws 1 (T.liftedReader readers hreaders l a i) :=
  (R.wordReader_twistedBy_one laws (T.lo l a) _).submatrix _ _

/-- The typed readers commute with the right action of their letter at its lift. -/
theorem rightLin_liftedReader (laws : R.Laws) (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (l : H) (a : Fin n) (i : Fin (readers a)) :
    RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) [a] l) (wordPassageAt T.σ (T.passage laws) [a] l)
      (T.liftedReader readers hreaders l a i) := by
  rw [T.wordPassageAt_eq_reindex laws [a] l]
  exact RightLin.reindex (T.wordEquiv [a] l).symm (T.wordEquiv [a] l).symm
    (fun z => passRightAct_reindex _ _ _ _ rfl rfl z) (fun z => passRightAct_reindex _ _ _ _ rfl rfl z)
    (R.reader_rightLin laws (T.lo l a) _)

variable {S : CouponSignature n}

/-- **The value at the unit of a labelled term over typed letters** (the probe of the lifted record, Lemma 14.37 in the
labelled frame): the term with lifts over the passages and the readers of the typed letters, its resolutions read
through the twist `A`. -/
abbrev unitL (laws : R.Laws) (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
    (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
    Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K :=
  R.liftUnitOf laws T.dim T.σ (T.passage laws) mat A readers (T.liftedReader readers hreaders) ρ e ℓ

variable {laws : R.Laws} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The value at the unit over typed letters is twisted by its stored list** (K1 for the typed letters). -/
theorem unitL_twistedBy (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) :
    R.TwistedBy laws (R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ))
      (T.unitL laws mat A readers hreaders ρ e ℓ) :=
  R.liftTerm_twistedBy laws T.dim T.σ (T.passage laws) mat A hA.mul_hom readers (T.liftedReader readers hreaders) ρ e ℓ

/-- **The value at the unit over typed letters is right-linear** between the passages of its words at their lifts. -/
theorem unitL_rightLin (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) :
    RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ))
      (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v ρ)) (T.unitL laws mat A readers hreaders ρ e ℓ) :=
  R.liftTerm_rightLin laws T.dim T.σ (T.passage laws) (T.passLeft_passage laws) (T.passUnit_passage laws) mat A
    hA.mul_hom hA.mul_adj readers (T.liftedReader readers hreaders) (T.rightLin_liftedReader laws readers hreaders)
    ρ e ℓ

/-- The lifted unit of a composite is the product of the lifted units of the factors. -/
theorem unitL_comp (hA : TwistLaws R A act) (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp f g) ℓ) :
    T.unitL laws mat A readers hreaders ρ (Expr.comp f g) ℓ =
      T.unitL laws mat A readers hreaders ρ g ℓ.2.2 * T.unitL laws mat A readers hreaders ρ f ℓ.2.1 :=
  R.liftUnitOf_comp laws T.dim T.σ (T.passage laws) mat A act readers (T.liftedReader readers hreaders) hA.mul
    hA.mul_adj hA.mul_hom hA.slotAction ρ f g ℓ hc

/-- The lifted unit of a tensor product is the Kronecker product of the lifted units, reindexed. -/
theorem unitL_tensor (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {u v u' v' : List (Fin n)}
    (f : Expr S u v) (g : Expr S u' v') (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor f g) ℓ) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor f g) ℓ =
      (tensorConjAt (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
          (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
          (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => R.conjResolution (A t) g)
            readers (T.liftedReader readers hreaders) (leftLift T.σ v' ρ) f ℓ.2.1)
          (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => R.conjResolution (A t) g)
            readers (T.liftedReader readers hreaders) ρ g ℓ.2.2)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim v v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim u u')) :=
  R.liftUnitOf_tensor laws T.dim T.σ (T.passage laws) mat A act readers (T.liftedReader readers hreaders) hA.mul
    hA.mul_adj hA.mul_hom hA.slotAction (T.passLeft_passage laws)
    (fun w b d g => wordPassageAt_twist hT hA w b d g) ρ f g ℓ hc

/-- The lifted unit of an identity is the identity. -/
theorem unitL_id (hA : TwistLaws R A act) (ρ : H) (w : List (Fin n))
    (g : Expr.Labels R.Perms readers (Expr.id (S := S) w))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.id w) g) :
    T.unitL laws mat A readers hreaders ρ (Expr.id w) g = 1 :=
  R.liftUnitOf_id laws T.dim T.σ (T.passage laws) mat A act readers (T.liftedReader readers hreaders) hA.one ρ w g hc

/-- The lifted unit of a reader is the lifted reader. -/
theorem unitL_read (hA : TwistLaws R A act) (ρ : H) (a : Fin n)
    (ℓ : Expr.Labels R.Perms readers (Expr.read (S := S) a))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.read a) ℓ) :
    T.unitL laws mat A readers hreaders ρ (Expr.read a) ℓ =
      T.liftedReader readers hreaders (leftLift T.σ [a] ρ) a ℓ.2 :=
  R.liftUnitOf_read laws T.dim T.σ (T.passage laws) mat A act readers (T.liftedReader readers hreaders) hA.one
    (T.twistedBy_liftedReader laws readers hreaders) ρ a ℓ hc

/-- **Composites over typed letters keep the selected parts** (positions shared in the middle, at the middle lift). -/
theorem selMapL_comp (hA : TwistLaws R A act) (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp f g) ℓ)
    {p q r : ℕ → ℕ}
    (hf : T.SelMapL laws (T.unitL laws mat A readers hreaders ρ f ℓ.2.1) (leftLift T.σ u ρ) p (leftLift T.σ v ρ) q)
    (hg : T.SelMapL laws (T.unitL laws mat A readers hreaders ρ g ℓ.2.2) (leftLift T.σ v ρ) q (leftLift T.σ w ρ) r) :
    T.SelMapL laws (T.unitL laws mat A readers hreaders ρ (Expr.comp f g) ℓ) (leftLift T.σ u ρ) p
      (leftLift T.σ w ρ) r := by
  rw [T.unitL_comp hA ρ f g ℓ hc]
  exact LiftedLetters.SelMapL.comp T hf hg

/-- **Tensor products over typed letters keep the selected parts** (Lemmas 13.27 and 13.25): the input positions
of the first map are moved by the stored list of the second branch to the input lift of the first map, which the
left word passes between its two lifts. -/
theorem selMapL_tensor (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v)
    (g : Expr S u' v') (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor f g) ℓ)
    {p q p' q' : ℕ → ℕ}
    (hf : T.SelMapL laws (T.unitL laws mat A readers hreaders (leftLift T.σ v' ρ) f ℓ.2.1)
      (leftLift T.σ u (leftLift T.σ v' ρ))
      (R.movePos (Expr.top g ℓ.2.2) (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))) p)
      (leftLift T.σ v (leftLift T.σ v' ρ)) q)
    (hg : T.SelMapL laws (T.unitL laws mat A readers hreaders ρ g ℓ.2.2) (leftLift T.σ u' ρ) p'
      (leftLift T.σ v' ρ) q') :
    T.SelMapL laws (T.unitL laws mat A readers hreaders ρ (Expr.tensor f g) ℓ)
      (leftLift T.σ (u ++ u') ρ) (R.appendPos (T.word u (leftLift T.σ (u ++ u') ρ)) p p')
      (leftLift T.σ (v ++ v') ρ) (R.appendPos (T.word v (leftLift T.σ (v ++ v') ρ)) q q') := by
  have hAu : R.adj (A (nodeTwist T.σ u' v' ρ)) * A (nodeTwist T.σ u' v' ρ) = 1 := hA.adj_mul _
  have hrel := wordPassageAt_twist hT hA u (leftLift T.σ (u ++ u') ρ) (leftLift T.σ u (leftLift T.σ v' ρ))
    (Expr.top g ℓ.2.2)
  rw [arm_twist] at hrel
  have hconj := T.selAtL_twist hA hT hR (Expr.top g ℓ.2.2) (nodeTwist T.σ u' v' ρ) u (leftLift T.σ (u ++ u') ρ)
    (leftLift T.σ u (leftLift T.σ v' ρ)) (arm_twist T.σ u v' u' ρ) p
  have key := R.tensorConjAt_sel laws (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
    (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
    (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ)))
    (R.mulHom_mul (R.slotAction_mul_eq laws _) (hA.mul_hom _))
    (ψ := R.adj (A (nodeTwist T.σ u' v' ρ)) * R.slotAction (Expr.top g ℓ.2.2)⁻¹)
    (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A _), hA.mul_adj, Matrix.one_mul, ← laws.slotAction_mul,
        mul_inv_cancel, laws.slotAction_one])
    (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.slotAction _), ← laws.slotAction_mul, inv_mul_cancel,
        laws.slotAction_one, Matrix.one_mul, hAu])
    hrel (Ts := T.selAtL laws u (leftLift T.σ (u ++ u') ρ) p)
    (Ths := T.selAtL laws u (leftLift T.σ u (leftLift T.σ v' ρ))
      (R.movePos (Expr.top g ℓ.2.2) (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))) p))
    (Tq := T.selAtL laws v (leftLift T.σ v (leftLift T.σ v' ρ)) q) (St := T.selAtL laws u' (leftLift T.σ u' ρ) p')
    (Sq := T.selAtL laws v' (leftLift T.σ v' ρ) q')
    (T.selAtL_rightLin laws u _ p) (T.selAtL_rightLin laws u _ _) hconj
    (T.unitL_rightLin (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA (leftLift T.σ v' ρ) f
      ℓ.2.1)
    (T.unitL_twistedBy (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ g ℓ.2.2)
    (fun x => T.selAtL_leftLinear laws v' _ q' x) hf hg
  have hu : wordPerm T.σ u * leftLift T.σ (u ++ u') ρ = leftLift T.σ u' ρ := wordPerm_mul_leftLift_append T.σ u u' ρ
  have hv : wordPerm T.σ v * leftLift T.σ (v ++ v') ρ = leftLift T.σ v' ρ := wordPerm_mul_leftLift_append T.σ v v' ρ
  unfold SelMapL
  rw [T.unitL_tensor hA hT ρ f g ℓ hc, T.selAtL_append laws, T.selAtL_append laws, hu, hv,
    leftLift_append T.σ v v' ρ, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, key]

end LiftedLetters

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The value at the unit of a labelled term of the datum is the value over the letters at the trivial lifts. -/
theorem unitOf_eq_unitL_trivial (laws : R.Laws) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    R.unitOf laws e ℓ =
      R.trivialLetters.unitL laws R.signatureMat (fun _ => 1) R.readerCount (fun _ _ => rfl) () e ℓ := by
  rw [R.unitOf_eq_liftUnitOf laws e ℓ]
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
