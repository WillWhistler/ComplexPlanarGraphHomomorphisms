module

public import SymPlGH.Evaluation.Odd.Record.LiftedStripNest
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRead
public import SymPlGH.Evaluation.Odd.Record.LiftedReadRows

/-!
# Word subdivisions read at their far and dual words, at the lifts

Section 14 (a word subdivision `v` (Section 12) with the child
t : Q -> Y , a bent disk whose old legs are read at their positions), read in the labelled frame of Section 14.

The entry of a word subdivision is the gate of its word followed by the readers of the far word and of the dual word
(`readFold`). At the lifts the identities of the outer words around the child carry the readers of the far word through
the stored list `α_g A_t` of the child with the dual identity, `g` its top label: `A_t` carries them to the lift of the
far word at the output with their indices, and `α_g` moves their positions on the sorts of the typed letters there
(`selAtL_twist`); the readers of the dual word keep their positions. A selected output word carrying those positions
absorbs the readers (`selAtL_mul_readRest`), so the probe row of the read subdivision at such an output selected word
is that of the nested subdivision without readers (`mrow_readStrip_eq_nest`).

* `top_readsOn_of_liftConsistent`: at consistent labels at the lifts the label at the root of a layer of readers is
  `1`;
* `selAtL_relL`, `selAtL_relL₃`: the transported readers of a concatenation act factor by factor on a relative tensor
  product (through `firstOn_relTensorP` and `passOn_relTensorP`);
* `selAtL_mul_agree`: two transported readers of a word at agreeing positions multiply to the first;
* `MultLines.mrow_absorb`, `mrow_typedVal_absorb`: the probe rows at an output selected word see a map through its
  selection there only;
* `mrow_readComp_eq`, `mrow_readStrip_eq_nest`: the read composite, and the read word subdivision, at an output
  selected word carrying the reader positions;
* `pos_outSelL_readComp`, `mrow_readComp_eq_of_sel`, `mrow_readStrip_eq_nest_of_sel`: the output selected word of a
  read composite read from an input selected word carries those positions (`outSelL`, `moveSel`), so the same holds
  there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (castTarget readsOn)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The transported readers on relative tensor products -/

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (laws : R.Laws)

/-- **The transported readers of a concatenation act factor by factor on a relative tensor product** (Lemma 13.19): the
readers of the first word on the first factor, those of the second word at the lift after the first on the second. -/
theorem selAtL_relL (u u' : List (Fin n)) (l : H) (p p' : ℕ → ℕ) (x : R.Reg × WordIdx T.dim u → L.K)
    (y : R.Reg × WordIdx T.dim u' → L.K) :
    T.selAtL laws (u ++ u') l (R.appendPos (T.word u l) p p') *ᵥ T.relL laws u u' l x y =
      T.relL laws u u' l (T.selAtL laws u l p *ᵥ x) (T.selAtL laws u' (wordPerm T.σ u * l) p' *ᵥ y) := by
  have hrel : T.relL laws u u' l x y = relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l) x y ∘
      (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim u u')) := rfl
  have h₂ := passOn_relTensorP laws (wordPassageAt T.σ (T.passage laws) u l)
    (T.selAtL laws u' (wordPerm T.σ u * l) p') (fun z => T.selAtL_leftLinear laws u' _ p' z) x y
  have h₁ := firstOn_relTensorP laws (wordPassageAt T.σ (T.passage laws) u l) (T.selAtL laws u l p)
    (T.selAtL_rightLin laws u l p) x (T.selAtL laws u' (wordPerm T.σ u * l) p' *ᵥ y)
  rw [T.selAtL_append laws u u' l p p', hrel, Matrix.submatrix_mulVec_equiv, Function.comp_assoc,
    Equiv.self_comp_symm, Function.comp_id, ← Matrix.mulVec_mulVec, h₂, h₁]
  rfl

/-- **Two transported readers of a word at agreeing positions multiply to the first** (`Θ_i Θ_i = Θ_i`). -/
theorem selAtL_mul_agree (u : List (Fin n)) (l : H) (p q : ℕ → ℕ) (h : R.Agree (T.word u l) p q) :
    T.selAtL laws u l p * T.selAtL laws u l q = T.selAtL laws u l p := by
  have hm := R.selAt_mul laws (T.word u l) p q
  simp only [h, ↓reduceIte] at hm
  unfold selAtL
  rw [show (Prod.map id ⇑(T.wordEquiv u l).symm : R.Reg × WordIdx T.dim u → _) =
      ⇑((Equiv.refl R.Reg).prodCongr (T.wordEquiv u l).symm) from rfl, Matrix.submatrix_mul_equiv, hm]

omit T laws in
/-- Positions split at a word and joined back. -/
theorem appendPos_split (w : List (Fin R.letters)) (p : ℕ → ℕ) : R.appendPos w p (fun k => p (k + w.length)) = p := by
  funext k
  unfold RecordDatum.appendPos
  split_ifs with hk
  · rfl
  · change p (k - w.length + w.length) = p k
    congr 1
    omega

/-- **The transported readers of three words act factor by factor** on nested relative tensor products. -/
theorem selAtL_relL₃ (u v w : List (Fin n)) (l l₂ l₃ : H) (h₂ : l₂ = wordPerm T.σ u * l)
    (h₃ : l₃ = wordPerm T.σ v * l₂) (P : ℕ → ℕ) (x : R.Reg × WordIdx T.dim u → L.K)
    (y : R.Reg × WordIdx T.dim v → L.K) (z : R.Reg × WordIdx T.dim w → L.K) :
    T.selAtL laws (u ++ (v ++ w)) l P *ᵥ T.relL laws u (v ++ w) l x (T.relL laws v w l₂ y z) =
      T.relL laws u (v ++ w) l (T.selAtL laws u l P *ᵥ x)
        (T.relL laws v w l₂ (T.selAtL laws v l₂ (fun k => P (k + u.length)) *ᵥ y)
          (T.selAtL laws w l₃ (fun k => P (k + v.length + u.length)) *ᵥ z)) := by
  subst h₂ h₃
  have e₁ := appendPos_split (T.word u l) P
  have e₂ := appendPos_split (T.word v (wordPerm T.σ u * l)) (fun k => P (k + (T.word u l).length))
  rw [T.length_word] at e₁ e₂
  rw [T.length_word] at e₂
  conv_lhs => rw [← e₁, T.selAtL_relL laws u (v ++ w) l P, ← e₂, T.selAtL_relL laws v w]

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

/-! ## The top label of a layer of readers at the lifts -/

namespace SymPlGH.Record.Direct

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section TopReads

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {R₀ : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {readers : Fin R₀.letters → ℕ}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}

/-- **At consistent labels at the lifts the label at the root of a layer of readers is `1`.** -/
theorem top_readsOn_of_liftConsistent (hact : ∀ g, act 1 g = g) : ∀ (ρ : H) (ls : List (Fin R₀.letters))
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (readsOn (S := R₀.signature) ls)),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readsOn ls) ℓ →
      SymPlGH.Evaluation.Odd.Record.Expr.top (readsOn (S := R₀.signature) ls) ℓ = 1
  | _, [], _, h => h
  | ρ, a :: w, ℓ, h => by
      have h' : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.read (S := R₀.signature) a)
            (readsOn w)) ℓ := h
      obtain ⟨h1, h2, h3⟩ := h'
      have h1' : ℓ.2.1.1 = 1 := h1
      change ℓ.1 = 1
      rw [h3, top_readsOn_of_liftConsistent hact ρ w ℓ.2.2 h2, nodeTwist_self, hact]
      change ℓ.2.1.1 * 1 = 1
      rw [h1', mul_one]

end TopReads

end SymPlGH.Record.Direct

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (castTarget readsOn)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The readers of a read word subdivision at the lifts -/

namespace LiftedLetters

variable {R₀ : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters R R₀.letters H) (laws : R.Laws)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **Two reader layers around an identity on relative tensor products** (Lemma 14.34 at the lifts): the readers of the
first word read the first factor, the readers of the third word the third factor, the middle factor unread. -/
theorem unitL_readLayers_relL (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    (u₁ u₂ u₃ : List (Fin R₀.letters))
    (ℓD : Expr.Labels R.Perms readers
      (Expr.tensor (readsOn (S := R₀.signature) u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))))
    (hcD : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (readsOn (S := R₀.signature) u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))) ℓD)
    (x : R.Reg × WordIdx T.dim u₁ → L.K) (y : R.Reg × WordIdx T.dim u₂ → L.K) (z : R.Reg × WordIdx T.dim u₃ → L.K) :
    T.unitL laws mat A readers hreaders ρ
        (Expr.tensor (readsOn (S := R₀.signature) u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))) ℓD
        *ᵥ T.relL laws u₁ (u₂ ++ u₃) (leftLift T.σ (u₁ ++ (u₂ ++ u₃)) ρ) x
          (T.relL laws u₂ u₃ (leftLift T.σ (u₂ ++ u₃) ρ) y z) =
      T.relL laws u₁ (u₂ ++ u₃) (leftLift T.σ (u₁ ++ (u₂ ++ u₃)) ρ)
        (T.selAtL laws u₁ (leftLift T.σ (u₁ ++ (u₂ ++ u₃)) ρ) (readsPosL readers u₁ ℓD.2.1) *ᵥ x)
        (T.relL laws u₂ u₃ (leftLift T.σ (u₂ ++ u₃) ρ) y
          (T.selAtL laws u₃ (leftLift T.σ u₃ ρ) (readsPosL readers u₃ ℓD.2.2.2.2) *ᵥ z)) := by
  have hact : ∀ g, act 1 g = g := RecordDatum.one_act laws hA
  have t₃ := SymPlGH.Record.Direct.top_readsOn_of_liftConsistent (T := T) hact ρ u₃ ℓD.2.2.2.2 hcD.2.1.2.1
  have t₂ : Expr.top (Expr.tensor (Expr.id (S := R₀.signature) u₂) (readsOn u₃)) ℓD.2.2 = 1 := by
    change ℓD.2.2.1 = 1
    rw [hcD.2.1.2.2, t₃, RecordDatum.act_one_right laws hA, mul_one]
    exact hcD.2.1.1
  have h₁ : storedList R A 1 1 = 1 := by rw [storedList, laws.slotAction_one, hA.one, Matrix.mul_one]
  rw [T.unitL_tensor_relL laws hA hT ρ _ _ ℓD hcD, t₂, nodeTwist_self, h₁, Matrix.one_kronecker_one,
    Matrix.one_mulVec, T.unitL_readsOn readers hreaders hA hT _ u₁ ℓD.2.1 hcD.1, ← leftLift_append,
    T.unitL_tensor_relL laws hA hT ρ _ _ ℓD.2.2 hcD.2.1, t₃, nodeTwist_self, h₁, Matrix.one_kronecker_one,
    Matrix.one_mulVec, T.unitL_id hA _ u₂ ℓD.2.2.2.1 hcD.2.1.1, Matrix.one_mulVec,
    T.unitL_readsOn readers hreaders hA hT ρ u₃ ℓD.2.2.2.2 hcD.2.1.2.1]

/-- **The selected output absorbs the readers carried through the outer identities** (Sections 12 and 14 at the
lifts; Section 14): after the reader layers of the far and the dual word, the identities of the outer words
around a child carry the far readers through the stored list of the child to their positions moved by its top label,
and an output selection at those positions, and at the positions of the dual readers, absorbs them. -/
theorem selAtL_mul_readRest (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {u₁ u₂ u₃ Y : List (Fin R₀.letters)}
    (C : Expr R₀.signature u₂ Y)
    (ℓR : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := R₀.signature) u₁) (Expr.tensor C (Expr.id u₃))))
    (hcR : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃))) ℓR)
    (ℓD : Expr.Labels R.Perms readers
      (Expr.tensor (readsOn (S := R₀.signature) u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))))
    (hcD : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (readsOn (S := R₀.signature) u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))) ℓD) (P : ℕ → ℕ)
    (hF : R.Agree (T.word u₁ (leftLift T.σ (u₁ ++ (Y ++ u₃)) ρ)) P
      (R.movePos (Expr.top (Expr.tensor C (Expr.id u₃)) ℓR.2.2) (T.word u₁ (leftLift T.σ (u₁ ++ (Y ++ u₃)) ρ))
        (readsPosL readers u₁ ℓD.2.1)))
    (hD : R.Agree (T.word u₃ (leftLift T.σ u₃ ρ)) (fun k => P (k + Y.length + u₁.length))
      (readsPosL readers u₃ ℓD.2.2.2.2)) :
    T.selAtL laws (u₁ ++ (Y ++ u₃)) (leftLift T.σ (u₁ ++ (Y ++ u₃)) ρ) P *
        T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃))) ℓR *
        T.unitL laws mat A readers hreaders ρ
          (Expr.tensor (readsOn (S := R₀.signature) u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))) ℓD =
      T.selAtL laws (u₁ ++ (Y ++ u₃)) (leftLift T.σ (u₁ ++ (Y ++ u₃)) ρ) P *
        T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃))) ℓR := by
  rw [T.top_tensor_id_right laws hA ρ C u₃ ℓR.2.2 hcR.2.1] at hF
  have hbd : (leftLift T.σ (u₁ ++ (Y ++ u₃)) ρ)⁻¹ * leftLift T.σ (u₁ ++ (u₂ ++ u₃)) ρ =
      nodeTwist T.σ u₂ Y (leftLift T.σ u₃ ρ) := by
    rw [← nodeTwist_append_right, ← T.nodeTwist_append_left u₁]
    rfl
  have htw : (storedList R A (Expr.top C ℓR.2.2.2.1) (nodeTwist T.σ u₂ Y (leftLift T.σ u₃ ρ)) ⊗ₖ
        (1 : Matrix (WordIdx T.dim u₁) (WordIdx T.dim u₁) L.K)) *
        T.selAtL laws u₁ (leftLift T.σ (u₁ ++ (u₂ ++ u₃)) ρ) (readsPosL readers u₁ ℓD.2.1) =
      T.selAtL laws u₁ (leftLift T.σ (u₁ ++ (Y ++ u₃)) ρ)
          (R.movePos (Expr.top C ℓR.2.2.2.1) (T.word u₁ (leftLift T.σ (u₁ ++ (Y ++ u₃)) ρ))
            (readsPosL readers u₁ ℓD.2.1)) *
        (storedList R A (Expr.top C ℓR.2.2.2.1) (nodeTwist T.σ u₂ Y (leftLift T.σ u₃ ρ)) ⊗ₖ
          (1 : Matrix (WordIdx T.dim u₁) (WordIdx T.dim u₁) L.K)) :=
    T.selAtL_twist hA hT hR _ _ u₁ _ _ hbd _
  have hl₂ : leftLift T.σ (Y ++ u₃) ρ = wordPerm T.σ u₁ * leftLift T.σ (u₁ ++ (Y ++ u₃)) ρ :=
    (wordPerm_mul_leftLift_append T.σ u₁ (Y ++ u₃) ρ).symm
  have hl₃ : leftLift T.σ u₃ ρ = wordPerm T.σ Y * leftLift T.σ (Y ++ u₃) ρ :=
    (wordPerm_mul_leftLift_append T.σ Y u₃ ρ).symm
  refine T.matrix_eq_of_relL laws (leftLift T.σ (u₁ ++ (u₂ ++ u₃)) ρ) _ _ fun p i j => ?_
  rw [T.unitVec_split laws u₂ u₃ (leftLift T.σ (u₂ ++ u₃) ρ) j, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, T.unitL_readLayers_relL laws hA hT ρ u₁ u₂ u₃ ℓD hcD,
    T.unitL_sandwich_relL laws hA hT ρ u₁ u₃ C ℓR hcR, T.unitL_sandwich_relL laws hA hT ρ u₁ u₃ C ℓR hcR,
    Matrix.mulVec_mulVec (M := storedList R A (Expr.top C ℓR.2.2.2.1) (nodeTwist T.σ u₂ Y (leftLift T.σ u₃ ρ)) ⊗ₖ
      (1 : Matrix (WordIdx T.dim u₁) (WordIdx T.dim u₁) L.K)), htw, ← Matrix.mulVec_mulVec,
    T.selAtL_relL₃ laws u₁ Y u₃ _ _ _ hl₂ hl₃ P, T.selAtL_relL₃ laws u₁ Y u₃ _ _ _ hl₂ hl₃ P,
    Matrix.mulVec_mulVec (M := T.selAtL laws u₁ (leftLift T.σ (u₁ ++ (Y ++ u₃)) ρ) P),
    T.selAtL_mul_agree laws _ _ _ _ hF,
    Matrix.mulVec_mulVec (M := T.selAtL laws u₃ (leftLift T.σ u₃ ρ) fun k => P (k + Y.length + u₁.length)),
    T.selAtL_mul_agree laws _ _ _ _ hD]

end LiftedLetters

/-! ## The probe rows of a read word subdivision -/

namespace MultLines

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **Two matrices with the same selected values at an output selected word have the same probe rows there.** -/
theorem mrow_absorb {u v : List (Fin R.letters)}
    (V V' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v)
    (hsel : ∀ y, R.selAt laws v (R.posOf sv) *ᵥ (V *ᵥ y) = R.selAt laws v (R.posOf sv) *ᵥ (V' *ᵥ y))
    (c : Fin M.blocks) :
    ML.mrow V sv ev c = ML.mrow V' sv ev c := by
  funext p o q
  unfold mrow
  split_ifs with hu hq hb
  · subst hu
    unfold MultLines.basisRow MultLines.basisCoef
    simp only
    rw [hsel]
  · rfl
  · rfl
  · rfl

end MultLines

namespace LiftedLetters

variable {R₀ : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters R R₀.letters H) (laws : R.Laws)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **Values at the lifts with the same selected values at an output selected word have the same probe rows there.** -/
theorem mrow_typedVal_absorb {u v : List (Fin R₀.letters)} (lin ρ : H) (e e' : Expr R₀.signature u v)
    (ℓ : Expr.Labels R.Perms readers e) (ℓ' : Expr.Labels R.Perms readers e') (h : R.Perms) (s : H) (sv : SelWord R)
    (ev : sv.letters = T.word v (leftLift T.σ v ρ)) (c : Fin M.blocks)
    (hsel : T.selAtL laws v (leftLift T.σ v ρ) (R.posOf sv) * T.unitL laws mat A readers hreaders ρ e ℓ =
      T.selAtL laws v (leftLift T.σ v ρ) (R.posOf sv) * T.unitL laws mat A readers hreaders ρ e' ℓ') :
    ML.mrow (T.typedVal laws mat A readers hreaders lin ρ e ℓ h s) sv ev c =
      ML.mrow (T.typedVal laws mat A readers hreaders lin ρ e' ℓ' h s) sv ev c := by
  refine ML.mrow_absorb _ _ sv ev (fun y => ?_) c
  have hS : R.selAt laws (T.word v (leftLift T.σ v ρ)) (R.posOf sv) =
      (T.selAtL laws v (leftLift T.σ v ρ) (R.posOf sv)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv v (leftLift T.σ v ρ)))
        (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv v (leftLift T.σ v ρ))) := by
    unfold selAtL
    rw [Matrix.submatrix_submatrix]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp
  rw [hS, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  unfold typedVal
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hsel]

/-- **Reader layers absorbed by a selected output at the lifts** (Sections 12 and 14): a node
followed by reader layers on the outer words of its output, and then by the identities of those words around a child,
has, at an output selected word carrying the positions of the far readers moved by the top label of the child and
those
of the dual readers, the probe rows of the node followed by the identities around the child. -/
theorem mrow_readComp_eq (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) {Q u₁ u₂ u₃ Y : List (Fin R₀.letters)}
    (G : Expr R₀.signature Q (u₁ ++ (u₂ ++ u₃))) (C : Expr R₀.signature u₂ Y) (lin ρ : H)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁)
      (Expr.tensor (Expr.id u₂) (readsOn u₃)))) (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))))
        (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))) ℓ)
    (h : R.Perms) (s : H) (sv : SelWord R)
    (ev : sv.letters = T.word (u₁ ++ (Y ++ u₃)) (leftLift T.σ (u₁ ++ (Y ++ u₃)) ρ))
    (hF : R.Agree (T.word u₁ (leftLift T.σ (u₁ ++ (Y ++ u₃)) ρ)) (R.posOf sv)
      (R.movePos (Expr.top (Expr.tensor C (Expr.id u₃)) ℓ.2.2.2.2) (T.word u₁ (leftLift T.σ (u₁ ++ (Y ++ u₃)) ρ))
        (readsPosL readers u₁ ℓ.2.1.2.2.2.1)))
    (hD : R.Agree (T.word u₃ (leftLift T.σ u₃ ρ)) (fun k => R.posOf sv (k + Y.length + u₁.length))
      (readsPosL readers u₃ ℓ.2.1.2.2.2.2.2.2))
    (c : Fin M.blocks) :
    ML.mrow (T.typedVal laws mat A readers hreaders lin ρ (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁)
        (Expr.tensor (Expr.id u₂) (readsOn u₃)))) (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))) ℓ h s)
        sv ev c =
      ML.mrow (T.typedVal laws mat A readers hreaders lin ρ (Expr.comp G (Expr.tensor (Expr.id u₁)
        (Expr.tensor C (Expr.id u₃))))
        (Expr.top (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃))) ℓ.2.2 *
          act (nodeTwist T.σ (u₁ ++ (u₂ ++ u₃)) (u₁ ++ (Y ++ u₃)) ρ) (Expr.top G ℓ.2.1.2.1), ℓ.2.1.2.1, ℓ.2.2) h s)
        sv ev c := by
  have hc₁ : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp G (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃))))
      (Expr.top (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃))) ℓ.2.2 *
        act (nodeTwist T.σ (u₁ ++ (u₂ ++ u₃)) (u₁ ++ (Y ++ u₃)) ρ) (Expr.top G ℓ.2.1.2.1), ℓ.2.1.2.1, ℓ.2.2) :=
    ⟨hc.1.1, hc.2.1, rfl⟩
  refine T.mrow_typedVal_absorb laws ML lin ρ _ _ ℓ _ h s sv ev c ?_
  have key := T.selAtL_mul_readRest laws hA hT hR ρ C ℓ.2.2 hc.2.1 ℓ.2.1.2.2 hc.1.2.1 (R.posOf sv) hF hD
  rw [T.unitL_comp (hreaders := hreaders) hA ρ _ _ ℓ hc, T.unitL_comp (hreaders := hreaders) hA ρ _ _ ℓ.2.1 hc.1,
    T.unitL_comp (hreaders := hreaders) hA ρ _ _ _ hc₁, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    key]

variable (far dualL : Fin R₀.letters → Fin R₀.letters)
  (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
  (gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
    Expr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
  (gl : ∀ a Q, Expr.Labels R.Perms readers (gate a Q))

/-! ## Output selected words read from input selected words -/

variable (couponOutL : H → Fin R₀.signature.coupons → R.Perms → TSel readers → TSel readers)

/-- **The slots of the output selected word of a read composite at the lifts** (Sections 12 and 14):
a node followed by reader layers on the outer words of its output, and then by the identities of those words around a
child, outputs on the far word the slots of the far readers moved by the top label of the child with the dual
identity,
and on the dual word the slots of the dual readers. -/
theorem pos_outSelL_readComp
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    {Q u₁ u₂ u₃ Y : List (Fin R₀.letters)} (G : Expr R₀.signature Q (u₁ ++ (u₂ ++ u₃))) (C : Expr R₀.signature u₂ Y)
    (ρ : H) (ℓ : Expr.Labels R.Perms readers (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁)
      (Expr.tensor (Expr.id u₂) (readsOn u₃)))) (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))))
    (tu : TSel readers) (htu : tu.letters = Q) :
    (∀ k < u₁.length, (T.outSelL readers hreaders couponOutL ρ (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁)
        (Expr.tensor (Expr.id u₂) (readsOn u₃)))) (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))) ℓ tu).pos k =
      R.movePos (Expr.top (Expr.tensor C (Expr.id u₃)) ℓ.2.2.2.2) (T.word u₁ (leftLift T.σ (u₁ ++ (Y ++ u₃)) ρ))
        (readsPosL readers u₁ ℓ.2.1.2.2.2.1) k) ∧
    (∀ k < u₃.length, (T.outSelL readers hreaders couponOutL ρ (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁)
        (Expr.tensor (Expr.id u₂) (readsOn u₃)))) (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))) ℓ tu).pos
          (k + Y.length + u₁.length) = readsPosL readers u₃ ℓ.2.1.2.2.2.2.2.2 k) := by
  set x := T.outSelL readers hreaders couponOutL ρ G ℓ.2.1.2.1 tu with hx
  have hxl : x.letters = u₁ ++ (u₂ ++ u₃) := T.letters_outSelL couponLetters ρ G ℓ.2.1.2.1 tu htu
  set y := T.outSelL readers hreaders couponOutL ρ (Expr.tensor (readsOn (S := R₀.signature) u₁)
    (Expr.tensor (Expr.id u₂) (readsOn u₃))) ℓ.2.1.2.2 x with hy
  have hyl : y.letters = u₁ ++ (u₂ ++ u₃) := T.letters_outSelL couponLetters ρ _ ℓ.2.1.2.2 x hxl
  -- the parts of `y`: the far readers, the middle part, the dual readers
  set R₁ := T.outSelL readers hreaders couponOutL (leftLift T.σ (u₂ ++ u₃) ρ) (readsOn (S := R₀.signature) u₁)
    ℓ.2.1.2.2.2.1 (T.moveSel readers hreaders (Expr.top (Expr.tensor (Expr.id (S := R₀.signature) u₂) (readsOn u₃))
      ℓ.2.1.2.2.2.2) (leftLift T.σ u₁ (leftLift T.σ (u₂ ++ u₃) ρ)) (x.take u₁.length)) with hR₁
  set Mid := T.moveSel readers hreaders (Expr.top (readsOn (S := R₀.signature) u₃) ℓ.2.1.2.2.2.2.2.2)
    (leftLift T.σ u₂ (leftLift T.σ u₃ ρ)) ((x.drop u₁.length).take u₂.length) with hMid
  set R₃ := T.outSelL readers hreaders couponOutL ρ (readsOn (S := R₀.signature) u₃) ℓ.2.1.2.2.2.2.2.2
    ((x.drop u₁.length).drop u₂.length) with hR₃
  have hyR : y = R₁ ++ (Mid ++ R₃) := rfl
  have hl₁ : TSel.letters (x.take u₁.length) = u₁ := by rw [TSel.letters_take, hxl, List.take_left' rfl]
  have hR₁l : R₁.letters = u₁ := T.letters_outSelL_readsOn readers hreaders couponOutL _ u₁ _ _
    (by rw [T.letters_moveSel readers hreaders, hl₁])
  have hR₁n : R₁.length = u₁.length := by
    have := congrArg List.length hR₁l
    simpa [TSel.letters] using this
  have hMl : Mid.letters = u₂ := by
    rw [T.letters_moveSel readers hreaders, TSel.letters_take, TSel.letters_drop, hxl, List.drop_left' rfl,
      List.take_left' rfl]
  have hMn : Mid.length = u₂.length := by
    have := congrArg List.length hMl
    simpa [TSel.letters] using this
  have hd₃ : TSel.letters ((x.drop u₁.length).drop u₂.length) = u₃ := by
    rw [TSel.letters_drop, TSel.letters_drop, hxl, List.drop_left' rfl, List.drop_left' rfl]
  have hpR₁ : R₁.pos = readsPosL readers u₁ ℓ.2.1.2.2.2.1 :=
    T.pos_outSelL_readsOn readers hreaders couponOutL _ u₁ _ _ (by rw [T.letters_moveSel readers hreaders, hl₁])
  have hpR₃ : R₃.pos = readsPosL readers u₃ ℓ.2.1.2.2.2.2.2.2 :=
    T.pos_outSelL_readsOn readers hreaders couponOutL ρ u₃ _ _ hd₃
  have hytake : y.take u₁.length = R₁ := by rw [hyR, List.take_left' hR₁n]
  have hydrop : y.drop u₁.length = Mid ++ R₃ := by rw [hyR, List.drop_left' hR₁n]
  have hd₁ : TSel.letters (y.drop u₁.length) = u₂ ++ u₃ := by rw [TSel.letters_drop, hyl, List.drop_left' rfl]
  -- the output of the read composite
  have hout := T.pos_outSelL_tensor (hreaders := hreaders) couponLetters ρ (Expr.id (S := R₀.signature) u₁)
    (Expr.tensor C (Expr.id u₃)) ℓ.2.2 y hyl (T.word u₁ (leftLift T.σ (u₁ ++ (Y ++ u₃)) ρ)) (T.length_word _ _)
  have hin := T.pos_outSelL_tensor (hreaders := hreaders) couponLetters ρ C (Expr.id (S := R₀.signature) u₃)
    ℓ.2.2.2.2 (y.drop u₁.length) hd₁ (T.word Y (leftLift T.σ (Y ++ u₃) ρ)) (T.length_word _ _)
  have hmv : (T.moveSel readers hreaders (Expr.top (Expr.tensor C (Expr.id u₃)) ℓ.2.2.2.2)
      (leftLift T.σ u₁ (leftLift T.σ (Y ++ u₃) ρ)) (y.take u₁.length)).pos =
      R.movePos (Expr.top (Expr.tensor C (Expr.id u₃)) ℓ.2.2.2.2) (T.word u₁ (leftLift T.σ (u₁ ++ (Y ++ u₃)) ρ))
        (readsPosL readers u₁ ℓ.2.1.2.2.2.1) := by
    rw [hytake, T.pos_moveSel readers hreaders _ _ R₁ hR₁l, hpR₁, ← leftLift_append]
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · change TSel.pos (T.outSelL readers hreaders couponOutL ρ (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))
      ℓ.2.2 y) k = _
    rw [hout]
    unfold RecordDatum.appendPos
    rw [ite_eq_left (by rw [T.length_word]; exact hk)]
    exact congrFun hmv k
  · change TSel.pos (T.outSelL readers hreaders couponOutL ρ (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))
      ℓ.2.2 y) (k + Y.length + u₁.length) = _
    rw [hout]
    unfold RecordDatum.appendPos
    rw [ite_eq_right (by rw [T.length_word]; omega), T.length_word, hin]
    unfold RecordDatum.appendPos
    rw [ite_eq_right (by rw [T.length_word]; omega), T.length_word]
    change TSel.pos ((y.drop u₁.length).drop u₂.length) _ = _
    rw [hydrop, List.drop_left' hMn, hpR₃]
    congr 1
    omega

/-- **Reader layers absorbed by an output selected word read from an input selected word, at the lifts** (Section 14):
the output selected word of a read composite at the lifts carries the slots of its readers, those of the far
word moved by the top label of the child, so the read composite has there the probe rows of the node followed by the
identities around the child. -/
theorem mrow_readComp_eq_of_sel (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    {Q u₁ u₂ u₃ Y : List (Fin R₀.letters)} (G : Expr R₀.signature Q (u₁ ++ (u₂ ++ u₃))) (C : Expr R₀.signature u₂ Y)
    (lin ρ : H)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁)
      (Expr.tensor (Expr.id u₂) (readsOn u₃)))) (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))))
        (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))) ℓ)
    (h : R.Perms) (s : H) (tu : TSel readers) (htu : tu.letters = Q) (sv : SelWord R)
    (hsv : sv = T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ
      (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁) (Expr.tensor (Expr.id u₂) (readsOn u₃))))
        (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))) ℓ tu) (leftLift T.σ (u₁ ++ (Y ++ u₃)) ρ))
    (ev : sv.letters = T.word (u₁ ++ (Y ++ u₃)) (leftLift T.σ (u₁ ++ (Y ++ u₃)) ρ)) (c : Fin M.blocks) :
    ML.mrow (T.typedVal laws mat A readers hreaders lin ρ (Expr.comp (Expr.comp G (Expr.tensor (readsOn u₁)
        (Expr.tensor (Expr.id u₂) (readsOn u₃)))) (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃)))) ℓ h s)
        sv ev c =
      ML.mrow (T.typedVal laws mat A readers hreaders lin ρ (Expr.comp G (Expr.tensor (Expr.id u₁)
        (Expr.tensor C (Expr.id u₃))))
        (Expr.top (Expr.tensor (Expr.id u₁) (Expr.tensor C (Expr.id u₃))) ℓ.2.2 *
          act (nodeTwist T.σ (u₁ ++ (u₂ ++ u₃)) (u₁ ++ (Y ++ u₃)) ρ) (Expr.top G ℓ.2.1.2.1), ℓ.2.1.2.1, ℓ.2.2) h s)
        sv ev c := by
  obtain ⟨hF, hD⟩ := T.pos_outSelL_readComp couponOutL couponLetters G C ρ ℓ tu htu
  refine T.mrow_readComp_eq laws ML hA hT hR G C lin ρ ℓ hc h s sv ev (fun k hk => ?_) (fun k hk => ?_) c
  · rw [hsv, T.posOf_selWord readers hreaders]
    exact hF k (by rwa [T.length_word] at hk)
  · change R.posOf sv (k + Y.length + u₁.length) = _
    rw [hsv, T.posOf_selWord readers hreaders]
    exact hD k (by rwa [T.length_word] at hk)

/-- **The probe rows of a read word subdivision at an output selected word read from an input selected word are those
of the nested subdivision, at the lifts** (Section 14), at a consistent labelling
and every right lift, whatever the twists of the child. -/
theorem mrow_readStrip_eq_nest_of_sel (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hgl : ∀ ρ a Q, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) (gl a Q))
    (hgate : ∀ ρ a Q ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      T.unitL laws mat A readers hreaders ρ (gate a Q) ℓg = T.unitL laws mat A readers hreaders ρ (gate a Q) (gl a Q))
    (htop : ∀ ρ a Q ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      Expr.top (gate a Q) ℓg = 1)
    (W Q : List (Fin R₀.letters)) {Y : List (Fin R₀.letters)} (eC : Expr R₀.signature (innerPort nextPort W Q) Y)
    (ρ lin : H)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp (readFold far dualL nextPort gate W Q)
      (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp (readFold far dualL nextPort gate W Q)
        (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))) ℓ)
    (h : R.Perms) (s : H) (tu : TSel readers) (htu : tu.letters = Q) (sv : SelWord R)
    (hsv : sv = T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ
      (Expr.comp (readFold far dualL nextPort gate W Q)
        (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))) ℓ tu)
      (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ))
    (ev : sv.letters = T.word (W.map far ++ (Y ++ (W.map dualL).reverse))
      (leftLift T.σ (W.map far ++ (Y ++ (W.map dualL).reverse)) ρ))
    (ev' : sv.letters = T.word (stripOut far dualL nextPort W Q Y) (leftLift T.σ (stripOut far dualL nextPort W Q Y) ρ))
    (c : Fin M.blocks) :
    ML.mrow (T.typedVal laws mat A readers hreaders lin ρ (Expr.comp (readFold far dualL nextPort gate W Q)
        (Expr.tensor (Expr.id (W.map far)) (Expr.tensor eC (Expr.id (W.map dualL).reverse)))) ℓ h s) sv ev c =
      ML.mrow (T.typedVal laws mat A readers hreaders lin ρ (nestStrip far dualL nextPort gate W Q eC)
        (nestLabL far dualL nextPort gate gl W Q eC ℓ.2.2.2.2.2.1) h s) sv ev' c :=
  (T.mrow_readComp_eq_of_sel laws ML couponOutL hA hT hR couponLetters
      (castTarget (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q)) (gateFold far dualL nextPort gate W Q))
      eC lin ρ ℓ hc h s tu htu sv hsv ev c).trans
    (T.mrow_strip_eq_nest laws far dualL nextPort gate gl ML hA hT hgl hgate htop W Q
      (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q)) eC ρ lin _ ⟨hc.1.1, hc.2.1, rfl⟩ h s sv ev ev' c)

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
