module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLeafStates
public import SymPlGH.Evaluation.Odd.Record.LineCups
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnitCoherence
public import SymPlGH.Decision.Compile.Bal.OddCol.Inputs
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The encoded literal states of a chain in the coordinates of the record (Section 43)

See Section 44.

* `OpenedCarrierData.jMat_mulVec_unitRight`: the multiplication map of two openings on `x ⊗ (η ⊗ w)` is `x ⊗ w`, at
  a full corner;
* `litIndex`: the row-major literal index of the coordinates of the record word of a chain word, the first letter most
  significant (as `encVec`), at numberings of the coordinates of the record letters;
* `openedLetterVec`, `Qw_cons_wordIso`: a vector of a letter of the chain read on the opening of its record letter,
  and the reading of a word of the chain on the product of the opening of its first letter and of the rest;
* `recVec_encVec`: **the encoded literal state of a chain word, in the coordinates of the record, is `η ⊗ σ`**: when
  the encoding of every literal coordinate of a letter, read on the opening of its record letter, is `η ⊗ e_y` at a
  numbering of the coordinates, the encoded state of `σ` has the entry of `σ` at the literal index of the coordinates
  times the unit of the reference (`j(p) ⋆ j(q) = j(p ⊗ q)`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine.OpenedCarrierData

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

/-- **The multiplication map of two openings on `x ⊗ (η ⊗ w)` is `x ⊗ w`**, at a full corner. -/
theorem jMat_mulVec_unitRight (h_vv : V * Vᴴ = 1) (D₁ D₂ : OpenedCarrierData laws std hV hp) (x : X × D₁.Y → ℂ)
    (w : D₂.Y → ℂ) :
    jMat D₁ D₂ *ᵥ (fun q => x q.1 * (η q.2.1 () * w q.2.2)) = fun q => x (q.1, q.2.1) * w q.2.2 := by
  have h := jMat_mul_unitRight D₁ D₂ (Matrix.of fun y (_ : Unit) => w y) (Matrix.of fun p (_ : Unit) => x p)
  rw [h_vv, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul] at h
  funext q
  have hq := congrFun (congrFun h q) ((), ((), ()))
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply] at hq
  simp only [Matrix.mulVec, dotProduct]
  exact hq.trans (mul_comm _ _)

end SymPlGH.Evaluation.Odd.Fine.OpenedCarrierData

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Decision.Compile (FM)
open SymPlGH.Decision.Compile.Bal.OddCol (encVec)
open scoped Kronecker

variable {L : ExactFieldPresentation} {D : RecordDatum L}

/-- **The row-major literal index of the coordinates of the record word of a chain word**, the first letter most
significant (as `encVec`), at numberings `ε b` of the coordinates of the record letters of the letters. -/
def litIndex (recLetter : Bool → Fin D.letters) {k : ℕ} (ε : ∀ b, Fin k ≃ Fin (D.letterDim (recLetter b))) :
    ∀ w : List Bool, WordIdx D.letterDim (recWord recLetter w) → ℕ
  | [], _ => 0
  | b :: T, y =>
    ((ε b).symm (y : Fin (D.letterDim (recLetter b)) × WordIdx D.letterDim (recWord recLetter T)).1 : ℕ) *
        k ^ T.length +
      litIndex recLetter ε T (y : Fin (D.letterDim (recLetter b)) × WordIdx D.letterDim (recWord recLetter T)).2

variable {F : CodeFamily D.sorts} {n : ℕ} {sort : Fin (n + 2) → D.sorts} {R : F.SlotResolution sort D.rdim}
  {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {S : SlotPlacementData D F (Rp := Rp)}
  {r : ℕ} {V : Matrix (Fin D.rdim) (Fin r) ℂ} {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {Lt : Type} {Y : Lt → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word Lt, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P} (m : PlacementMatch S B)
  {σ : Type} {act'' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))}
  {Sh : ReadWords.Shores act'' σ}
  {rl : ∀ a, ReadWords.RangeLetterData (Fine.frameAct R hV hp P pass B) (Sh.read a)}
  {h₀ : ActualFiniteRays (Fine.frameAct R hV hp P pass B)}
  {Dc : ChainData (ReadWords.dagger Sh.read BimCat.bimMonoidalDagger)
    (Sh.rangeAct (Fine.frameAct R hV hp P pass B) rl)}
  (recLetter : Bool → Fin D.letters)
  (hletter : ∀ b, ReadWords.baseWord (fun a => (rl a).base) (Dc.letter b) = .letter (m.letter (recLetter b)))

open scoped Notation.GE

/-- **A vector of a letter of the chain read on the opening of its record letter**, in the coordinates of the
opening. -/
abbrev openedLetterVec (b : Bool) (v : ((GE).obj ((Dc.ext rl h₀).letter b)).bim.ι → ℂ) :
    Fin r × (Fine.wordData R hV hp P pass (.letter (m.letter (recLetter b)))).Y → ℂ :=
  BimCat.mat (Qletter m recLetter hletter (h₀ := h₀) b ≫
    (Fine.wordIso R hV hp P pass (.letter (m.letter (recLetter b)))).hom) *ᵥ v

/-- **A word of the chain read on its record word is read on the opening of its first letter and of the rest**,
followed by the comparison of the openings. -/
theorem Qw_cons_wordIso (b : Bool) (T : List Bool) :
    Qw m recLetter hletter (h₀ := h₀) (b :: T) ≫
        (Fine.wordIso R hV hp P pass (m.word (recWord recLetter (b :: T)))).hom =
      ((Qletter m recLetter hletter (h₀ := h₀) b ≫
          (Fine.wordIso R hV hp P pass (.letter (m.letter (recLetter b)))).hom) ⊗ₘ
        (Qw m recLetter hletter (h₀ := h₀) T ≫ (Fine.wordIso R hV hp P pass (m.word (recWord recLetter T))).hom)) ≫
        (Fine.wordTensorIso R hV hp P pass (.letter (m.letter (recLetter b))) (m.word (recWord recLetter T))).hom := by
  rw [Qw_cons, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
  rfl

/-- The vector of a word of the chain in the coordinates of the opening, from its vector in the coordinates of the
record. -/
theorem W_openedChainVec_apply (w : List Bool) (v : ((GE).obj ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ)
    (p : Fin D.rdim) (z : (Fine.wordData R hV hp P pass (m.word (recWord recLetter w))).Y) :
    ((Fine.wordData R hV hp P pass (m.word (recWord recLetter w))).W *ᵥ openedChainVec m recLetter hletter w v) (p, z) =
      recVec m recLetter hletter w v (p, (lettersEquiv m.letter m.coord (recWord recLetter w)).symm z) () := by
  exact congrArg (fun t => ((Fine.wordData R hV hp P pass (m.word (recWord recLetter w))).W *ᵥ
    openedChainVec m recLetter hletter w v) (p, t))
      (Equiv.apply_symm_apply (lettersEquiv m.letter m.coord (recWord recLetter w)) z).symm

/-- **The encoded literal state of a chain word, in the coordinates of the record, is `η ⊗ σ`** (Section 43,
`j(p) ⋆ j(q) = j(p ⊗ q)`): when the encoding of every literal coordinate `i` of a letter `b`, read on the opening of
its record letter, is `η ⊗ e_{ε b i}`, the encoded state of `σ` on a word is, at the coordinates `(p, y)` of the
record, `η_p` times the entry of `σ` at the literal index of `y`. -/
theorem recVec_encVec (h_vv : V * Vᴴ = 1) {k : ℕ} (ε : ∀ b, Fin k ≃ Fin (D.letterDim (recLetter b)))
    (enc : ∀ b, Fin k → ((GE).obj ((Dc.ext rl h₀).letter b)).bim.ι → ℂ)
    (henc : ∀ b i (p : Fin D.rdim) (y : Fin (D.letterDim (recLetter b))),
      ((Fine.wordData R hV hp P pass (.letter (m.letter (recLetter b)))).W *ᵥ
        openedLetterVec m recLetter hletter b (enc b i)) (p, m.coord (recLetter b) y) =
          R.unitCol p () * if y = ε b i then 1 else 0) :
    ∀ (w : List Bool) (s : FM), recVec m recLetter hletter w (encVec (GE) (Dc.ext rl h₀) enc w s) =
      Matrix.of fun p _ => R.unitCol p.1 () * s (litIndex recLetter ε w p.2) 0
  | [], s => by
    ext p c
    have hQv : ∀ v : ((GE).obj ((Dc.ext rl h₀).wordObj [])).bim.ι → ℂ,
        BimCat.mat (Qw m recLetter hletter (h₀ := h₀) []) *ᵥ v = v := fun v =>
      (congrArg (fun f => BimCat.mat f *ᵥ v) (Qw_nil m recLetter hletter)).trans (Matrix.one_mulVec v)
    have hA : openedChainVec m recLetter hletter [] (encVec (GE) (Dc.ext rl h₀) enc [] s) =
        s 0 0 • (BimCat.mat (Fine.wordIso R hV hp P pass .empty).hom *ᵥ
          BimCat.unitVec (Fine.cornerRefFrobenius hV)) :=
      ((Matrix.mulVec_mulVec (encVec (GE) (Dc.ext rl h₀) enc [] s)
          (BimCat.mat (Fine.wordIso R hV hp P pass .empty).hom)
          (BimCat.mat (Qw m recLetter hletter (h₀ := h₀) []))).symm.trans
        (congrArg (BimCat.mat (Fine.wordIso R hV hp P pass .empty).hom *ᵥ ·)
          (hQv (encVec (GE) (Dc.ext rl h₀) enc [] s)))).trans
      ((congrArg (fun v => BimCat.mat (Fine.wordIso R hV hp P pass .empty).hom *ᵥ (s 0 0 • v))
          (Matrix.one_mulVec (BimCat.unitVec (Fine.cornerRefFrobenius hV)))).trans
        (Matrix.mulVec_smul _ _ _))
    have h1 : ((Fine.wordData R hV hp P pass .empty).W *ᵥ (BimCat.mat (Fine.wordIso R hV hp P pass .empty).hom *ᵥ
        BimCat.unitVec (Fine.cornerRefFrobenius hV))) (p.1, ()) = R.unitCol p.1 () :=
      congrFun (W_wordIso_empty_mulVec_unitVec h_vv) (p.1, ())
    have h2 : ((Fine.wordData R hV hp P pass .empty).W *ᵥ
        openedChainVec m recLetter hletter [] (encVec (GE) (Dc.ext rl h₀) enc [] s)) (p.1, ()) =
          R.unitCol p.1 () * s 0 0 :=
      ((congrArg (fun v => ((Fine.wordData R hV hp P pass .empty).W *ᵥ v) (p.1, ())) hA).trans
        (congrFun (Matrix.mulVec_smul _ _ _) _)).trans ((congrArg (s 0 0 * ·) h1).trans (mul_comm _ _))
    exact h2
  | b :: T, s => by
    ext ⟨p, y₁, y₂⟩ c
    have hsum : encVec (GE) (Dc.ext rl h₀) enc (b :: T) s = ∑ i : Fin k,
        BimCat.balancedVec (enc b i) (encVec (GE) (Dc.ext rl h₀) enc T fun r c => s (i * k ^ T.length + r) c) := by
      change BimCat.mat (𝟙 _) *ᵥ _ = _
      rw [BimCat.mat_id, Matrix.one_mulVec]
    have hQ : openedChainVec m recLetter hletter (b :: T) (encVec (GE) (Dc.ext rl h₀) enc (b :: T) s) =
        ∑ i : Fin k, BimCat.mat (((Qletter m recLetter hletter (h₀ := h₀) b ≫
            (Fine.wordIso R hV hp P pass (.letter (m.letter (recLetter b)))).hom) ⊗ₘ
              (Qw m recLetter hletter (h₀ := h₀) T ≫
                (Fine.wordIso R hV hp P pass (m.word (recWord recLetter T))).hom)) ≫
            (Fine.wordTensorIso R hV hp P pass (.letter (m.letter (recLetter b)))
              (m.word (recWord recLetter T))).hom) *ᵥ BimCat.balancedVec (enc b i)
                (encVec (GE) (Dc.ext rl h₀) enc T fun r c => s (i * k ^ T.length + r) c) := by
      refine (congrArg (fun f => BimCat.mat f *ᵥ encVec (GE) (Dc.ext rl h₀) enc (b :: T) s)
        (Qw_cons_wordIso m recLetter hletter b T)).trans ?_
      refine (congrArg (fun v => BimCat.mat (((Qletter m recLetter hletter (h₀ := h₀) b ≫
          (Fine.wordIso R hV hp P pass (.letter (m.letter (recLetter b)))).hom) ⊗ₘ
            (Qw m recLetter hletter (h₀ := h₀) T ≫
              (Fine.wordIso R hV hp P pass (m.word (recWord recLetter T))).hom)) ≫
          (Fine.wordTensorIso R hV hp P pass (.letter (m.letter (recLetter b)))
            (m.word (recWord recLetter T))).hom) *ᵥ v) hsum).trans ?_
      exact Matrix.mulVec_sum _ _ _
    have hterm : ∀ i : Fin k,
        (Fine.wordData R hV hp P pass (m.word (recWord recLetter (b :: T)))).W *ᵥ
          (BimCat.mat (((Qletter m recLetter hletter (h₀ := h₀) b ≫
            (Fine.wordIso R hV hp P pass (.letter (m.letter (recLetter b)))).hom) ⊗ₘ
              (Qw m recLetter hletter (h₀ := h₀) T ≫
                (Fine.wordIso R hV hp P pass (m.word (recWord recLetter T))).hom)) ≫
            (Fine.wordTensorIso R hV hp P pass (.letter (m.letter (recLetter b)))
              (m.word (recWord recLetter T))).hom) *ᵥ BimCat.balancedVec (enc b i)
                (encVec (GE) (Dc.ext rl h₀) enc T fun r c => s (i * k ^ T.length + r) c)) =
        fun q => ((Fine.wordData R hV hp P pass (.letter (m.letter (recLetter b)))).W *ᵥ
            openedLetterVec m recLetter hletter b (enc b i)) (q.1, q.2.1) *
          s (i * k ^ T.length + litIndex recLetter ε T
            ((lettersEquiv m.letter m.coord (recWord recLetter T)).symm q.2.2)) 0 := by
      intro i
      have hih := recVec_encVec h_vv ε enc henc T fun r c => s (i * k ^ T.length + r) c
      have hT : (Fine.wordData R hV hp P pass (m.word (recWord recLetter T))).W *ᵥ
          openedChainVec m recLetter hletter T (encVec (GE) (Dc.ext rl h₀) enc T
            fun r c => s (i * k ^ T.length + r) c) =
          fun q => R.unitCol q.1 () * s (i * k ^ T.length + litIndex recLetter ε T
            ((lettersEquiv m.letter m.coord (recWord recLetter T)).symm q.2)) 0 := by
        funext q
        refine (W_openedChainVec_apply m recLetter hletter T _ q.1 q.2).trans ?_
        rw [hih, Matrix.of_apply]
      refine (W_tensorHom_wordTensorIso_mulVec _ _ _).trans ?_
      refine (congrArg (Fine.OpenedCarrierData.jMat _ _ *ᵥ ·) (BimCat.kronecker_mulVec_prod _ _ _ _)).trans ?_
      have hx : ((Fine.wordData R hV hp P pass (.letter (m.letter (recLetter b)))).W *
          Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (.letter (m.letter (recLetter b))))
            (Qletter m recLetter hletter (h₀ := h₀) b ≫
              (Fine.wordIso R hV hp P pass (.letter (m.letter (recLetter b)))).hom)) *ᵥ enc b i =
          (Fine.wordData R hV hp P pass (.letter (m.letter (recLetter b)))).W *ᵥ
            openedLetterVec m recLetter hletter b (enc b i) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      have hy : ((Fine.wordData R hV hp P pass (m.word (recWord recLetter T))).W *
          Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (m.word (recWord recLetter T)))
            (Qw m recLetter hletter (h₀ := h₀) T ≫
              (Fine.wordIso R hV hp P pass (m.word (recWord recLetter T))).hom)) *ᵥ
          (encVec (GE) (Dc.ext rl h₀) enc T fun r c => s (i * k ^ T.length + r) c) =
          fun q => R.unitCol q.1 () * s (i * k ^ T.length + litIndex recLetter ε T
            ((lettersEquiv m.letter m.coord (recWord recLetter T)).symm q.2)) 0 :=
        (Matrix.mulVec_mulVec _ _ _).symm.trans hT
      refine (congrArg (fun F => Fine.OpenedCarrierData.jMat
          (Fine.wordData R hV hp P pass (.letter (m.letter (recLetter b))))
          (Fine.wordData R hV hp P pass (m.word (recWord recLetter T))) *ᵥ F)
        (funext fun q => congrArg₂ (· * ·) (congrFun hx q.1) (congrFun hy q.2))).trans ?_
      exact Fine.OpenedCarrierData.jMat_mulVec_unitRight h_vv
        (Fine.wordData R hV hp P pass (.letter (m.letter (recLetter b))))
        (Fine.wordData R hV hp P pass (m.word (recWord recLetter T)))
        ((Fine.wordData R hV hp P pass (.letter (m.letter (recLetter b)))).W *ᵥ
          openedLetterVec m recLetter hletter b (enc b i))
        (fun z => s (i * k ^ T.length + litIndex recLetter ε T
          ((lettersEquiv m.letter m.coord (recWord recLetter T)).symm z)) 0)
    have hsplit : ((Fine.wordData R hV hp P pass (m.word (recWord recLetter (b :: T)))).W *ᵥ
        openedChainVec m recLetter hletter (b :: T) (encVec (GE) (Dc.ext rl h₀) enc (b :: T) s))
          (p, (m.coord (recLetter b) y₁, lettersEquiv m.letter m.coord (recWord recLetter T) y₂)) =
        ∑ i : Fin k, (R.unitCol p () * if y₁ = ε b i then 1 else 0) *
          s (i * k ^ T.length + litIndex recLetter ε T y₂) 0 := by
      refine (congrArg (fun v => ((Fine.wordData R hV hp P pass (m.word (recWord recLetter (b :: T)))).W *ᵥ v)
        (p, (m.coord (recLetter b) y₁, lettersEquiv m.letter m.coord (recWord recLetter T) y₂))) hQ).trans ?_
      refine (congrFun (Matrix.mulVec_sum _ _ _) _).trans ?_
      refine (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
      refine (congrFun (hterm i) _).trans ?_
      refine congrArg₂ (· * ·) (henc b i p y₁) ?_
      rw [Equiv.symm_apply_apply]
    refine hsplit.trans ?_
    rw [Finset.sum_eq_single ((ε b).symm y₁)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
      rfl
    · intro i _ hi
      have hne : ¬ (y₁ = ε b i) := fun h => hi (by rw [h, Equiv.symm_apply_apply])
      simp only [hne, ↓reduceIte, mul_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

end SymPlGH.Evaluation.Odd.Record
