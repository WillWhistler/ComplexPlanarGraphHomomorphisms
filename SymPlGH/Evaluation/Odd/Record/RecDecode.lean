module

public import SymPlGH.Evaluation.Odd.Record.RecStates
public import SymPlGH.Evaluation.Odd.Record.RecVecIso
public import SymPlGH.Evaluation.Odd.Record.DecodeSpan
public import SymPlGH.Evaluation.Odd.Record.RecTypedStates
public import SymPlGH.Evaluation.Odd.Typed.PairPull
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The decoding of the native states of a chain on the record (Section 44)

See Section 44.

A vector of a word of a chain is decoded on the record by pairing the reference of its coordinates in the record with
the unit (`recDec`):

* `recVec_add`, `recVec_smul`, `recDec_add`, `recDec_smul`, `recDec_zero`: the coordinates in the record and the
  decoding are linear;
* `recDec_mem_span`: **the decoding of a native state is in the span of the realized states of the record word**
  (`decode_mem_span`);
* `inner_eq_recDec`: **the inner product of a vector whose coordinates in the record are `η ⊗ σ` with a vector is the
  pairing of `σ` with the decoding of the vector** (`recVec_inner`);
* `exists_typed_recDec`: at the record placement of a palette frame data, **the decoding of a native state is a
  generated typed state of the typed list word**, and the inner products with the vectors whose coordinates in the
  record are `η ⊗ σ` read it (`mem_homSpan_of_span`);
* `chart_of_recStates`: **the tested pair of a native state**: its inner products with the encoded literal states of
  the lists of `h` copies of two colours form the flat matrix of a generated state of the pair of letters, pulled back
  by their copies (`flat_pull_eq_matFM`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Record

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  {sort : Fin (n + 2) → D.sorts} {R : F.SlotResolution sort D.rdim} {r : ℕ} {V : Matrix (Fin D.rdim) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg} {Lt : Type} {Y : Lt → Type} [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word Lt, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P} {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  {S : SlotPlacementData D F (Rp := Rp)} (m : PlacementMatch S B)
  {σ : Type} {act'' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))}
  {Sh : ReadWords.Shores act'' σ}
  {rl : ∀ a, ReadWords.RangeLetterData (Fine.frameAct R hV hp P pass B) (Sh.read a)}
  {h₀ : ActualFiniteRays (Fine.frameAct R hV hp P pass B)}
  {Dc : ChainData (ReadWords.dagger Sh.read BimCat.bimMonoidalDagger)
    (Sh.rangeAct (Fine.frameAct R hV hp P pass B) rl)}
  (recLetter : Bool → Fin D.letters)
  (hletter : ∀ b, ReadWords.baseWord (fun a => (rl a).base) (Dc.letter b) = .letter (m.letter (recLetter b)))

open scoped Notation.GE

/-- The record vector is additive. -/
theorem recVec_add (w : List Bool) (v v' : ((GE).obj ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ) :
    recVec m recLetter hletter w (v + v') = recVec m recLetter hletter w v + recVec m recLetter hletter w v' := by
  have key : ∀ {a b c : Type} [Fintype b] [Fintype c] (A : Matrix a b ℂ) (B : Matrix b c ℂ) (x y : c → ℂ),
      A *ᵥ (B *ᵥ (x + y)) = A *ᵥ (B *ᵥ x) + A *ᵥ (B *ᵥ y) := by
    intro a b c _ _ A B x y
    rw [Matrix.mulVec_add, Matrix.mulVec_add]
  ext p q
  exact congrFun (key _ _ v v') _

/-- The record vector commutes with scalar multiplication. -/
theorem recVec_smul (w : List Bool) (a : ℂ) (v : ((GE).obj ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ) :
    recVec m recLetter hletter w (a • v) = a • recVec m recLetter hletter w v := by
  have key : ∀ {a b c : Type} [Fintype b] [Fintype c] (A : Matrix a b ℂ) (B : Matrix b c ℂ) (t : ℂ) (x : c → ℂ),
      A *ᵥ (B *ᵥ (t • x)) = t • A *ᵥ (B *ᵥ x) := by
    intro a b c _ _ A B t x
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
  ext p q
  exact congrFun (key _ _ a v) _

/-- **The decoding of a vector of a word of the chain on the record**: the reference of its coordinates in the record
paired with the unit, `y ↦ Σ_p ū(p) v(p, y)`. -/
def recDec (w : List Bool) (v : ((GE).obj ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ) :
    Matrix (RIdx (.word (recWord recLetter w) : Shape D.letters)) (WordIdx D.letterDim []) ℂ :=
  Matrix.of fun y q => ∑ p : D.Reg, star (R.unitCol p ()) * recVec m recLetter hletter w v (p, y) q

/-- The record decoding is additive. -/
theorem recDec_add (w : List Bool) (v v' : ((GE).obj ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ) :
    recDec m recLetter hletter w (v + v') = recDec m recLetter hletter w v + recDec m recLetter hletter w v' := by
  ext y q
  simp only [recDec, recVec_add, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- The record decoding commutes with scalar multiplication. -/
theorem recDec_smul (w : List Bool) (a : ℂ) (v : ((GE).obj ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ) :
    recDec m recLetter hletter w (a • v) = a • recDec m recLetter hletter w v := by
  ext y q
  simp only [recDec, recVec_smul, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- The record decoding of zero is zero. -/
theorem recDec_zero (w : List Bool) : recDec m recLetter hletter (h₀ := h₀) w 0 = 0 := by
  have h := recDec_smul m recLetter hletter (h₀ := h₀) w 0 0
  rwa [zero_smul, zero_smul] at h

/-- **The inner product of a vector whose coordinates in the record are `η ⊗ σ` with a vector** is the pairing of `σ`
with the decoding of the vector, `recVec` keeping inner products. -/
theorem inner_eq_recDec (w : List Bool) {e v : ((GE).obj ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ}
    {σ' : WordIdx D.letterDim (recWord recLetter w) → ℂ}
    (he : recVec m recLetter hletter w e = Matrix.of fun p _ => R.unitCol p.1 () * σ' p.2) :
    star e ⬝ᵥ v = ∑ y, star (σ' y) * recDec m recLetter hletter w v y () := by
  rw [← recVec_inner m recLetter hletter w e v, he, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [recDec, Matrix.of_apply, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

variable (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
    (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (unitC : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (S.codeWord s)) (currents (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (emptyChart qP)
    (S.codeChart s))
  (adj : Rp.AdjointClosed)

include mul cross unitC adj in
/-- **The decoding of a native state is in the span of the realized states of the record word** (`decode_mem_span`):
the decoding is linear. -/
theorem recDec_mem_span (w : List Bool) {v : ((GE).obj ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ}
    (hv : v ∈ recStates m recLetter hletter w) :
    recDec m recLetter hletter w v ∈ Submodule.span ℂ {d | S.StateMem sort R (.word (recWord recLetter w)) d} := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact S.decode_mem_span sort R mul cross unitC adj hx
  | zero =>
    rw [recDec_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [recDec_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [recDec_smul]
    exact Submodule.smul_mem _ a hx

end Record

section Typed

open SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Compile SymPlGH.Decision.Diagram

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {qP : ℕ}
  {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {Lp : Type} {Yp : Lp → Type} [∀ a, Fintype (Yp a)]
  [∀ a, DecidableEq (Yp a)] (Dp : PaletteFrameData Rp F Yp) (ℓ : Fin D.letters → Lp)
  (recLetter : Bool → Fin D.letters) (tl : Bool → Letter Rp)
  (ε : ∀ b, Index (fun _ : Letter Rp => qP) (.letter (tl b)) ≃ Yp (ℓ (recLetter b)))
  (hagree : ∀ b, CutAgree (shores (Dp.letterWord (ℓ (recLetter b))))
    (currents (Dp.letterWord (ℓ (recLetter b)))) (Dp.letterChart (ℓ (recLetter b)))
    (shores (.letter (tl b) : Word (Letter Rp))) (currents (.letter (tl b) : Word (Letter Rp)))
    (wordPinChart (.letter (tl b))) (ε b))
  (e : ∀ a, Fin (D.letterDim a) ≃ Yp (ℓ a))
  (codeTyped : ∀ s z, ¬ (∀ j, shoreSide (z j) = shores (Dp.codeWord s) j) → ∀ x, Dp.codeChart s z x = 0)
  (letterTyped : ∀ a z, ¬ (∀ j, shoreSide (z j) = shores (Dp.letterWord (ℓ a)) j) →
    ∀ y, Dp.letterChart (ℓ a) z y = 0)
  {n : ℕ} {sort : Fin (n + 2) → D.sorts} {R : F.SlotResolution sort D.rdim} {r : ℕ}
  {V : Matrix (Fin D.rdim) (Fin r) ℂ} {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg} {Lt : Type}
  {Y : Lt → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word Lt, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P} (m : PlacementMatch (Dp.toPlacement ℓ e codeTyped letterTyped) B)
  {σ : Type} {act'' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))}
  {Sh : ReadWords.Shores act'' σ}
  {rl : ∀ a, ReadWords.RangeLetterData (Fine.frameAct R hV hp P pass B) (Sh.read a)}
  {h₀ : ActualFiniteRays (Fine.frameAct R hV hp P pass B)}
  {Dc : ChainData (ReadWords.dagger Sh.read BimCat.bimMonoidalDagger)
    (Sh.rangeAct (Fine.frameAct R hV hp P pass B) rl)}
  (hletter : ∀ b, ReadWords.baseWord (fun a => (rl a).base) (Dc.letter b) = .letter (m.letter (recLetter b)))
  (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores ((Dp.toPlacement ℓ e codeTyped letterTyped).codeWord s))
      (shores ((Dp.toPlacement ℓ e codeTyped letterTyped).codeWord s)))
    (shores ((Dp.toPlacement ℓ e codeTyped letterTyped).codeWord s))
    (Fin.append (currents ((Dp.toPlacement ℓ e codeTyped letterTyped).codeWord s))
      (currents ((Dp.toPlacement ℓ e codeTyped letterTyped).codeWord s)))
    (currents ((Dp.toPlacement ℓ e codeTyped letterTyped).codeWord s))
    (orderedProductChart ((Dp.toPlacement ℓ e codeTyped letterTyped).codeChart s)
      ((Dp.toPlacement ℓ e codeTyped letterTyped).codeChart s))
    ((Dp.toPlacement ℓ e codeTyped letterTyped).codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores ((Dp.toPlacement ℓ e codeTyped letterTyped).codeWord s))
      (shores ((Dp.toPlacement ℓ e codeTyped letterTyped).codeWord t)))
    (Fin.append (shores ((Dp.toPlacement ℓ e codeTyped letterTyped).codeWord t))
      (shores ((Dp.toPlacement ℓ e codeTyped letterTyped).codeWord s)))
    (Fin.append (currents ((Dp.toPlacement ℓ e codeTyped letterTyped).codeWord s))
      (currents ((Dp.toPlacement ℓ e codeTyped letterTyped).codeWord t)))
    (Fin.append (currents ((Dp.toPlacement ℓ e codeTyped letterTyped).codeWord t))
      (currents ((Dp.toPlacement ℓ e codeTyped letterTyped).codeWord s)))
    (orderedProductChart ((Dp.toPlacement ℓ e codeTyped letterTyped).codeChart s)
      ((Dp.toPlacement ℓ e codeTyped letterTyped).codeChart t))
    (orderedProductChart ((Dp.toPlacement ℓ e codeTyped letterTyped).codeChart t)
      ((Dp.toPlacement ℓ e codeTyped letterTyped).codeChart s)))
  (unitC : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores ((Dp.toPlacement ℓ e codeTyped letterTyped).codeWord s)) (currents (.empty : Word (Letter Rp)))
    (currents ((Dp.toPlacement ℓ e codeTyped letterTyped).codeWord s)) (emptyChart qP)
    ((Dp.toPlacement ℓ e codeTyped letterTyped).codeChart s))
  (adj : Rp.AdjointClosed)

open scoped Notation.GE

include hagree mul cross unitC adj in
/-- **The decoding of a native state is a generated typed state of the typed list word** (Section 44
and Theorem 15.22), read through the coordinates of the typed list word, and the inner product of a
vector whose coordinates in the
record are `η ⊗ σ` with the native state is the pairing of `σ` with it. -/
theorem exists_typed_recDec (w : List Bool) {v : ((GE).obj ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ}
    (hv : v ∈ recStates m recLetter hletter w) :
    ∃ Ψ ∈ (typedAlphabet Rp Pr.field.complexEmbedding).homSpan .empty (lstWord (w.map tl)),
      ∀ (e' : ((GE).obj ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ) (σ' : WordIdx D.letterDim (recWord recLetter w) → ℂ),
        recVec m recLetter hletter w e' = (Matrix.of fun p _ => R.unitCol p.1 () * σ' p.2) →
        star e' ⬝ᵥ v = ∑ z, star (σ' ((recTypedEquiv ℓ recLetter tl ε e w).symm z)) * Ψ z () := by
  refine ⟨(recDec m recLetter hletter w v).submatrix (recTypedEquiv ℓ recLetter tl ε e w).symm (Equiv.refl Unit),
    mem_homSpan_of_span Dp ℓ recLetter tl ε hagree e codeTyped letterTyped sort R w
      (recDec_mem_span m recLetter hletter mul cross unitC adj w hv), fun e' σ' he => ?_⟩
  rw [inner_eq_recDec m recLetter hletter w he]
  exact Fintype.sum_equiv (recTypedEquiv ℓ recLetter tl ε e w) _ _ fun y => by
    rw [Matrix.submatrix_apply, Equiv.symm_apply_apply]

include hagree mul cross unitC adj in
/-- **The tested pair of a native state** (Section 44): when the vectors `E r` have coordinates `η ⊗ [ι(y) = r]` in
the record and the index `ι` of a coordinate is the row-major number of the colours of its typed list word read in
`C`, the column `(c₁, c₂) ↦ ⟨E (c₁^h c₂^h), v⟩` of a native state `v` on the lists of two colours is the flat matrix of
a generated state of `a b`: the decoding of `v` pulled back by the copies of `a`, `b` into two blocks of the typed list
word (`exists_typed_recDec`, `flat_pull_eq_matFM`). -/
theorem chart_of_recStates {C : Type} [Fintype C] [ColNum C] [Nonempty C] [DecidableEq C] (col : Fin qP ≃ C)
    (hcol : ∀ x : Fin qP, (ColNum.num (col x) : ℕ) = x) (hq : Fintype.card C = qP) (w : List Bool)
    {l₁ l₂ : List (Letter Rp)} (hl : l₁ ++ l₂ = w.map tl) {h : ℕ} (h₁ : l₁.length = h) (h₂ : l₂.length = h)
    {a b : Letter Rp}
    (hA : IsPaletteMap Pr.field.complexEmbedding (X := .letter a) (Y := lstWord l₁) (lstCopy l₁))
    (hB : IsPaletteMap Pr.field.complexEmbedding (X := .letter b) (Y := lstWord l₂) (lstCopy l₂))
    (E : ℕ → ((GE).obj ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ)
    (litIdx : WordIdx D.letterDim (recWord recLetter w) → ℕ)
    (hE : ∀ r, recVec m recLetter hletter w (E r) =
      Matrix.of fun p _ => R.unitCol p.1 () * (if litIdx p.2 = r then (1 : ℂ) else 0))
    (hlit : ∀ y, litIdx y = idx ((lstColours (w.map tl) (recTypedEquiv ℓ recLetter tl ε e w y)).map col))
    {v : ((GE).obj ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ} (hv : v ∈ recStates m recLetter hletter w) :
    ∃ φ ∈ (typedAlphabet Rp Pr.field.complexEmbedding).homSpan .empty (.tensor (.letter a) (.letter b)),
      SymPlGH.Decision.Diagram.flat (C := C) 2 0 (fun ys _ => star (E (idx (ys.flatMap (List.replicate h)))) ⬝ᵥ v) =
        matFM (dim := fun _ : Letter Rp => qP) (X := .empty) (Y := .tensor (.letter a) (.letter b)) φ := by
  obtain ⟨Ψ, hΨ, hinner⟩ := exists_typed_recDec Dp ℓ recLetter tl ε hagree e codeTyped letterTyped m hletter mul cross
    unitC adj w hv
  have hPi := (isPaletteMap_pairPull hl hA hB).mem_homSpan
  refine ⟨(pairPull hl (lstCopy l₁) (lstCopy l₂))ᴴ *
      (Ψ : Matrix (Index (fun _ : Letter Rp => qP) (lstWord (w.map tl))) Unit ℂ),
    (typedAlphabet _ _).comp_mem hΨ ((typedAlphabet _ _).adjoint_mem hPi), ?_⟩
  refine Eq.trans ?_ (flat_pull_eq_matFM col hcol hq hl h₁ h₂ a b Ψ)
  congr 1
  funext ys xs
  rw [hinner _ (fun y => if litIdx y = idx (ys.flatMap (List.replicate h)) then (1 : ℂ) else 0)
    (hE (idx (ys.flatMap (List.replicate h))))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hlit, Equiv.apply_symm_apply]
  split_ifs <;> simp

end Typed

end SymPlGH.Evaluation.Odd.Record
