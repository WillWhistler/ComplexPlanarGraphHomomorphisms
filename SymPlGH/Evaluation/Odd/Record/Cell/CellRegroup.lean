module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.CompressRegroup
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresent
public import SymPlGH.Evaluation.Odd.Fine.OldOpeningReindex
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The base word of the cell word of the summands, regrouped (Lemmas 13.19 and 15.16)

Lemma 15.16 (in its proof `A` is presented by all the old slots, one old pair for every factor that is a
bundle; the letters `W`, `Wᵛ` are realized in their one-letter words), Lemma 13.19 (for a word the passages are
taken successively, and successive tensorators agree).

The text identifies the words of the cell through their carriers. The Lean words are syntax, so two words with the
same letters in a different bracketing are related by an equivalence of their coordinates. Such an equivalence is a
**regrouping** (`WordRegroup`) when it carries the carrier of the one word to the carrier of the other, and when its
permutation matrix beside the frame is a member of every bank of frame matrices. The regroupings contain the
identities, the reassociations and the left unitors, and they are closed under composition, inverses, products and
casts along equalities of words. Then:

* the coordinates `wireAppendEquiv` of the base word of a concatenation of words in the wire are a regrouping
  (`wireAppend_regroup`), so at the cell of a support pair those of the base word of a tensor product of words are
  one (`RNatCell.cellAppend_regroup`);
* for the word `U = (S t₁ ⊗ (… ⊗ (S tₙ ⊗ 𝟙))) ⊗ wire l` of the summands, the coordinates `cellRegroupEquiv` of its base
  word as those of the word `regroupWord lw ts ⊗ wireBase l`, with `lw t` the base word of `S t`, are a regrouping;
  so the carriers correspond (`cellRegroup_wordCar`), the compressed passages of the frame correspond
  (`cellRegroup_compPass`), and every member of a bank of frame matrices at the regrouped word, read through the
  coordinates, is a member at the base word of `U` (`cellRegroup_bank`);
* when every `S t` is a word of the letters `W`, `Wᵛ`, the word `U` is realized by a unitary
  (`cellRegroupWord_rproj`), and the words of the letters have unitary isometries into their base words
  (`cellRegroupWord_coiso`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_adj ofEquiv_refl ofEquiv_trans ofEquiv_prod ofEquiv_mul
  mul_ofEquiv)
open scoped Kronecker

/-! ### Carriers read on reassociated coordinates -/

section Carriers

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {X Y Z : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- A carrier read on its own coordinates is the carrier. -/
theorem carrier_ofEquiv_refl (P : F.Carrier X) : P.ofEquiv (Equiv.refl X) = P :=
  Carrier.ext_pass (funext fun _ => Matrix.submatrix_id_id _)

/-- Reading a carrier on new coordinates twice is reading it through the composite. -/
theorem carrier_ofEquiv_ofEquiv (e : X ≃ Y) (f : Y ≃ Z) (P : F.Carrier Z) :
    (P.ofEquiv f).ofEquiv e = P.ofEquiv (e.trans f) :=
  Carrier.ext_pass (funext fun _ => rfl)

/-- **The tensor product of carriers is associative** up to the reassociation of the coordinates. -/
theorem carrier_tensor_assoc (P : F.Carrier X) (Q : F.Carrier Y) (R : F.Carrier Z) :
    (P.tensor Q).tensor R = (P.tensor (Q.tensor R)).ofEquiv (Equiv.prodAssoc X Y Z) :=
  Carrier.ext_pass (funext fun s => successiveCarrierPassage_assocReindex (P.pass s) (Q.pass s) (R.pass s))

/-- **A carrier is the tensor product with the unit carrier on its left**, read on the coordinates `((), y)`. -/
theorem carrier_unitC_tensor (P : F.Carrier X) :
    P = ((Carrier.unitC F).tensor P).ofEquiv (Equiv.punitProd X).symm :=
  Carrier.ext_pass (funext fun s => (successiveCarrierPassage_literal_left_submatrix (P.pass s)).symm)

/-- The right tensor rule of the matrix of a bijection followed by the left tensor rule of another, beside the
frame, is the matrix of the product bijection. -/
theorem oneKron_mul_oneKron_ofEquiv {T A A' B B' : Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
    [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] (e : A ≃ A')
    (f : B ≃ B') :
    ((1 : Matrix T T ℂ) ⊗ₖ ((1 : Matrix A' A' ℂ) ⊗ₖ ofEquiv f)) *
        ((1 : Matrix T T ℂ) ⊗ₖ (ofEquiv e ⊗ₖ (1 : Matrix B B ℂ))) =
      (1 : Matrix T T ℂ) ⊗ₖ ofEquiv (e.prodCongr f) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
    ofEquiv_prod]

end Carriers

/-! ### Regroupings of words -/

section Regroup

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {L : Type} {Yw : L → Type}
  [∀ a, Fintype (Yw a)] [∀ a, DecidableEq (Yw a)] (P : ∀ a, F.Carrier (Yw a))

/-- **A regrouping of words**: an equivalence of the coordinates of two words that carries the carrier of the first
word to the carrier of the second, and whose permutation matrix beside the frame is a member of every bank of frame
matrices, from the first word to the second. -/
def WordRegroup (u w : Word L) (e : wordTy Yw u ≃ wordTy Yw w) : Prop :=
  wordCar P u = (wordCar P w).ofEquiv e ∧
    ∀ {n : ℕ} (sort : Fin (n + 2) → σ) (B : FrameBank (sort := sort) (Y := Yw) P),
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ ofEquiv e) ∈ B.mem u w

variable {P}

namespace WordRegroup

/-- The identity of the coordinates is a regrouping. -/
theorem refl (u : Word L) : WordRegroup P u u (Equiv.refl _) :=
  ⟨(carrier_ofEquiv_refl _).symm, fun _ B => by
    rw [ofEquiv_refl, Matrix.one_kronecker_one]
    exact B.id_mem u⟩

/-- **The composite of two regroupings is a regrouping.** -/
theorem trans {u v w : Word L} {e : wordTy Yw u ≃ wordTy Yw v} {f : wordTy Yw v ≃ wordTy Yw w}
    (h₁ : WordRegroup P u v e) (h₂ : WordRegroup P v w f) : WordRegroup P u w (e.trans f) :=
  ⟨by rw [h₁.1, h₂.1, carrier_ofEquiv_ofEquiv], fun sort B => by
    have h := B.comp_mem (h₁.2 sort B) (h₂.2 sort B)
    rwa [← Matrix.mul_kronecker_mul, Matrix.one_mul, ofEquiv_trans] at h⟩

/-- **The inverse of a regrouping is a regrouping.** -/
theorem symm {u w : Word L} {e : wordTy Yw u ≃ wordTy Yw w} (h : WordRegroup P u w e) :
    WordRegroup P w u e.symm :=
  ⟨by rw [h.1, carrier_ofEquiv_ofEquiv, Equiv.symm_trans_self, carrier_ofEquiv_refl], fun sort B => by
    have h' := B.adjoint_mem (h.2 sort B)
    rwa [conjTranspose_kronecker, conjTranspose_one, ofEquiv_adj] at h'⟩

/-- **The product of two regroupings is a regrouping of the tensor products**: the first factor through the right
tensor rule, then the second through the left tensor rule past the carrier of the first, which is unitary. -/
theorem prodCongr {u u' v v' : Word L} {e : wordTy Yw u ≃ wordTy Yw u'} {f : wordTy Yw v ≃ wordTy Yw v'}
    (h₁ : WordRegroup P u u' e) (h₂ : WordRegroup P v v' f) :
    WordRegroup P (.tensor u v) (.tensor u' v') (e.prodCongr f) :=
  ⟨by
    change (wordCar P u).tensor (wordCar P v) = ((wordCar P u').tensor (wordCar P v')).ofEquiv (e.prodCongr f)
    rw [h₁.1, h₂.1, Fine.Carrier.ofEquiv_tensor], fun sort B => by
    have hr := B.rtensor_mem v (h₁.2 sort B)
    have hl := B.ltensor_mem u' (h₂.2 sort B)
    rw [rtensorMat_one_kron] at hr
    rw [ltensorMat_one_kron _ (cablePass_unitary _ fun i => (wordCar P u').magic (sort i)).2] at hl
    have h := B.comp_mem hr hl
    erw [oneKron_mul_oneKron_ofEquiv (T := F.Tup sort) e f] at h
    exact h⟩

/-- **The reassociation of the coordinates is a regrouping.** -/
theorem assoc (u v w : Word L) :
    WordRegroup P (.tensor (.tensor u v) w) (.tensor u (.tensor v w)) (Equiv.prodAssoc _ _ _) :=
  ⟨carrier_tensor_assoc _ _ _, fun _ B => by
    have h := B.assoc_mem u v w
    erw [assocMat_conjTranspose_eq_ofEquiv] at h
    exact h⟩

/-- **The coordinates `((), y)` of the tensor product with the empty word on the left are a regrouping.** -/
theorem leftUnitor_symm (u : Word L) :
    WordRegroup P u (.tensor .empty u) (Equiv.punitProd _).symm :=
  ⟨carrier_unitC_tensor _, fun _ B => by
    have h := B.adjoint_mem (B.leftUnitor_mem u)
    erw [conjTranspose_one_kronecker_leftUnitorMat] at h
    exact h⟩

/-- **The cast of the coordinates along an equality of words is a regrouping.** -/
theorem cast {u w : Word L} (h : u = w) : WordRegroup P u w (Equiv.cast (congrArg (wordTy Yw) h)) := by
  subst h
  exact refl u

end WordRegroup

/-- **A member of a bank at one word, read through a regrouping, is a member at the other word**: the reading is the
conjugation by the permutation matrix of the regrouping beside the frame. -/
theorem mem_reindex_of_regroup {u w : Word L} {e : wordTy Yw w ≃ wordTy Yw u} (he : WordRegroup P w u e) {n : ℕ}
    {sort : Fin (n + 2) → σ} (B : FrameBank (sort := sort) (Y := Yw) P) :
    ∀ M ∈ B.mem w w,
      Matrix.reindex ((Equiv.refl (F.Tup sort)).prodCongr e) ((Equiv.refl (F.Tup sort)).prodCongr e) M ∈
        B.mem u u := by
  intro M hM
  have h := B.comp_mem (B.comp_mem (B.adjoint_mem (he.2 sort B)) hM) (he.2 sort B)
  convert h using 1
  rw [conjTranspose_kronecker, conjTranspose_one, ofEquiv_adj, ← ofEquiv_refl, ofEquiv_prod, ofEquiv_prod,
    ofEquiv_mul, mul_ofEquiv]
  rfl

end Regroup

/-! ### The base words of concatenations in the wire -/

section WireWords

universe u v

variable {C₀ : Type u} [Category.{v} C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀]
  [MonoidalPreadditive C₀] [MonoidalLinear ℂ C₀] {Lx L₀ : Type} {read : Lx → C₀}
  {d : MonoidalDagger (ReadWords.Words read)} {act : ActualClass d} (D : ChainData d act)
  (Y : L₀ → Type) [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (β : Lx → Word L₀)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (P : ∀ a, F.Carrier (Y a))

/-- **The coordinates of the base word of a concatenation of words in the wire are a regrouping** (Lemma 13.19:
successive tensorators agree by associativity). -/
theorem wireAppend_regroup : ∀ T T' : List Bool,
    WordRegroup P (ReadWords.baseWord β (D.wordObj (T ++ T')))
      (.tensor (ReadWords.baseWord β (D.wordObj T)) (ReadWords.baseWord β (D.wordObj T')))
      (wireAppendEquiv D Y β T T')
  | [], _ => WordRegroup.leftUnitor_symm _
  | _ :: T, T' => ((WordRegroup.refl _).prodCongr (wireAppend_regroup T T')).trans (WordRegroup.assoc _ _ _).symm

end WireWords

/-! ### The cell word of the summands -/

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CBaseY Notation.ExtCY_2 Notation.RngY

variable {τ : Type} (Sw : τ → Detectors.Alpha.AWords (LObjY))

/-- **The coordinates of the base word of the product of the words of a list of new codes** as those of the base
words of the words side by side (`regroupWord`), one tensor product at a time. -/
def regroupFoldEquiv : ∀ ts : List τ,
    Fine.wordTy (YB) ((CBaseY) (ts.foldr (fun t A => Sw t ⊗ A) (𝟙_ _))) ≃
      Fine.wordTy (YB) (Codes.regroupWord (fun t => (CBaseY) (Sw t)) ts)
  | [] => Equiv.refl _
  | t :: ts => (cellAppendEquiv Y (Sw t) _).trans ((Equiv.refl _).prodCongr (regroupFoldEquiv ts))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
