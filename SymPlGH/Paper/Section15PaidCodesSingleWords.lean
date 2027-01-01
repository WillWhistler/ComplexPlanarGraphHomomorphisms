module

public import SymPlGH.Paper.Section15PaidCodesPlacement
public import SymPlGH.Evaluation.Odd.Record.LegsX.PairWire

/-!
# Section 15.11: maps on words of codes paid at charts, read at the single charts

For new codes paid at charts (`FrobNewCodes.PaidCodes`), placed on their doubled words, a word in the old and the new
codes has two readings: on the ambient words of the placement (`FullListRealisable`), and on its single word
(`PaidCodes.singleWordAmb`, the words of the outer codes and the words `W` of the new codes) at the single charts
(`PaidCodes.singleWordChart`: the class charts of the outer codes and the charts `A`). The paid products
`B = b • m` of the new codes, side by side with the identities of the outer codes (`PaidCodes.wordB`), are a member
between the two readings, and a multiple of the adjoint of the isometry of the word; so a map is realisable in one
reading iff it is in the other (`PaidCodes.singleWord_iff`, from `fullListRealisable_iff_of_bridge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **A matrix whose sandwich by two changes of chart is a member is a member at the changed charts.** -/
theorem CodeRanges.bank_of_sandwich {a b : ℕ} {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → (Lp).PortCurrent} {p' : Fin b → (Lp).PortCurrent}
    {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ} {E : Matrix I I' ℂ}
    {E' : Matrix J J' ℂ} {X : Matrix J' I' ℂ} (h : E' * X * Eᴴ ∈ (Lp).currentCodeMapBank u v p p' A B) :
    X ∈ (Lp).currentCodeMapBank u v p p' (A * E) (B * E') := by
  obtain ⟨G, g, live, hG⟩ := h
  exact ⟨G, g, live, by rw [hG, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]⟩

/-- **Two readings of a word bridged by a multiple of the adjoint of its isometry**: if a member `B_w` from the
ambient word of a placement by ranges to another chart `S_w` of the coordinates of the word is `λ • E_w^*`, a map is
realisable at the placement iff it is a multiple of a member at `S_w`. -/
theorem fullListRealisable_iff_of_bridge (C : FramedCyclicPresentation D period)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {τ : Type} [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily τ} {V W : ℕ → F.Carrier (Fin q)}
    (Cr : CodeRanges D period F V W) (w : List τ) {n : ℕ} {u : Fin n → Bool} {p : Fin n → (Lp).PortCurrent}
    (Sw : Matrix (Fin n → Fin q ⊕ Fin q) (F.word w) ℂ) (hS : Swᴴ * Sw = 1)
    (Bw : Matrix (F.word w) (wordOf Cr.I w) ℂ) (lam : ℂ) (hlam : lam ≠ 0) (hB : Bw = lam • (Cr.wordEmb w)ᴴ)
    (hBmem : Bw ∈ (Lp).currentCodeMapBank (shores (Cr.wordAmb w)) u (currents (Cr.wordAmb w)) p
      (Cr.wordAmbChart w) Sw)
    (E : Matrix (F.word w) (F.word w) ℂ) :
    FullListRealisable Cr w E ↔ ∃ c : ℂ, c ≠ 0 ∧ c • E ∈ (Lp).currentCodeMapBank u u p p Sw Sw := by
  have hBa := local_adjoint C conj keep hBmem
  have hemb := Cr.wordEmb_iso w
  constructor
  · rintro ⟨c, hc, h⟩
    have h1 := CodeRanges.bank_of_rangeCharts h
    have h2 := (Lp).currentCodeMapBank_series (by convert Cr.wordAmbChart_iso w) hBa h1
    have h3 := (Lp).currentCodeMapBank_series (by convert Cr.wordAmbChart_iso w) h2 hBmem
    refine ⟨lam * star lam * c, mul_ne_zero (mul_ne_zero hlam (star_ne_zero.mpr hlam)) hc, ?_⟩
    convert h3 using 1
    rw [hB, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, hemb, Matrix.one_mul]
    rw [Matrix.mul_assoc, hemb, Matrix.mul_one]
    congr 1
    ring
  · rintro ⟨c, hc, h⟩
    have h2 := (Lp).currentCodeMapBank_series (by convert hS) hBmem h
    have h3 := (Lp).currentCodeMapBank_series (by convert hS) h2 hBa
    refine ⟨star lam * lam * c, mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hlam) hlam) hc, ?_⟩
    rw [CodeRanges.wordChart]
    apply CodeRanges.bank_of_sandwich
    convert h3 using 1
    rw [hB, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring

namespace FrobNewCodes.PaidCodes

variable {N : FrobNewCodes S} (Pc : N.PaidCodes)

/-- **The single word of a code**: the word of the outer code of a shore, the word `W` of a new code. -/
def slotAmb : Bool ⊕ N.τ → Word (Letter (FramedCyclicPresentation.localPalette D period))
  | .inl s => outerCodeWord D period s
  | .inr t => Pc.word t

/-- **The single chart of a code**: the class chart of an outer code, the chart `A` of a new code. -/
def slotChart : ∀ x : Bool ⊕ N.τ, Matrix (Fin (len (Pc.slotAmb x)) → Fin q ⊕ Fin q) (N.family.code x).H ℂ
  | .inl s => outerCodeChart S.charts s
  | .inr t => Pc.A t

theorem slotChart_iso : ∀ x : Bool ⊕ N.τ, (Pc.slotChart x)ᴴ * Pc.slotChart x = 1
  | .inl s => outerCodeChart_iso S.charts s
  | .inr t => Pc.iso t

/-- **The single word of a word in the codes.** -/
def singleWordAmb : List (Bool ⊕ N.τ) → Word (Letter (FramedCyclicPresentation.localPalette D period))
  | [] => .empty
  | x :: w => .tensor (Pc.slotAmb x) (singleWordAmb w)

/-- **The single chart of a word in the codes**: the ordered product of the single charts of its letters. -/
def singleWordChart : ∀ w : List (Bool ⊕ N.τ),
    Matrix (Fin (len (Pc.singleWordAmb w)) → Fin q ⊕ Fin q) (N.family.word w) ℂ
  | [] => emptyChart q
  | x :: w => orderedProductChart (Pc.slotChart x) (singleWordChart w)

theorem singleWordChart_iso : ∀ w : List (Bool ⊕ N.τ), (Pc.singleWordChart w)ᴴ * Pc.singleWordChart w = 1
  | [] => by
    ext u u'
    simp [singleWordChart, singleWordAmb, len, emptyChart, Matrix.mul_apply, Matrix.one_apply]
    exact Subsingleton.elim (α := Unit) u u'
  | x :: w => orderedProductChart_isometry _ _ (Pc.slotChart_iso x) (singleWordChart_iso w)

variable (C : FramedCyclicPresentation D period)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)
  {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr)
  (source : FrobCodeFamily.Carrier.Hom (N.passV' 1) (N.passW' 1) (core D.presentation))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

/-- The extended family of the placement of the paid codes, placed by ranges. -/
abbrev famRanges : CodeRanges D period N.family N.V' N.W' :=
  (Pc.placement C conj keep positive xfer source).familyRanges xfer roots C conj keep

/-- **The paid product of a code at its doubled word**, the identity at an outer code. -/
def slotB : ∀ x : Bool ⊕ N.τ, Matrix (N.family.code x).H ((Pc.famRanges C conj keep positive xfer source roots).I x) ℂ
  | .inl s => (1 : Matrix (S.outer.X s) (S.outer.X s) ℂ)
  | .inr t => Pc.mulScale C conj keep t • (N.G.code t).m

/-- The scale of the paid product of a code. -/
def slotLam : Bool ⊕ N.τ → ℂ
  | .inl _ => 1
  | .inr t => Pc.mulScale C conj keep t

theorem slotLam_ne : ∀ x, Pc.slotLam C conj keep x ≠ 0
  | .inl _ => one_ne_zero
  | .inr t => Pc.mulScale_ne C conj keep t

theorem slotB_eq : ∀ x, Pc.slotB C conj keep positive xfer source roots x =
    Pc.slotLam C conj keep x • ((Pc.famRanges C conj keep positive xfer source roots).emb x)ᴴ
  | .inl s => by
    show (1 : Matrix (S.outer.X s) (S.outer.X s) ℂ) = (1 : ℂ) • (1 : Matrix (S.outer.X s) (S.outer.X s) ℂ)ᴴ
    rw [Matrix.conjTranspose_one, one_smul]
  | .inr t => by
    show Pc.mulScale C conj keep t • (N.G.code t).m = Pc.mulScale C conj keep t • ((N.G.code t).m)ᴴᴴ
    rw [Matrix.conjTranspose_conjTranspose]

theorem slotB_mem : ∀ x, Pc.slotB C conj keep positive xfer source roots x ∈ (Lp).currentCodeMapBank
    (shores ((Pc.famRanges C conj keep positive xfer source roots).amb x)) (shores (Pc.slotAmb x))
    (currents ((Pc.famRanges C conj keep positive xfer source roots).amb x)) (currents (Pc.slotAmb x))
    ((Pc.famRanges C conj keep positive xfer source roots).ambChart x) (Pc.slotChart x)
  | .inl s => by
    show (1 : Matrix (S.outer.X s) (S.outer.X s) ℂ) ∈ _
    exact outerCode_wire xfer S.charts s
  | .inr t => by
    have h := Pc.mulScale_mem C conj keep t
    show _ ∈ (Lp).currentCodeMapBank (shores (Pc.amb t)) _ (currents (Pc.amb t)) _ _ _
    rw [shores_tensor, currents_tensor]
    exact h

/-- **The paid products of a word**, letter by letter. -/
def wordB : ∀ w : List (Bool ⊕ N.τ),
    Matrix (N.family.word w) (wordOf (Pc.famRanges C conj keep positive xfer source roots).I w) ℂ
  | [] => Matrix.of fun _ _ => (1 : ℂ)
  | x :: w => Pc.slotB C conj keep positive xfer source roots x ⊗ₖ wordB w

/-- The scale of the paid products of a word. -/
def wordLam : List (Bool ⊕ N.τ) → ℂ
  | [] => 1
  | x :: w => Pc.slotLam C conj keep x * wordLam w

theorem wordLam_ne : ∀ w, Pc.wordLam C conj keep w ≠ 0
  | [] => one_ne_zero
  | x :: w => mul_ne_zero (Pc.slotLam_ne C conj keep x) (wordLam_ne w)

theorem wordB_eq : ∀ w, Pc.wordB C conj keep positive xfer source roots w =
    Pc.wordLam C conj keep w • ((Pc.famRanges C conj keep positive xfer source roots).wordEmb w)ᴴ
  | [] => by
    ext u u'
    simp [wordB, wordLam, CodeRanges.wordEmb]
  | x :: w => by
    show Pc.slotB C conj keep positive xfer source roots x ⊗ₖ Pc.wordB C conj keep positive xfer source roots w =
      (Pc.slotLam C conj keep x * Pc.wordLam C conj keep w) •
        ((Pc.famRanges C conj keep positive xfer source roots).emb x ⊗ₖ
          (Pc.famRanges C conj keep positive xfer source roots).wordEmb w)ᴴ
    rw [Pc.slotB_eq, wordB_eq w, Matrix.conjTranspose_kronecker, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul]

theorem wordB_mem : ∀ w, Pc.wordB C conj keep positive xfer source roots w ∈ (Lp).currentCodeMapBank
    (shores ((Pc.famRanges C conj keep positive xfer source roots).wordAmb w)) (shores (Pc.singleWordAmb w))
    (currents ((Pc.famRanges C conj keep positive xfer source roots).wordAmb w)) (currents (Pc.singleWordAmb w))
    ((Pc.famRanges C conj keep positive xfer source roots).wordAmbChart w) (Pc.singleWordChart w)
  | [] => by
    have h := one_mem_bank_pinChart (thetaData C positive)
      (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))) (Equiv.refl _)
    refine Set.mem_of_eq_of_mem ?_ h
    funext u u'
    show (1 : ℂ) = (1 : Matrix Unit Unit ℂ) u u'
    rw [Matrix.one_apply, if_pos (Subsingleton.elim (α := Unit) u u')]
  | x :: w => by
    have h := (Lp).currentCodeMapBank_parallel (Pc.slotB_mem C conj keep positive xfer source roots x)
      (wordB_mem w)
    show _ ∈ (Lp).currentCodeMapBank
      (shores (.tensor ((Pc.famRanges C conj keep positive xfer source roots).amb x)
        ((Pc.famRanges C conj keep positive xfer source roots).wordAmb w)))
      (shores (.tensor (Pc.slotAmb x) (Pc.singleWordAmb w)))
      (currents (.tensor ((Pc.famRanges C conj keep positive xfer source roots).amb x)
        ((Pc.famRanges C conj keep positive xfer source roots).wordAmb w)))
      (currents (.tensor (Pc.slotAmb x) (Pc.singleWordAmb w))) _ _
    rw [shores_tensor, shores_tensor, currents_tensor, currents_tensor]
    exact h

/-- **A map on a word in the codes is realisable at the placement of the paid codes iff it is at the single
charts** (Lemma 15.67): the paid products of the word bridge the two readings. -/
theorem singleWord_iff (w : List (Bool ⊕ N.τ)) (E : Matrix (N.family.word w) (N.family.word w) ℂ) :
    FullListRealisable (Pc.famRanges C conj keep positive xfer source roots) w E ↔
      ∃ c : ℂ, c ≠ 0 ∧ c • E ∈ (Lp).currentCodeMapBank (shores (Pc.singleWordAmb w)) (shores (Pc.singleWordAmb w))
        (currents (Pc.singleWordAmb w)) (currents (Pc.singleWordAmb w)) (Pc.singleWordChart w)
        (Pc.singleWordChart w) :=
  fullListRealisable_iff_of_bridge C conj keep _ w _ (Pc.singleWordChart_iso w) _ _ (Pc.wordLam_ne C conj keep w)
    (Pc.wordB_eq C conj keep positive xfer source roots w) (Pc.wordB_mem C conj keep positive xfer source roots w) E

end FrobNewCodes.PaidCodes

end SymPlGH.Evaluation.Odd.Record
