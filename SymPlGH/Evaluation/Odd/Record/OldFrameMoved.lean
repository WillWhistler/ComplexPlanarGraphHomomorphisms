module

public import SymPlGH.Evaluation.Odd.Record.OldFrameRoot
public import SymPlGH.Evaluation.Odd.Record.LetterLinesConj
public import SymPlGH.Core.DoubleHadamardNeutralPassage

/-!
# The record datum on old letters in moved coordinates

Lemmas 13.23 and 13.19 (the passages through the letters as compressed cables,
the opened readers of the actions), Section 14.

When every old letter `a` is moved by a unitary `W a`, each code passage `c ↦ (W a ⊗ 1) c (1 ⊗ (W a)ᴴ)` and each
projection of its reader conjugated by `W a`, the cable of the code passages through `a` and its compression are moved
by `W a` (`cablePass_transport`, `compPass_transport`), and the opened reader of its action is conjugated by `1 ⊗ W a`
(`actionReader_moved`). The record datum on the moved letters is the datum on the first letters with its letters read
in the moved coordinates (`oldFrameDatumAt_eq_withLetters`), its passages and readers moved by `W`
(`oldFrameDatumAt_passage_moved`, `oldFrameDatumAt_reader_moved`). So the letter lines of the datum on the first
letters, moved by `1 ⊗ W a`, are letter lines of the datum on the moved letters, at the same matrix units, with entries
in every subring containing those of the first lines and of the unitaries (`oldFrameDatumAt_exists_movedLines`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened SymPlGH.Even.Record
open scoped Matrix Kronecker

/-! ## Cables of moved passages -/

section Cable

variable {Y Y₀ : Type} [Fintype Y] [DecidableEq Y] [Fintype Y₀] [DecidableEq Y₀] (W : Matrix Y Y₀ ℂ)
  (iso : Wᴴ * W = 1) (coiso : W * Wᴴ = 1)

include iso coiso in
/-- **An ordered product of conjugates by a unitary is the conjugate of the product.** -/
theorem list_prod_ofFn_conj {m : ℕ} (A : Fin m → Matrix Y₀ Y₀ ℂ) :
    (List.ofFn fun i => W * A i * Wᴴ).prod = W * (List.ofFn A).prod * Wᴴ := by
  induction m with
  | zero => simp [coiso]
  | succ m ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih (fun i => A i.succ)]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, iso, Matrix.one_mul]

include iso coiso in
/-- **The blocks of the cable of moved passages are the moved blocks.** -/
theorem cableBlocks_transport {k : ℕ} {C : Fin k → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (P₀ : ∀ i, Matrix (Y₀ × C i) (C i × Y₀) ℂ) (a c : ∀ i, C i) :
    cableBlocks (fun i => transportCodePassage W (P₀ i)) a c = W * cableBlocks P₀ a c * Wᴴ := by
  unfold cableBlocks
  simp only [transportCodePassage_block]
  exact list_prod_ofFn_conj W iso coiso _

include iso coiso in
/-- **The cable of moved passages is the moved cable** (Lemma 13.19). -/
theorem cablePass_transport {k : ℕ} {C : Fin k → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (P₀ : ∀ i, Matrix (Y₀ × C i) (C i × Y₀) ℂ) :
    cablePass (fun i => transportCodePassage W (P₀ i)) = transportCodePassage W (cablePass P₀) := by
  ext ⟨y, a⟩ ⟨c, z⟩
  have e := congrFun₂ (transportCodePassage_block W (cablePass P₀) a c) y z
  change cableBlocks _ a c y z = _
  rw [cableBlocks_transport W iso coiso]
  exact e.symm

include iso coiso in
/-- **The compressed passage through a moved carrier is the moved compressed passage** (Lemma 13.19). -/
theorem compPass_transport {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (P : F.Carrier Y)
    (P₀ : F.Carrier Y₀) (hP : ∀ c, P.pass c = transportCodePassage W (P₀.pass c)) {N : ℕ} (sort : Fin N → σ)
    {k : ℕ} (ι : Matrix (F.Tup sort) (Fin k) ℂ) :
    F.compPass P sort ι =
      (W ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * F.compPass P₀ sort ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Wᴴ) := by
  have e : F.framePassage P sort = transportCodePassage W (F.framePassage P₀ sort) := by
    rw [← cablePass_transport W iso coiso]
    exact congrArg cablePass (funext fun i => hP (sort i))
  have h₁ : ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * (W ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) =
      (W ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * ((1 : Matrix Y₀ Y₀ ℂ) ⊗ₖ ιᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have h₂ : ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ Wᴴ) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (ι ⊗ₖ (1 : Matrix Y₀ Y₀ ℂ)) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Wᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  unfold CodeFamily.compPass
  rw [e]
  unfold transportCodePassage
  simp only [Matrix.mul_assoc]
  rw [h₂, ← Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ), h₁, Matrix.mul_assoc]

end Cable

/-! ## Readers of moved actions -/

section Reader

/-- **The reader of an action by conjugated projections is the conjugated reader** (Lemma 13.23). -/
theorem actionReader_conj {G X Y Y₀ : Type} [Fintype G] [DecidableEq G] [Fintype X] [Fintype Y] [DecidableEq Y]
    [Fintype Y₀] [DecidableEq Y₀] (m : Matrix G (G × G) ℂ) (h : X → G → ℂ) (ρ₀ : X → Matrix Y₀ Y₀ ℂ)
    (W : Matrix Y Y₀ ℂ) :
    actionReader m h (fun x => W * ρ₀ x * Wᴴ) =
      ((1 : Matrix G G ℂ) ⊗ₖ W) * actionReader m h ρ₀ * ((1 : Matrix G G ℂ) ⊗ₖ Wᴴ) := by
  unfold actionReader
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k)

/-- **The opened reader of a moved action is the conjugated reader** (Lemma 13.23), along an equality of the reading
codes. -/
theorem actionReader_moved {s s₀ : σ} (hs : s = s₀) {Y Y₀ : Type} [Fintype Y] [DecidableEq Y] [Fintype Y₀]
    [DecidableEq Y₀] (W : Matrix Y Y₀ ℂ) (ρ : F.X s → Matrix Y Y ℂ) (ρ₀ : F.X s₀ → Matrix Y₀ Y₀ ℂ)
    (hρ : ∀ x, ρ x = W * ρ₀ (cast (congrArg F.X hs) x) * Wᴴ) (i : Fin (F.slotCount sort s)) :
    actionReader (F.compMulOf sort R.ι) (slotIdem R s i) ρ =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ W) *
        actionReader (F.compMulOf sort R.ι) (slotIdem R s₀ (Fin.cast (congrArg (F.slotCount sort) hs) i)) ρ₀ *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Wᴴ) := by
  subst hs
  have e : ρ = fun x => W * ρ₀ x * Wᴴ := funext hρ
  subst e
  exact actionReader_conj _ _ ρ₀ W

end Reader

/-! ## The datum on moved old letters -/

section Datum

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k) (letters : ℕ) {oldDim oldDim₀ : Fin letters → ℕ}
  {carrier : ∀ x, F.Carrier (Fin (oldDim x))} {carrier₀ : ∀ x, F.Carrier (Fin (oldDim₀ x))}
  (dual : Fin letters → Fin letters)
  (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
  (I₀ : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim₀ carrier₀ dual) k)
  (rd : ∀ a, F.Reader (carrier a) (I.letterSort a)) (rd₀ : ∀ a, F.Reader (carrier₀ a) (I₀.letterSort a))
  (h e : Fin k → ℂ)

/-- **The record datum on moved old letters is the datum on the first letters with its letters read in the moved
coordinates**: the two share the reference, the slots, the duals, the root and the reading. -/
theorem oldFrameDatumAt_eq_withLetters :
    oldFrameDatumAt R letters oldDim carrier dual I rd h e =
      (oldFrameDatumAt R letters oldDim₀ carrier₀ dual I₀ rd₀ h e).withLetters oldDim I.letterSort
        (oldFrameDatumAt R letters oldDim carrier dual I rd h e).passage
        (oldFrameDatumAt R letters oldDim carrier dual I rd h e).reader I.coupons I.couponIn I.couponOut I.coupon
        I.cup I.cap :=
  rfl

variable (W : ∀ a, Matrix (Fin (oldDim a)) (Fin (oldDim₀ a)) ℂ) (iso : ∀ a, (W a)ᴴ * W a = 1)
  (coiso : ∀ a, W a * (W a)ᴴ = 1)
  (hc : ∀ a c, (carrier a).pass c = transportCodePassage (W a) ((carrier₀ a).pass c))
  (hls : ∀ a, I.letterSort a = I₀.letterSort a)
  (hρ : ∀ a x, (rd a).proj x = W a * (rd₀ a).proj (cast (congrArg F.X (hls a)) x) * (W a)ᴴ)

include iso coiso hc in
/-- **The passage through a moved old letter is the moved passage** (Lemma 13.19): the passage of the datum on the moved
letters at `a` is that of the datum on the first letters moved by `W a`. -/
theorem ofOld_passage_moved (a : Fin letters) :
    letterCompress (F.compPass (carrier a) sort R.ι) (1 : Matrix (Fin (oldDim a)) (Fin (oldDim a)) ℂ) =
      (W a ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
        letterCompress (F.compPass (carrier₀ a) sort R.ι) (1 : Matrix (Fin (oldDim₀ a)) (Fin (oldDim₀ a)) ℂ) *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (W a)ᴴ) := by
  rw [letterCompress_one, letterCompress_one]
  exact compPass_transport (W a) (iso a) (coiso a) F (carrier a) (carrier₀ a) (hc a) sort R.ι

include iso coiso hc hρ in
/-- **The letter lines of the datum on moved old letters** (for Lemma 14.32): the letter lines of the datum on
the first letters moved by `1 ⊗ W a` are letter lines of the datum on the moved letters, at the same matrix units, and
their entries lie in every subring containing those of the first lines and of the unitaries. -/
theorem oldFrameDatumAt_exists_movedLines (alg : ∀ a p q, W a p q ∈ ComplexRecordData.algebraicImage)
    (U : (oldFrameDatumAt R letters oldDim₀ carrier₀ dual I₀ rd₀ h e).ReferenceUnits)
    (M : (oldFrameDatumAt R letters oldDim₀ carrier₀ dual I₀ rd₀ h e).LetterLines U) (S : Subring ℂ)
    (hM : ∀ z ∈ ComplexRecordData.moritaEntries U M, z ∈ S) (hW : ∀ a p q, W a p q ∈ S) :
    ∃ (U' : (oldFrameDatumAt R letters oldDim carrier dual I rd h e).ReferenceUnits)
      (M' : (oldFrameDatumAt R letters oldDim carrier dual I rd h e).LetterLines U'),
        ∀ z ∈ ComplexRecordData.moritaEntries U' M', z ∈ S := by
  rw [oldFrameDatumAt_eq_withLetters R letters dual I I₀ rd rd₀ h e]
  exact ⟨U.toWithLetters,
    ComplexRecordData.LetterLines.moved (C := oldFrameDatumAt R letters oldDim₀ carrier₀ dual I₀ rd₀ h e)
      (d' := oldDim) (ls' := I.letterSort) (P' := (oldFrameDatumAt R letters oldDim carrier dual I rd h e).passage)
      (Rd' := (oldFrameDatumAt R letters oldDim carrier dual I rd h e).reader) (cps := I.coupons) (cin := I.couponIn)
      (cout := I.couponOut) (cp := I.coupon) (cu := I.cup) (ca := I.cap) W iso coiso
      (ofOld_passage_moved R letters W iso coiso hc) hls
      (fun a i => actionReader_moved R (hls a) (W a) (rd a).proj (rd₀ a).proj (hρ a) i) U M alg,
    ComplexRecordData.moritaEntries_moved_mem (C := oldFrameDatumAt R letters oldDim₀ carrier₀ dual I₀ rd₀ h e)
      (d' := oldDim) (ls' := I.letterSort) (P' := (oldFrameDatumAt R letters oldDim carrier dual I rd h e).passage)
      (Rd' := (oldFrameDatumAt R letters oldDim carrier dual I rd h e).reader) (cps := I.coupons) (cin := I.couponIn)
      (cout := I.couponOut) (cp := I.coupon) (cu := I.cup) (ca := I.cap) W iso coiso
      (ofOld_passage_moved R letters W iso coiso hc) hls
      (fun a i => actionReader_moved R (hls a) (W a) (rd a).proj (rd₀ a).proj (hρ a) i) alg U M S hM hW⟩

end Datum

end SymPlGH.Evaluation.Odd.Record
