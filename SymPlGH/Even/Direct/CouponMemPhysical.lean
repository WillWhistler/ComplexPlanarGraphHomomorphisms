module

public import SymPlGH.Even.Direct.Route.RouteCouponMem

/-!
# A coupon of the even datum as a bank member on the physical words of its words

Lemma 14.35 (the coupons of the probe bank), Theorem 14.1
(a word of letters is placed on the concatenation of the physical words of its letters, with
the ordered product of their charts), and the typed coupons of Lemma 13.25.

When the letters of the two words of a coupon are physical letters (`PhysicalLetter`), the coupon is a bank member at
the charts of its words exactly when its reading on the colourings of the two physical words (`couponPhys`: the
entries of the coupon on index lists against the coordinates of the letters) is a bank member at the identity charts
of the physical words (`EvenDatumCore.couponMem_iff_phys`). The reading depends only on the physical words, the
coordinates of the letters and the entries of the coupon on index lists: sums over the coordinates of two words of
letters of the same dimensions agree (`sum_listWordIdx_congr`). So membership passes between two data whose coupons
have the same entries on words with the same physical words, currents and coordinates, letter by letter of the same
dimensions (`EvenDatumCore.couponMem_transfer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix Kronecker

/-! ## Sums over the coordinates of two words of the same dimensions -/

section Sums

/-- Sums over `Fin m` and `Fin n` of a function of the values agree when `m = n`. -/
theorem sum_fin_congr {M : Type} [AddCommMonoid M] {m n : ℕ} (h : m = n) (G : ℕ → M) :
    ∑ x : Fin m, G x.val = ∑ x : Fin n, G x.val := by
  subst h
  rfl

variable {n₁ n₂ : ℕ} (d₁ : Option (Fin n₁) → ℕ) (d₂ : Option (Fin n₂) → ℕ)

/-- **Sums over the coordinates of two words of letters with the same dimensions agree** on functions of the index
lists. -/
theorem sum_listWordIdx_congr {M : Type} [AddCommMonoid M] :
    ∀ (w₁ : List (Fin n₁)) (w₂ : List (Fin n₂)), List.Forall₂ (fun a b => d₁ (some a) = d₂ (some b)) w₁ w₂ →
      ∀ F : List ℕ → M, ∑ o : SymPlGH.Decision.Spaces.Word.Index d₁ (listWord w₁), F (listWordIdx d₁ w₁ o) =
        ∑ o : SymPlGH.Decision.Spaces.Word.Index d₂ (listWord w₂), F (listWordIdx d₂ w₂ o)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | a :: w₁, b :: w₂, h, F => by
      obtain ⟨hab, h⟩ := List.forall₂_cons.mp h
      change ∑ o : Fin (d₁ (some a)) × SymPlGH.Decision.Spaces.Word.Index d₁ (listWord w₁),
          F (o.1.val :: listWordIdx d₁ w₁ o.2) =
        ∑ o : Fin (d₂ (some b)) × SymPlGH.Decision.Spaces.Word.Index d₂ (listWord w₂),
          F (o.1.val :: listWordIdx d₂ w₂ o.2)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hin : ∀ v : ℕ, ∑ o : SymPlGH.Decision.Spaces.Word.Index d₁ (listWord w₁), F (v :: listWordIdx d₁ w₁ o) =
          ∑ o : SymPlGH.Decision.Spaces.Word.Index d₂ (listWord w₂), F (v :: listWordIdx d₂ w₂ o) :=
        fun v => sum_listWordIdx_congr w₁ w₂ h fun l => F (v :: l)
      simp only [hin]
      exact sum_fin_congr hab fun v => ∑ o : SymPlGH.Decision.Spaces.Word.Index d₂ (listWord w₂),
        F (v :: listWordIdx d₂ w₂ o)

/-- **The index list of a coordinate of a word of letters determines the coordinate.** -/
theorem listWordIdx_injective {n : ℕ} (d : Option (Fin n) → ℕ) :
    ∀ (w : List (Fin n)) {o o' : SymPlGH.Decision.Spaces.Word.Index d (listWord w)},
      listWordIdx d w o = listWordIdx d w o' → o = o'
  | [], o, o', _ => rfl
  | _ :: w, o, o', h => by
    obtain ⟨o₁, o₂⟩ := o
    obtain ⟨o₁', o₂'⟩ := o'
    have h' : o₁.val :: listWordIdx d w o₂ = o₁'.val :: listWordIdx d w o₂' := h
    obtain ⟨h1, h2⟩ := List.cons.inj h'
    rw [Fin.ext h1, listWordIdx_injective d w h2]

end Sums

/-- A matrix between two charts each followed by an identity read through an equivalence. -/
theorem mul_submatrix_one_mul {X Y IF JF I J : Type} [Fintype IF] [Fintype JF] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix X IF ℂ) (B : Matrix Y JF ℂ) (eI : IF ≃ I) (eJ : JF ≃ J)
    (M : Matrix J I ℂ) :
    B * (1 : Matrix J J ℂ).submatrix eJ id * M * (A * (1 : Matrix I I ℂ).submatrix eI id)ᴴ =
      B * M.submatrix eJ eI * Aᴴ := by
  rw [Matrix.conjTranspose_mul, ← one_submatrix_mul_mul eI eJ M]
  simp only [Matrix.mul_assoc]

/-- A matrix between two isometries whose compression vanishes is zero. -/
theorem eq_zero_of_isometry_mul {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (A : Matrix X I ℂ) (B : Matrix Y J ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (M : Matrix J I ℂ)
    (h : B * M * Aᴴ = 0) : M = 0 :=
  calc M = (Bᴴ * B) * M * (Aᴴ * A) := by rw [hA, hB, Matrix.one_mul, Matrix.mul_one]
    _ = Bᴴ * (B * M * Aᴴ) * A := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- **The chart of a word of placed letters is an isometry** (Theorem 14.1). -/
theorem tupleChart_isometry {n : ℕ} {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {A : SymPlGH.Decision.Spaces.Alphabet (Option (Fin n))} (B : BankLetters A R)
    (W : SymPlGH.Decision.Spaces.Word (Option (Fin n))) : (B.tupleChart W)ᴴ * B.tupleChart W = 1 := by
  rw [← typedChart_gram (B.tupleChart W) (B.tupleChart_typed W), B.typedChart_tupleChart W]
  exact B.realization.chart_isometry W

/-! ## The reading of a coupon on the colourings of physical words -/

namespace EvenDatumCore

variable {q : ℕ} {P : Presentation q q} (R₀ : ResiduePalette P) {L : ExactFieldPresentation}
  (ι : P.field.K →+* L.K) (period : ℕ)
  {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore L.K L.complexEmbedding names dimOf)
  (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **The reading of a coupon on colourings** of lengths `m` (input) and `m'` (output): the sum, over the coordinates
of its two words, of its entries on their index lists against the products of the coordinates of the letters. -/
def couponPhys (k : Fin C.coupons) (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ) (m m' : ℕ) :
    Matrix (Fin m' → Fin q ⊕ Fin q) (Fin m → Fin q ⊕ Fin q) ℂ := fun z' z =>
  ∑ o : SymPlGH.Decision.Spaces.Word.Index (C.fullDim f conj) (listWord ((C.couponWords k).2.map C.lo)),
    ∑ i : SymPlGH.Decision.Spaces.Word.Index (C.fullDim f conj) (listWord ((C.couponWords k).1.map C.lo)),
      wordEmbed fine embed (C.couponWords k).2 (listWordIdx (C.fullDim f conj) ((C.couponWords k).2.map C.lo) o)
          (List.ofFn z') *
        L.complexEmbedding (C.couponTable k (listWordIdx (C.fullDim f conj) ((C.couponWords k).2.map C.lo) o)
          (listWordIdx (C.fullDim f conj) ((C.couponWords k).1.map C.lo) i)) *
        star (wordEmbed fine embed (C.couponWords k).1
          (listWordIdx (C.fullDim f conj) ((C.couponWords k).1.map C.lo) i) (List.ofFn z))

/-- The reading of a coupon is the same on colourings of equal lengths. -/
theorem couponPhys_cast (k : Fin C.coupons) (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ)
    {m₁ m₁' m₂ m₂' : ℕ} (h : m₁ = m₂) (h' : m₁' = m₂') :
    (C.couponPhys f conj k fine embed m₂ m₂').submatrix (colouringCast h') (colouringCast h) =
      C.couponPhys f conj k fine embed m₁ m₁' := by
  subst h h'
  ext z' z
  rfl

/-- The coupon of the datum read on the coordinates of the letters of its two words. -/
def couponRead (k : Fin C.coupons) :
    Matrix (SymPlGH.Decision.Spaces.Word.Index (C.datum f conj).tensorsR.dim (listWord ((C.couponWords k).2.map C.lo)))
      (SymPlGH.Decision.Spaces.Word.Index (C.datum f conj).tensorsR.dim (listWord ((C.couponWords k).1.map C.lo))) ℂ :=
  fun o i => (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) o i

/-- The entry of a coupon of the datum read in the full alphabet at two coordinates. -/
theorem read_coupon_fullIdx (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (k : Fin C.coupons)
    (o : SymPlGH.Decision.Spaces.Word.Index (C.fullDim f conj) (listWord ((C.couponWords k).2.map C.lo)))
    (i : SymPlGH.Decision.Spaces.Word.Index (C.fullDim f conj) (listWord ((C.couponWords k).1.map C.lo))) :
    (C.couponRead f conj k).submatrix
        (C.fullIdxEquiv f conj ((C.couponWords k).2.map C.lo)) (C.fullIdxEquiv f conj ((C.couponWords k).1.map C.lo))
        o i =
      L.complexEmbedding (C.couponTable k (listWordIdx (C.fullDim f conj) ((C.couponWords k).2.map C.lo) o)
        (listWordIdx (C.fullDim f conj) ((C.couponWords k).1.map C.lo) i)) := by
  change L.complexEmbedding ((C.datum f conj).coupon k
    ((C.datum f conj).indexEquiv ((C.datum f conj).couponOut k)
      (C.fullIdxEquiv f conj ((C.datum f conj).couponOut k) o))
    ((C.datum f conj).indexEquiv ((C.datum f conj).couponIn k)
      (C.fullIdxEquiv f conj ((C.datum f conj).couponIn k) i))) = _
  refine (congrArg L.complexEmbedding (C.coupon_entry hf (RingHom.id L.K) (fun _ => rfl) k _ _)).trans ?_
  rw [RingHom.id_apply]
  exact congrArg L.complexEmbedding (congrArg₂ (C.couponTable k) (C.idx_fullIdx f conj _ o) (C.idx_fullIdx f conj _ i))

/-- **The chart compression of a coupon of physical letters is its reading on the realized colourings.** -/
theorem tupleChart_coupon (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀ period ι) (Fin (dimOf names[i])))
    {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ}
    {cur : ℕ → List (localExt R₀ period ι).PortCurrent} (k : Fin C.coupons)
    (hU : ∀ a ∈ (C.couponWords k).1, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a)
    (hV : ∀ a ∈ (C.couponWords k).2, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a) :
    (C.fullBankLetters f conj codePl pl).tupleChart (listWord ((C.couponWords k).2.map C.lo)) *
        (C.couponRead f conj k).submatrix (C.fullIdxEquiv f conj ((C.couponWords k).2.map C.lo))
          (C.fullIdxEquiv f conj ((C.couponWords k).1.map C.lo)) *
        ((C.fullBankLetters f conj codePl pl).tupleChart (listWord ((C.couponWords k).1.map C.lo)))ᴴ =
      C.couponPhys f conj k fine embed
        (len ((C.fullBankLetters f conj codePl pl).realization.realize
          (listWord ((C.couponWords k).1.map C.lo))))
        (len ((C.fullBankLetters f conj codePl pl).realization.realize
          (listWord ((C.couponWords k).2.map C.lo)))) := by
  ext z' z
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun i _ => ?_
  rw [tupleChart_physical _ _ _ _ _ _ hV, tupleChart_physical _ _ _ _ _ _ hU, C.read_coupon_fullIdx f conj hf k o i]

/-- **A coupon of physical letters is a bank member at the charts of its words exactly when its reading on the
colourings of the physical words of its words is a bank member at their identity charts**
(Theorem 14.1 and Lemma 14.35).
-/
theorem couponMem_iff_phys (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀ period ι) (Fin (dimOf names[i])))
    {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ}
    {cur : ℕ → List (localExt R₀ period ι).PortCurrent} (k : Fin C.coupons)
    (hU : ∀ a ∈ (C.couponWords k).1, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a)
    (hV : ∀ a ∈ (C.couponWords k).2, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a)
    {fU fV : List Bool} (hfU : wordFine fine (C.couponWords k).1 = fU) (hfV : wordFine fine (C.couponWords k).2 = fV)
    {cU cV : List (localExt R₀ period ι).PortCurrent}
    (hcU : wordCurrent (localExt R₀ period ι) cur (C.couponWords k).1 = cU)
    (hcV : wordCurrent (localExt R₀ period ι) cur (C.couponWords k).2 = cV) :
    C.CouponMem R₀ ι period f conj codePl pl k ↔
      C.couponPhys f conj k fine embed fU.length fV.length ∈ (localExt R₀ period ι).currentCodeMapBank
        (fun j => fU.getD j.val false) (fun j => fV.getD j.val false)
        (fun j => currentAt (localExt R₀ period ι) cU j) (fun j => currentAt (localExt R₀ period ι) cV j)
        (1 : Matrix (Fin fU.length → Fin q ⊕ Fin q) (Fin fU.length → Fin q ⊕ Fin q) ℂ)
        (1 : Matrix (Fin fV.length → Fin q ⊕ Fin q) (Fin fV.length → Fin q ⊕ Fin q) ℂ) := by
  subst hfU hfV hcU hcV
  set B := C.fullBankLetters f conj codePl pl
  have hX := len_physical B C.lo fine embed cur _ hU
  have hY := len_physical B C.lo fine embed cur _ hV
  have hsU := shores_physical B C.lo fine embed cur _ hU
  have hsV := shores_physical B C.lo fine embed cur _ hV
  have hcU := currents_physical B C.lo fine embed cur _ hU
  have hcV := currents_physical B C.lo fine embed cur _ hV
  have hmem : C.CouponMem R₀ ι period f conj codePl pl k ↔
      C.couponPhys f conj k fine embed (len (B.realization.realize (listWord ((C.couponWords k).1.map C.lo))))
          (len (B.realization.realize (listWord ((C.couponWords k).2.map C.lo)))) ∈
        (localExt R₀ period ι).currentCodeMapBank
          (shores (B.realization.realize (listWord ((C.couponWords k).1.map C.lo))))
          (shores (B.realization.realize (listWord ((C.couponWords k).2.map C.lo))))
          (currents (B.realization.realize (listWord ((C.couponWords k).1.map C.lo))))
          (currents (B.realization.realize (listWord ((C.couponWords k).2.map C.lo))))
          (1 : Matrix (Fin (len (B.realization.realize (listWord ((C.couponWords k).1.map C.lo)))) → Fin q ⊕ Fin q)
            (Fin (len (B.realization.realize (listWord ((C.couponWords k).1.map C.lo)))) → Fin q ⊕ Fin q) ℂ)
          (1 : Matrix (Fin (len (B.realization.realize (listWord ((C.couponWords k).2.map C.lo)))) → Fin q ⊕ Fin q)
            (Fin (len (B.realization.realize (listWord ((C.couponWords k).2.map C.lo)))) → Fin q ⊕ Fin q) ℂ) := by
    show C.couponRead f conj k ∈ (localExt R₀ period ι).currentCodeMapBank
        (shores (B.realization.realize (listWord ((C.couponWords k).1.map C.lo))))
        (shores (B.realization.realize (listWord ((C.couponWords k).2.map C.lo))))
        (currents (B.realization.realize (listWord ((C.couponWords k).1.map C.lo))))
        (currents (B.realization.realize (listWord ((C.couponWords k).2.map C.lo))))
        (B.tupleChart (listWord ((C.couponWords k).1.map C.lo)) *
          C.wC f conj (listWord ((C.couponWords k).1.map C.lo)))
        (B.tupleChart (listWord ((C.couponWords k).2.map C.lo)) *
          C.wC f conj (listWord ((C.couponWords k).2.map C.lo))) ↔ _
    simp only [ResiduePalette.currentCodeMapBank, Set.mem_ofPred_eq]
    rw [C.wC_listWord f conj, C.wC_listWord f conj, mul_submatrix_one_mul,
      C.tupleChart_coupon R₀ ι period f conj hf codePl pl k hU hV, Matrix.one_mul, Matrix.conjTranspose_one,
      Matrix.mul_one]
  rw [hmem]
  constructor
  · intro h
    have h' := (localExt R₀ period ι).currentCodeMapBank_recastCuts
      (u' := fun j => (wordFine fine (C.couponWords k).1).getD j.val false)
      (v' := fun j => (wordFine fine (C.couponWords k).2).getD j.val false)
      (p' := fun j => currentAt (localExt R₀ period ι) (wordCurrent (localExt R₀ period ι) cur (C.couponWords k).1) j)
      (q' := fun j => currentAt (localExt R₀ period ι) (wordCurrent (localExt R₀ period ι) cur (C.couponWords k).2) j)
      h hX.symm hY.symm
      (funext fun j => hsU (Fin.cast hX.symm j)) (funext fun j => hsV (Fin.cast hY.symm j))
      (funext fun j => hcU (Fin.cast hX.symm j)) (funext fun j => hcV (Fin.cast hY.symm j))
      (colouringCast hX.symm) (colouringCast hY.symm)
      (Matrix.submatrix_one_equiv (colouringCast hX.symm)) (Matrix.submatrix_one_equiv (colouringCast hY.symm))
    rwa [C.couponPhys_cast f conj k fine embed hX.symm hY.symm] at h'
  · intro h
    have h' := (localExt R₀ period ι).currentCodeMapBank_recastCuts h hX hY
      (funext fun j => (hsU j).symm) (funext fun j => (hsV j).symm)
      (funext fun j => (hcU j).symm) (funext fun j => (hcV j).symm)
      (colouringCast hX) (colouringCast hY)
      (Matrix.submatrix_one_equiv (colouringCast hX)) (Matrix.submatrix_one_equiv (colouringCast hY))
    rwa [C.couponPhys_cast f conj k fine embed hX hY] at h'

/-- A coupon reading zero has the zero reading on colourings. -/
theorem couponPhys_eq_zero (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (k : Fin C.coupons)
    (h : (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) = 0) (fine : ℕ → List Bool)
    (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ) (m m' : ℕ) : C.couponPhys f conj k fine embed m m' = 0 := by
  ext z' z
  refine Finset.sum_eq_zero fun o _ => Finset.sum_eq_zero fun i _ => ?_
  have h0 : (C.couponRead f conj k).submatrix (C.fullIdxEquiv f conj ((C.couponWords k).2.map C.lo))
      (C.fullIdxEquiv f conj ((C.couponWords k).1.map C.lo)) o i = 0 := by
    change (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) _ _ = 0
    rw [h]
    rfl
  rw [C.read_coupon_fullIdx f conj hf k o i] at h0
  rw [h0, mul_zero, zero_mul]

/-- **A coupon of physical letters with the zero reading on colourings reads zero.** -/
theorem read_eq_zero_of_couponPhys (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀ period ι) (Fin (dimOf names[i])))
    {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ}
    {cur : ℕ → List (localExt R₀ period ι).PortCurrent} (k : Fin C.coupons)
    (hU : ∀ a ∈ (C.couponWords k).1, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a)
    (hV : ∀ a ∈ (C.couponWords k).2, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a)
    (h : C.couponPhys f conj k fine embed
      (len ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.couponWords k).1.map C.lo))))
      (len ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.couponWords k).2.map C.lo)))) = 0) :
    (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) = 0 := by
  rw [← C.tupleChart_coupon R₀ ι period f conj hf codePl pl k hU hV] at h
  have hX := eq_zero_of_isometry_mul _ _ (tupleChart_isometry _ _) (tupleChart_isometry _ _) _ h
  have hR : C.couponRead f conj k = 0 := by
    have e := congrArg (fun Y => Y.submatrix (C.fullIdxEquiv f conj ((C.couponWords k).2.map C.lo)).symm
      (C.fullIdxEquiv f conj ((C.couponWords k).1.map C.lo)).symm) hX
    simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at e
    exact e.trans (Matrix.ext fun _ _ => rfl)
  ext o i
  exact congrFun (congrFun hR o) i

/-- **Two coupons with the same entries on index lists, the same coordinates and letterwise the same dimensions have
the same reading on colourings** (Lemma 13.25). -/
theorem couponPhys_transfer {names₂ : List ℕ} {dimOf₂ : ℕ → ℕ}
    (C₂ : EvenDatumCore L.K L.complexEmbedding names₂ dimOf₂) {fine fine₂ : ℕ → List Bool}
    {embed embed₂ : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ} (k : Fin C.coupons) (k₂ : Fin C₂.coupons)
    (heU : ∀ l c, wordEmbed fine₂ embed₂ (C₂.couponWords k₂).1 l c = wordEmbed fine embed (C.couponWords k).1 l c)
    (heV : ∀ l c, wordEmbed fine₂ embed₂ (C₂.couponWords k₂).2 l c = wordEmbed fine embed (C.couponWords k).2 l c)
    (hdU : List.Forall₂ (fun a b => C₂.fullDim f conj (some a) = C.fullDim f conj (some b))
      ((C₂.couponWords k₂).1.map C₂.lo) ((C.couponWords k).1.map C.lo))
    (hdV : List.Forall₂ (fun a b => C₂.fullDim f conj (some a) = C.fullDim f conj (some b))
      ((C₂.couponWords k₂).2.map C₂.lo) ((C.couponWords k).2.map C.lo))
    (htab : ∀ o i, C₂.couponTable k₂ o i = C.couponTable k o i) (m m' : ℕ) :
    C₂.couponPhys f conj k₂ fine₂ embed₂ m m' = C.couponPhys f conj k fine embed m m' := by
  ext z' z
  simp only [couponPhys, heU, heV, htab]
  refine (sum_listWordIdx_congr _ _ _ _ hdV fun l =>
    ∑ i : SymPlGH.Decision.Spaces.Word.Index (C₂.fullDim f conj) (listWord ((C₂.couponWords k₂).1.map C₂.lo)),
      wordEmbed fine embed (C.couponWords k).2 l (List.ofFn z') *
        L.complexEmbedding (C.couponTable k l (listWordIdx _ _ i)) *
        star (wordEmbed fine embed (C.couponWords k).1 (listWordIdx _ _ i) (List.ofFn z))).trans ?_
  refine Finset.sum_congr rfl fun o _ => ?_
  exact sum_listWordIdx_congr _ _ _ _ hdU fun l =>
    wordEmbed fine embed (C.couponWords k).2 (listWordIdx (C.fullDim f conj) _ o) (List.ofFn z') *
      L.complexEmbedding (C.couponTable k (listWordIdx (C.fullDim f conj) _ o) l) *
      star (wordEmbed fine embed (C.couponWords k).1 l (List.ofFn z))

/-- **Membership passes between two data along coupons with the same physical reading** (Lemmas 13.25 and 14.35):
coupons with the same entries on index lists, whose words have the same physical words, currents and coordinates and,
letter by letter, the same dimensions. -/
theorem couponMem_transfer {names₂ : List ℕ} {dimOf₂ : ℕ → ℕ} (C₂ : EvenDatumCore L.K L.complexEmbedding names₂ dimOf₂)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hf₂ : ∀ z ∈ C₂.complexData.entries, L.complexEmbedding (f z) = z)
    (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀ period ι) (Fin (dimOf names[i])))
    (codePl₂ : ∀ s, PortPlacement (localExt R₀ period ι) (C₂.family.X s))
    (pl₂ : ∀ i : Fin names₂.length, PortPlacement (localExt R₀ period ι) (Fin (dimOf₂ names₂[i])))
    {fine fine₂ : ℕ → List Bool} {embed embed₂ : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ}
    {cur cur₂ : ℕ → List (localExt R₀ period ι).PortCurrent} (k : Fin C.coupons) (k₂ : Fin C₂.coupons)
    (hU : ∀ a ∈ (C.couponWords k).1, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a)
    (hV : ∀ a ∈ (C.couponWords k).2, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a)
    (hU₂ : ∀ a ∈ (C₂.couponWords k₂).1,
      PhysicalLetter (C₂.fullBankLetters f conj codePl₂ pl₂) C₂.lo fine₂ embed₂ cur₂ a)
    (hV₂ : ∀ a ∈ (C₂.couponWords k₂).2,
      PhysicalLetter (C₂.fullBankLetters f conj codePl₂ pl₂) C₂.lo fine₂ embed₂ cur₂ a)
    (hfU : wordFine fine₂ (C₂.couponWords k₂).1 = wordFine fine (C.couponWords k).1)
    (hfV : wordFine fine₂ (C₂.couponWords k₂).2 = wordFine fine (C.couponWords k).2)
    (hcU : wordCurrent (localExt R₀ period ι) cur₂ (C₂.couponWords k₂).1 =
      wordCurrent (localExt R₀ period ι) cur (C.couponWords k).1)
    (hcV : wordCurrent (localExt R₀ period ι) cur₂ (C₂.couponWords k₂).2 =
      wordCurrent (localExt R₀ period ι) cur (C.couponWords k).2)
    (heU : ∀ l c, wordEmbed fine₂ embed₂ (C₂.couponWords k₂).1 l c = wordEmbed fine embed (C.couponWords k).1 l c)
    (heV : ∀ l c, wordEmbed fine₂ embed₂ (C₂.couponWords k₂).2 l c = wordEmbed fine embed (C.couponWords k).2 l c)
    (hdU : List.Forall₂ (fun a b => C₂.fullDim f conj (some a) = C.fullDim f conj (some b))
      ((C₂.couponWords k₂).1.map C₂.lo) ((C.couponWords k).1.map C.lo))
    (hdV : List.Forall₂ (fun a b => C₂.fullDim f conj (some a) = C.fullDim f conj (some b))
      ((C₂.couponWords k₂).2.map C₂.lo) ((C.couponWords k).2.map C.lo))
    (htab : ∀ o i, C₂.couponTable k₂ o i = C.couponTable k o i) :
    ((C.datum f conj).alph.read (DatumTensors.Gen.coupon k) = 0 →
        (C₂.datum f conj).alph.read (DatumTensors.Gen.coupon k₂) = 0) ∧
      (C.CouponMem R₀ ι period f conj codePl pl k → C₂.CouponMem R₀ ι period f conj codePl₂ pl₂ k₂) := by
  have heq := C.couponPhys_transfer f conj C₂ k k₂ heU heV hdU hdV htab
  refine ⟨fun h0 => C₂.read_eq_zero_of_couponPhys R₀ ι period f conj hf₂ codePl₂ pl₂ k₂ hU₂ hV₂ ?_, fun h => ?_⟩
  · have hX₂ := (len_physical _ _ _ _ _ _ hU₂).trans (congrArg List.length hfU)
    have hY₂ := (len_physical _ _ _ _ _ _ hV₂).trans (congrArg List.length hfV)
    rw [← C₂.couponPhys_cast f conj k₂ fine₂ embed₂ hX₂ hY₂, heq, C.couponPhys_eq_zero f conj hf k h0]
    exact Matrix.ext fun _ _ => rfl
  · rw [C₂.couponMem_iff_phys R₀ ι period f conj hf₂ codePl₂ pl₂ k₂ hU₂ hV₂ hfU hfV hcU hcV, heq]
    exact (C.couponMem_iff_phys R₀ ι period f conj hf codePl pl k hU hV rfl rfl rfl rfl).mp h

/-- **The range projection of the output word of a coupon read on colourings** of length `m`. -/
def projPhys (k : Fin C.coupons) (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ) (m : ℕ) :
    Matrix (Fin m → Fin q ⊕ Fin q) (Fin m → Fin q ⊕ Fin q) ℂ := fun z' z =>
  ∑ o : SymPlGH.Decision.Spaces.Word.Index (C.fullDim f conj) (listWord ((C.couponWords k).2.map C.lo)),
    wordEmbed fine embed (C.couponWords k).2 (listWordIdx (C.fullDim f conj) ((C.couponWords k).2.map C.lo) o)
        (List.ofFn z') *
      star (wordEmbed fine embed (C.couponWords k).2
        (listWordIdx (C.fullDim f conj) ((C.couponWords k).2.map C.lo) o) (List.ofFn z))

/-- Recasting the colouring along an equality of moduli identifies the physical projections. -/
theorem projPhys_cast (k : Fin C.coupons) (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ)
    {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    (C.projPhys f conj k fine embed m₂).submatrix (colouringCast h) (colouringCast h) =
      C.projPhys f conj k fine embed m₁ := by
  subst h
  ext z' z
  rfl

/-- **The range projection of the output word of a coupon of physical letters is a bank member** at the identity
charts of its physical word: the placed identity of the word. -/
theorem projPhys_mem (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀ period ι) (Fin (dimOf names[i])))
    {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ}
    {cur : ℕ → List (localExt R₀ period ι).PortCurrent} (k : Fin C.coupons)
    (hV : ∀ a ∈ (C.couponWords k).2, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a) :
    C.projPhys f conj k fine embed (wordFine fine (C.couponWords k).2).length ∈
      (localExt R₀ period ι).currentCodeMapBank (fun j => (wordFine fine (C.couponWords k).2).getD j.val false)
        (fun j => (wordFine fine (C.couponWords k).2).getD j.val false)
        (fun j => currentAt (localExt R₀ period ι) (wordCurrent (localExt R₀ period ι) cur (C.couponWords k).2) j)
        (fun j => currentAt (localExt R₀ period ι) (wordCurrent (localExt R₀ period ι) cur (C.couponWords k).2) j)
        (1 : Matrix (Fin (wordFine fine (C.couponWords k).2).length → Fin q ⊕ Fin q)
          (Fin (wordFine fine (C.couponWords k).2).length → Fin q ⊕ Fin q) ℂ)
        (1 : Matrix (Fin (wordFine fine (C.couponWords k).2).length → Fin q ⊕ Fin q)
          (Fin (wordFine fine (C.couponWords k).2).length → Fin q ⊕ Fin q) ℂ) := by
  set B := C.fullBankLetters f conj codePl pl
  have hY := len_physical B C.lo fine embed cur _ hV
  have hsV := shores_physical B C.lo fine embed cur _ hV
  have hcV := currents_physical B C.lo fine embed cur _ hV
  have hw := B.tupleChart_wire (listWord ((C.couponWords k).2.map C.lo))
  have key := ResiduePalette.currentCodeMapBank_rechart (R := localExt R₀ period ι)
    (u := shores (B.realization.realize (listWord ((C.couponWords k).2.map C.lo))))
    (v := shores (B.realization.realize (listWord ((C.couponWords k).2.map C.lo))))
    (p := currents (B.realization.realize (listWord ((C.couponWords k).2.map C.lo))))
    (q := currents (B.realization.realize (listWord ((C.couponWords k).2.map C.lo))))
    (1 : Matrix (Fin (len (B.realization.realize (listWord ((C.couponWords k).2.map C.lo)))) → Fin q ⊕ Fin q)
      (Fin (len (B.realization.realize (listWord ((C.couponWords k).2.map C.lo)))) → Fin q ⊕ Fin q) ℂ)
    (1 : Matrix (Fin (len (B.realization.realize (listWord ((C.couponWords k).2.map C.lo)))) → Fin q ⊕ Fin q)
      (Fin (len (B.realization.realize (listWord ((C.couponWords k).2.map C.lo)))) → Fin q ⊕ Fin q) ℂ)
    (B.tupleChart (listWord ((C.couponWords k).2.map C.lo))) (B.tupleChart (listWord ((C.couponWords k).2.map C.lo)))
    (1 : Matrix _ _ ℂ)
  rw [Matrix.one_mul] at key
  have h1 := key.mp hw
  rw [Matrix.mul_one] at h1
  have hP : B.tupleChart (listWord ((C.couponWords k).2.map C.lo)) *
      (B.tupleChart (listWord ((C.couponWords k).2.map C.lo)))ᴴ =
      C.projPhys f conj k fine embed (len (B.realization.realize (listWord ((C.couponWords k).2.map C.lo)))) := by
    ext z' z
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Matrix.conjTranspose_apply, tupleChart_physical _ _ _ _ _ _ hV, tupleChart_physical _ _ _ _ _ _ hV]
  rw [hP] at h1
  have h' := (localExt R₀ period ι).currentCodeMapBank_recastCuts
    (u' := fun j => (wordFine fine (C.couponWords k).2).getD j.val false)
    (v' := fun j => (wordFine fine (C.couponWords k).2).getD j.val false)
    (p' := fun j => currentAt (localExt R₀ period ι) (wordCurrent (localExt R₀ period ι) cur (C.couponWords k).2) j)
    (q' := fun j => currentAt (localExt R₀ period ι) (wordCurrent (localExt R₀ period ι) cur (C.couponWords k).2) j)
    h1 hY.symm hY.symm
    (funext fun j => hsV (Fin.cast hY.symm j)) (funext fun j => hsV (Fin.cast hY.symm j))
    (funext fun j => hcV (Fin.cast hY.symm j)) (funext fun j => hcV (Fin.cast hY.symm j))
    (colouringCast hY.symm) (colouringCast hY.symm)
    (Matrix.submatrix_one_equiv (colouringCast hY.symm)) (Matrix.submatrix_one_equiv (colouringCast hY.symm))
  rwa [C.projPhys_cast f conj k fine embed hY.symm] at h'

/-- **A coupon with the identity entries between one word in its two places is a bank member** at the charts of its
words, when its letters are physical letters: its reading on colourings is the range projection of the word. -/
theorem couponMem_of_identity (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀ period ι) (Fin (dimOf names[i])))
    {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ}
    {cur : ℕ → List (localExt R₀ period ι).PortCurrent} (k : Fin C.coupons)
    (hV : ∀ a ∈ (C.couponWords k).2, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a)
    (hw : (C.couponWords k).1 = (C.couponWords k).2) (ht : ∀ o i, C.couponTable k o i = if o = i then 1 else 0) :
    C.CouponMem R₀ ι period f conj codePl pl k := by
  have hU : ∀ a ∈ (C.couponWords k).1, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a :=
    fun a ha => hV a (hw ▸ ha)
  rw [C.couponMem_iff_phys R₀ ι period f conj hf codePl pl k hU hV (congrArg (wordFine fine) hw) rfl
    (congrArg (wordCurrent (localExt R₀ period ι) cur) hw) rfl]
  have hdUV : List.Forall₂ (fun a b => C.fullDim f conj (some a) = C.fullDim f conj (some b))
      ((C.couponWords k).1.map C.lo) ((C.couponWords k).2.map C.lo) := by
    rw [hw]
    exact List.forall₂_refl _
  have heq : C.couponPhys f conj k fine embed (wordFine fine (C.couponWords k).2).length
      (wordFine fine (C.couponWords k).2).length = C.projPhys f conj k fine embed
        (wordFine fine (C.couponWords k).2).length := by
    ext z' z
    simp only [couponPhys, projPhys, ht]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [sum_listWordIdx_congr _ _ _ _ hdUV fun l =>
      wordEmbed fine embed (C.couponWords k).2 (listWordIdx (C.fullDim f conj) _ o) (List.ofFn z') *
        L.complexEmbedding (if listWordIdx (C.fullDim f conj) _ o = l then 1 else 0) *
        star (wordEmbed fine embed (C.couponWords k).1 l (List.ofFn z))]
    have hinj : ∀ i, (listWordIdx (C.fullDim f conj) ((C.couponWords k).2.map C.lo) o =
        listWordIdx (C.fullDim f conj) ((C.couponWords k).2.map C.lo) i) ↔ o = i :=
      fun i => ⟨listWordIdx_injective _ _, fun h => h ▸ rfl⟩
    simp only [hinj, apply_ite L.complexEmbedding, map_one, map_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hw]
  rw [heq]
  exact C.projPhys_mem R₀ ι period f conj codePl pl k hV

end EvenDatumCore

end SymPlGH.Record.Direct
