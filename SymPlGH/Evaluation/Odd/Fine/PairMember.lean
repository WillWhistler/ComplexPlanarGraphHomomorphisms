module

public import SymPlGH.Evaluation.Odd.Fine.PairReflect

/-!
# The full member of a map read at the last two slots (Lemma 15.17 of the base change)

Lemma 15.17, Lemma 15.16 (the laws of the full-power passage, proved on full matrices).

* `lastPairOpen sort f`: **the opening `F_B(f) = 1_B ⊗ f`** of a matrix `f` of the last two slots by the slots
  before them; every matrix opened by those slots with `f` is it (`PairOpened.eq_lastPairOpen`), so the opening takes
  products, adjoints, the identity and the two tensor rules of the last two slots to those of the whole frame
  (`lastPairOpen_mul`, …).
* `fullMember B φ`: **the full member of a map of opened words**, the opening of its reading at the last two slots
  (`pairRead`). For a map actual over the members opened by the slots before the last two it is a regular member of
  the bank, opened by those slots, whose compression is the transport of the map (`fullMember_spec`). With at least as
  many points of every code as slots of its sort, the last two slots of different sorts and a unitary corner, the
  reading is unique, and the full member is a functor on the actual maps: composites, the identity, adjoints and the
  whiskerings go to products, the identity, adjoints and the right and left tensor rules (`fullMember_comp`, …). So an
  equation between actual maps of opened words holds between their full members on all tuples.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

section Open

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Ya Yb Yc : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] [Fintype Yc] [DecidableEq Yc]

/-- **The opening of a matrix of the last two slots by the slots before them** (Lemma 15.17 of the base change:
`F_B(f) = 1_B ⊗ f`): diagonal in the point of every slot before the last two. -/
def lastPairOpen : {n : ℕ} → (sort : Fin (n + 2) → σ) →
    Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ → Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ
  | 0, _, f => f
  | n + 1, sort, f => Matrix.of fun p q =>
      if p.1 0 = q.1 0 then lastPairOpen (n := n) (slotTail sort) f (Fin.tail p.1, p.2) (Fin.tail q.1, q.2) else 0

/-- **The opening is opened by the slots before the last two.** -/
theorem pairOpened_lastPairOpen : ∀ {n : ℕ} (sort : Fin (n + 2) → σ)
    (f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ), PairOpened sort (lastPairOpen sort f) f
  | 0, _, _ => rfl
  | n + 1, sort, f => ⟨lastPairOpen (n := n) (slotTail sort) f, fun x ρ y x' ρ' y' => by
      simp only [lastPairOpen, Matrix.of_apply, Fin.cons_zero, Fin.tail_cons],
    pairOpened_lastPairOpen (n := n) (slotTail sort) f⟩

/-- **A matrix opened by the slots before the last two is the opening of its matrix of the last two slots.** -/
theorem PairOpened.eq_lastPairOpen {n : ℕ} {sort : Fin (n + 2) → σ} {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ} (h : PairOpened sort M f) :
    M = lastPairOpen sort f :=
  h.eq_of_same_tail (pairOpened_lastPairOpen sort f)

variable {n : ℕ} (sort : Fin (n + 2) → σ)

/-- Opening at the last pair of slots is multiplicative. -/
theorem lastPairOpen_mul (f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ)
    (g : Matrix (F.Tup (lastTwo sort) × Yc) (F.Tup (lastTwo sort) × Yb) ℂ) :
    lastPairOpen sort (g * f) = lastPairOpen sort g * lastPairOpen sort f :=
  ((pairOpened_lastPairOpen sort f).mul (pairOpened_lastPairOpen sort g)).eq_lastPairOpen.symm

/-- Opening the last pair commutes with conjugate transpose. -/
theorem lastPairOpen_conjTranspose (f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ) :
    lastPairOpen sort fᴴ = (lastPairOpen sort f)ᴴ :=
  (pairOpened_lastPairOpen sort f).adjoint.eq_lastPairOpen.symm

/-- Opening the last pair commutes with right tensoring by `W`. -/
theorem lastPairOpen_rtensor (W : Type) [Fintype W] [DecidableEq W]
    (f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ) :
    lastPairOpen sort (rtensorMat f W) = rtensorMat (lastPairOpen sort f) W :=
  ((pairOpened_lastPairOpen sort f).rtensor W).eq_lastPairOpen.symm

/-- Opening the last pair commutes with left tensoring by the frame passage of `P`. -/
theorem lastPairOpen_ltensor {Z : Type} [Fintype Z] [DecidableEq Z] (P : F.Carrier Z)
    (f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ) :
    lastPairOpen sort (ltensorMat (F.framePassage P (lastTwo sort)) f) =
      ltensorMat (F.framePassage P sort) (lastPairOpen sort f) :=
  ((pairOpened_lastPairOpen sort f).ltensor P).eq_lastPairOpen.symm

end Open

section Member

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

/-- **The full member of a map of opened words** (Lemma 15.17 of the base change): the opening by the slots before
the last two of its reading at the last two slots. -/
def fullMember (B : FrameBank (sort := sort) (Y := Y) P) {u v : Word L}
    (φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v) :
    Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ :=
  lastPairOpen sort (pairRead R hV hp P pass B φ)

variable {R hV hp P pass} {B : FrameBank (sort := sort) (Y := Y) P}

/-- **The full member of an actual map is a regular member of the bank, opened by the slots before the last two,
whose compression is the transport of the map.** -/
theorem fullMember_spec {u v : Word L} {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (pairOpenedAct R hV hp P pass B).actual) :
    fullMember R hV hp P pass B φ ∈ B.mem u v ∧ FrameBank.Regular (R := R) (fullMember R hV hp P pass B φ) ∧
      ∃ hb : OpenedCarrierData.IsBimMat (wordData R hV hp P pass u) (wordData R hV hp P pass v)
          (FrameBank.cmp (R := R) (fullMember R hV hp P pass B φ)),
        wordTransport R hV hp P pass φ.hom = OpenedCarrierData.cmpHom _ hb := by
  obtain ⟨M, hM, hf, rM, g, hb, hgM, e⟩ := pairReads_pairRead hφ
  have hMe : M = fullMember R hV hp P pass B φ := hf.eq_lastPairOpen
  subst hMe hgM
  exact ⟨hM, rM, hb, e⟩

/-- The full member of a word map is opened at the last pair by its pair reading. -/
theorem pairOpened_fullMember {u v : Word L} (φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v) :
    PairOpened sort (fullMember R hV hp P pass B φ) (pairRead R hV hp P pass B φ) :=
  pairOpened_lastPairOpen sort _

section Laws

variable (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : lastTwo sort 0 ≠ lastTwo sort 1)
  (h_vv : V * Vᴴ = 1)

include hcard hA h_vv

/-- **The full member is a functor on the actual maps** (Lemma 15.17 of the base change): it takes composites to
products. -/
theorem fullMember_comp {u v w : Word L} {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    {ψ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ v w}
    (hφ : φ ∈ (pairOpenedAct R hV hp P pass B).actual) (hψ : ψ ∈ (pairOpenedAct R hV hp P pass B).actual) :
    fullMember R hV hp P pass B (φ ≫ ψ) = fullMember R hV hp P pass B ψ * fullMember R hV hp P pass B φ := by
  rw [fullMember, pairRead_comp hcard hA h_vv hφ hψ, lastPairOpen_mul]
  rfl

/-- **The full member takes adjoints to adjoints.** -/
theorem fullMember_adjoint {u v : Word L} {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (pairOpenedAct R hV hp P pass B).actual) :
    fullMember R hV hp P pass B ((ReadWords.dagger (letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint φ) =
      (fullMember R hV hp P pass B φ)ᴴ := by
  rw [fullMember, pairRead_adjoint hcard hA h_vv hφ, lastPairOpen_conjTranspose]
  rfl

/-- **The full member takes the right whiskering to the right tensor rule.** -/
theorem fullMember_whiskerRight {u v : Word L} {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (pairOpenedAct R hV hp P pass B).actual) (w : Word L) :
    fullMember R hV hp P pass B
        (@MonoidalCategoryStruct.whiskerRight (ReadWords.Words (letterRead R hV hp P pass)) _ _ u v φ w) =
      rtensorMat (fullMember R hV hp P pass B φ) (wordTy Y w) := by
  rw [fullMember, pairRead_whiskerRight hcard hA h_vv hφ]
  exact lastPairOpen_rtensor sort (wordTy Y w) (pairRead R hV hp P pass B φ)

/-- **The full member takes the left whiskering to the left tensor rule** through the passage of the whole frame. -/
theorem fullMember_whiskerLeft {u v : Word L} {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (pairOpenedAct R hV hp P pass B).actual) (w : Word L) :
    fullMember R hV hp P pass B
        (@MonoidalCategoryStruct.whiskerLeft (ReadWords.Words (letterRead R hV hp P pass)) _ _ w u v φ) =
      ltensorMat (F.framePassage (wordCar P w) sort) (fullMember R hV hp P pass B φ) := by
  rw [fullMember, pairRead_whiskerLeft hcard hA h_vv hφ]
  exact lastPairOpen_ltensor sort (wordCar P w) (pairRead R hV hp P pass B φ)

end Laws

end Member

end SymPlGH.Evaluation.Odd.Fine
