module

public import SymPlGH.Paper.Section15StepsBundlesBraidBlockIso
public import SymPlGH.Paper.Section15StepsBundlesBraidMovesRealisable
public import SymPlGH.Paper.Section15StepsBundlesPlaces

/-!
# Section 15.11, Lemma 15.59: the numbers of a place moved to the front

At a place `c = (𝔩, 𝔯)` of a list algebra `𝒩` the proof of Lemma 15.59 writes `𝒩 = 𝒪 ⊗ ℛ` with `𝒪` the two numbers of
`c`. This is a renumbering of the lists: a realisable unitary `β : 𝒪 ⊗ ℛ → 𝒩` that carries the product and the unit,
is natural for the passages of all wires through the lists, carries the labels at the two numbers of `𝒪` to the labels
at `𝔩` and `𝔯`, and so the place of `𝒪`, constant on `ℛ`, to the place `c` (`placeBraid_exists`). It is a product of
front swaps (the block braid of two single numbers, beside the remaining lists) and of their extensions by numbers in
front.

* `ListIso.comp'`, `ListPassNatural.comp`, `sufExt_listIso`, `preExt_listIso` and their naturality;
* `frontSwap`, `consExt`: the swap of the first two numbers, and a renumbering behind one further number;
* `moveFront_exists`: one number moved to the front;
* `placeBraid_exists`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (slotPoint)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {N : ℕ} {sA sB sC : Fin N → Bool}

/-- **Renumberings compose.** -/
theorem ListIso.comp' {β₁ : Matrix (F.Tup sB) (F.Tup sA) ℂ} {β₂ : Matrix (F.Tup sC) (F.Tup sB) ℂ}
    (h₂ : ListIso β₂) (h₁ : ListIso β₁) : ListIso (β₂ * β₁) where
  iso := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc β₂ᴴ, h₂.iso, Matrix.one_mul, h₁.iso]
  coiso := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc β₁, h₁.coiso, Matrix.one_mul, h₂.coiso]
  mul := by
    rw [Matrix.mul_assoc, h₁.mul, ← Matrix.mul_assoc, h₂.mul, Matrix.mul_assoc, ← mul_kronecker_mul]
  unit := by rw [← Matrix.mulVec_mulVec, h₁.unit, h₂.unit]

theorem ListPassNatural.comp {β₁ : Matrix (F.Tup sB) (F.Tup sA) ℂ} {β₂ : Matrix (F.Tup sC) (F.Tup sB) ℂ}
    (h₂ : ListPassNatural β₂) (h₁ : ListPassNatural β₁) : ListPassNatural (β₂ * β₁) :=
  fun P => (h₁ P).passComp (h₂ P)

theorem listIso_one : ListIso (1 : Matrix (F.Tup sA) (F.Tup sA) ℂ) where
  iso := by rw [conjTranspose_one, Matrix.mul_one]
  coiso := by rw [conjTranspose_one, Matrix.mul_one]
  mul := by rw [Matrix.one_mul, one_kronecker_one, Matrix.mul_one]
  unit := Matrix.one_mulVec _

theorem listPassNatural_one : ListPassNatural (1 : Matrix (F.Tup sA) (F.Tup sA) ℂ) :=
  fun _ => CommutesPass.passOne

variable {β : Matrix (F.Tup sB) (F.Tup sA) ℂ}

theorem sufExt_listIso (hβ : ListIso β) (hn : ListPassNatural β) {m : ℕ} (w : Fin m → Bool) :
    ListIso (sufExt F β w) :=
  ⟨sufExt_iso β w hβ.iso, sufExt_coiso β w hβ.coiso, sufExt_mul β w hβ.mul (hn _), sufExt_unit β w hβ.unit⟩

theorem sufExt_listPassNatural (hn : ListPassNatural β) {m : ℕ} (w : Fin m → Bool) :
    ListPassNatural (sufExt F β w) :=
  fun P => sufExt_pass β w P (hn P)

theorem preExt_listIso (hβ : ListIso β) (hn : ListPassNatural β) {m : ℕ} (z : Fin m → Bool) :
    ListIso (preExt F z β) :=
  ⟨preExt_iso z β hβ.iso, preExt_coiso z β hβ.coiso,
    preExt_mul z β hβ.iso hβ.coiso hβ.mul (fun r => hn (F.lineCarrier r)), preExt_unit z β hβ.unit⟩

theorem preExt_listPassNatural (hn : ListPassNatural β) {m : ℕ} (z : Fin m → Bool) :
    ListPassNatural (preExt F z β) :=
  fun P => preExt_pass z β P (hn P)

end Generic

section Swap

variable (F : CodeFamily Bool) {m : ℕ}

/-- **The swap of the first two numbers**: the block braid of the two single numbers, beside the remaining lists. -/
def frontSwap (a b : Bool) (w : Fin m → Bool) :
    Matrix (F.Tup (Fin.cons b (Fin.cons a w) : Fin (m + 2) → Bool))
      (F.Tup (Fin.cons a (Fin.cons b w) : Fin (m + 2) → Bool)) ℂ :=
  sufExt F (blockBraid F (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)) w

/-- **A renumbering behind one further number** `1 ⊗ β`. -/
def consExt (x : Bool) {n : ℕ} {sA sB : Fin n → Bool} (β : Matrix (F.Tup sB) (F.Tup sA) ℂ) :
    Matrix (F.Tup (Fin.cons x sB : Fin (n + 1) → Bool)) (F.Tup (Fin.cons x sA : Fin (n + 1) → Bool)) ℂ :=
  preExt F (fun _ : Fin 1 => x) β

theorem frontSwap_listIso (a b : Bool) (w : Fin m → Bool) : ListIso (frontSwap F a b w) :=
  sufExt_listIso (blockBraid_listIso F _ _) (blockBraid_listPassNatural F _ _) w

theorem frontSwap_listPassNatural (a b : Bool) (w : Fin m → Bool) : ListPassNatural (frontSwap F a b w) :=
  sufExt_listPassNatural (β := blockBraid F (fun _ : Fin 1 => a) (fun _ : Fin 1 => b))
    (blockBraid_listPassNatural F (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)) w

theorem consExt_listIso (x : Bool) {n : ℕ} {sA sB : Fin n → Bool} {β : Matrix (F.Tup sB) (F.Tup sA) ℂ}
    (hβ : ListIso β) (hn : ListPassNatural β) : ListIso (consExt F x β) :=
  preExt_listIso hβ hn _

theorem consExt_listPassNatural (x : Bool) {n : ℕ} {sA sB : Fin n → Bool} {β : Matrix (F.Tup sB) (F.Tup sA) ℂ}
    (hn : ListPassNatural β) : ListPassNatural (consExt F x β) :=
  preExt_listPassNatural (β := β) hn (fun _ : Fin 1 => x)

/-- The swap carries the label at the first number to the second number. -/
theorem frontSwap_slot0 (a b : Bool) (w : Fin m → Bool) (x : F.X a) :
    frontSwap F a b w *ᵥ slotPoint F (Fin.cons a (Fin.cons b w) : Fin (m + 2) → Bool) 0 x =
      slotPoint F (Fin.cons b (Fin.cons a w) : Fin (m + 2) → Bool) (0 : Fin (m + 1)).succ x := by
  have h1 := sufExt_appendedConst (blockBraid F (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)) w
    (slotPoint F (CodeFamily.appendSort (fun _ : Fin 1 => b) (fun _ : Fin 1 => a)) 0 x)
  have h2 := blockBraid_appendedConst F (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)
    (slotPoint F (fun _ : Fin 1 => a) 0 x)
  have e : slotPoint F (CodeFamily.appendSort (fun _ : Fin 1 => b) (fun _ : Fin 1 => a)) 0 x =
      F.appendedConst (fun _ : Fin 1 => b) (fun _ : Fin 1 => a) (slotPoint F (fun _ : Fin 1 => a) 0 x) := rfl
  rw [e, h2] at h1
  exact h1

/-- The swap carries the label at the second number to the first number. -/
theorem frontSwap_slot1 (a b : Bool) (w : Fin m → Bool) (y : F.X b) :
    frontSwap F a b w *ᵥ slotPoint F (Fin.cons a (Fin.cons b w) : Fin (m + 2) → Bool) (0 : Fin (m + 1)).succ y =
      slotPoint F (Fin.cons b (Fin.cons a w) : Fin (m + 2) → Bool) 0 y := by
  have h1 := sufExt_appendedConst (blockBraid F (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)) w
    (fun Z => slotPoint F (fun _ : Fin 1 => b) 0 y (F.tupSplit (fun _ : Fin 1 => b) (fun _ : Fin 1 => a) Z).2)
  have h2 := blockBraid_prependedConst F (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)
    (slotPoint F (fun _ : Fin 1 => b) 0 y)
  rw [h2] at h1
  exact h1

/-- The swap fixes the labels at the remaining numbers. -/
theorem frontSwap_slotTail (a b : Bool) (w : Fin m → Bool) (j : Fin m) (y : F.X (w j)) :
    frontSwap F a b w *ᵥ slotPoint F (Fin.cons a (Fin.cons b w) : Fin (m + 2) → Bool) j.succ.succ y =
      slotPoint F (Fin.cons b (Fin.cons a w) : Fin (m + 2) → Bool) j.succ.succ y :=
  sufExt_tail (blockBraid F (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)) w
    (blockBraid_listIso F _ _).unit (slotPoint F w j y)

/-- The extension fixes the label at the further number. -/
theorem consExt_slot0 (x : Bool) {n : ℕ} {sA sB : Fin n → Bool} {β : Matrix (F.Tup sB) (F.Tup sA) ℂ}
    (hβ : ListIso β) (y : F.X x) :
    consExt F x β *ᵥ slotPoint F (Fin.cons x sA : Fin (n + 1) → Bool) 0 y =
      slotPoint F (Fin.cons x sB : Fin (n + 1) → Bool) 0 y :=
  preExt_head (fun _ : Fin 1 => x) β hβ.unit (slotPoint F (fun _ : Fin 1 => x) 0 y)

/-- The extension renumbers the labels at the renumbered numbers. -/
theorem consExt_slotSucc (x : Bool) {n : ℕ} {sA sB : Fin n → Bool} (β : Matrix (F.Tup sB) (F.Tup sA) ℂ)
    (i : Fin n) (y : F.X (sA i)) (j : Fin n) (y' : F.X (sB j))
    (h : β *ᵥ slotPoint F sA i y = slotPoint F sB j y') :
    consExt F x β *ᵥ slotPoint F (Fin.cons x sA : Fin (n + 1) → Bool) i.succ y =
      slotPoint F (Fin.cons x sB : Fin (n + 1) → Bool) j.succ y' := by
  have h1 := preExt_tail (fun _ : Fin 1 => x) β (slotPoint F sA i y)
  rw [h] at h1
  exact h1

end Swap

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

include xfer conj keep positive

theorem frontSwap_realisable {m : ℕ} (a b : Bool) (w : Fin m → Bool) :
    ((shoreKindCharts M).listChart (Fin.cons a (Fin.cons b w) : Fin (m + 2) → Bool)).Realisable
      ((shoreKindCharts M).listChart (Fin.cons b (Fin.cons a w) : Fin (m + 2) → Bool))
      (frontSwap (shoreFamily M) a b w) :=
  sufExt_realisable M xfer positive w (blockBraid_realisable M xfer conj keep (fun _ : Fin 1 => a) (fun _ : Fin 1 => b))

omit conj keep in
theorem consExt_realisable (x : Bool) {n : ℕ} {sA sB : Fin n → Bool}
    {β : Matrix ((shoreFamily M).Tup sB) ((shoreFamily M).Tup sA) ℂ}
    (hβ : ((shoreKindCharts M).listChart sA).Realisable ((shoreKindCharts M).listChart sB) β) :
    ((shoreKindCharts M).listChart (Fin.cons x sA : Fin (n + 1) → Bool)).Realisable
      ((shoreKindCharts M).listChart (Fin.cons x sB : Fin (n + 1) → Bool)) (consExt (shoreFamily M) x β) :=
  preExt_realisable M xfer positive (fun _ : Fin 1 => x) hβ

/-- **One number moved to the front**: a realisable renumbering from the lists with the number `j` of `w` first to
the lists `w`, carrying the label at the first number to the label at `j`. -/
theorem moveFront_exists : ∀ {m : ℕ} (w : Fin (m + 1) → Bool) (j : Fin (m + 1)) (x : Bool), w j = x →
    ∃ (rest : Fin m → Bool) (β : Matrix ((shoreFamily M).Tup w)
      ((shoreFamily M).Tup (Fin.cons x rest : Fin (m + 1) → Bool)) ℂ),
      ListIso β ∧ ListPassNatural β ∧
      ((shoreKindCharts M).listChart (Fin.cons x rest : Fin (m + 1) → Bool)).Realisable
        ((shoreKindCharts M).listChart w) β ∧
      ∀ (y : (shoreFamily M).X x) (y' : (shoreFamily M).X (w j)), HEq y y' →
        β *ᵥ slotPoint (shoreFamily M) (Fin.cons x rest : Fin (m + 1) → Bool) 0 y =
          slotPoint (shoreFamily M) w j y'
  | m, w, j, x, hx => by
    obtain ⟨x0, w', rfl⟩ : ∃ x0 w', w = (Fin.cons x0 w' : Fin (m + 1) → Bool) :=
      ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    refine Fin.cases ?_ (fun j' => ?_) j hx
    · intro h0
      have e : x0 = x := h0
      subst e
      refine ⟨w', 1, listIso_one, listPassNatural_one, listChart_wire (M := M) xfer positive _, ?_⟩
      intro y y' hy
      rw [Matrix.one_mulVec, eq_of_heq hy]
    · intro hj
      cases m with
      | zero => exact j'.elim0
      | succ m =>
        obtain ⟨rest', β', h1, h2, h3, h4⟩ := moveFront_exists w' j' x hj
        refine ⟨Fin.cons x0 rest', consExt (shoreFamily M) x0 β' * frontSwap (shoreFamily M) x x0 rest',
          (consExt_listIso _ x0 h1 h2).comp' (frontSwap_listIso _ x x0 rest'),
          ListPassNatural.comp (consExt_listPassNatural _ x0 h2) (frontSwap_listPassNatural _ x x0 rest'),
          (frontSwap_realisable M xfer conj keep positive x x0 rest').comp
            (consExt_realisable M xfer positive x0 h3), ?_⟩
        intro y y' hy
        rw [← Matrix.mulVec_mulVec, frontSwap_slot0]
        exact consExt_slotSucc (shoreFamily M) x0 β' 0 y j' y' (h4 y y' hy)


/-- **The two numbers of a place moved to the front**, the number of rows first: a realisable renumbering from the
lists `(row, column) ⊗ ℛ` to the lists `sort`, carrying the labels at the first two numbers to those at `𝔩` and `𝔯`. -/
theorem placeFront_exists : ∀ {k : ℕ} (sort : Fin (k + 2) → Bool) (l r : Fin (k + 2)), sort l = false →
    sort r = true →
    ∃ (rest : Fin k → Bool) (β : Matrix ((shoreFamily M).Tup sort)
      ((shoreFamily M).Tup (Fin.cons false (Fin.cons true rest) : Fin (k + 2) → Bool)) ℂ),
      ListIso β ∧ ListPassNatural β ∧
      ((shoreKindCharts M).listChart (Fin.cons false (Fin.cons true rest) : Fin (k + 2) → Bool)).Realisable
        ((shoreKindCharts M).listChart sort) β ∧
      (∀ (a : (shoreFamily M).X false) (a' : (shoreFamily M).X (sort l)), HEq a a' →
        β *ᵥ slotPoint (shoreFamily M) (Fin.cons false (Fin.cons true rest) : Fin (k + 2) → Bool) 0 a =
          slotPoint (shoreFamily M) sort l a') ∧
      (∀ (b : (shoreFamily M).X true) (b' : (shoreFamily M).X (sort r)), HEq b b' →
        β *ᵥ slotPoint (shoreFamily M) (Fin.cons false (Fin.cons true rest) : Fin (k + 2) → Bool)
          (0 : Fin (k + 1)).succ b = slotPoint (shoreFamily M) sort r b')
  | k, sort, l, r, hl, hr => by
    obtain ⟨x0, s', rfl⟩ : ∃ x0 s', sort = (Fin.cons x0 s' : Fin (k + 2) → Bool) :=
      ⟨sort 0, Fin.tail sort, (Fin.cons_self_tail sort).symm⟩
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · exact absurd (hl.symm.trans hr) (by decide)
    · have e : x0 = false := hl
      subst e
      obtain ⟨rest', β', h1, h2, h3, h4⟩ := moveFront_exists M xfer conj keep positive s' r' true hr
      refine ⟨rest', consExt (shoreFamily M) false β', consExt_listIso _ false h1 h2,
        consExt_listPassNatural _ false h2, consExt_realisable M xfer positive false h3, ?_, ?_⟩
      · intro a a' ha
        rw [consExt_slot0 _ false h1, eq_of_heq ha]
      · intro b b' hb
        exact consExt_slotSucc (shoreFamily M) false β' 0 b r' b' (h4 b b' hb)
    · have e : x0 = true := hr
      subst e
      obtain ⟨rest', β', h1, h2, h3, h4⟩ := moveFront_exists M xfer conj keep positive s' l' false hl
      refine ⟨rest', consExt (shoreFamily M) true β' * frontSwap (shoreFamily M) false true rest',
        (consExt_listIso _ true h1 h2).comp' (frontSwap_listIso _ false true rest'),
        ListPassNatural.comp (consExt_listPassNatural _ true h2) (frontSwap_listPassNatural _ false true rest'),
        (frontSwap_realisable M xfer conj keep positive false true rest').comp
          (consExt_realisable M xfer positive true h3), ?_, ?_⟩
      · intro a a' ha
        rw [← Matrix.mulVec_mulVec, frontSwap_slot0]
        exact consExt_slotSucc (shoreFamily M) true β' 0 a l' a' (h4 a a' ha)
      · intro b b' hb
        rw [← Matrix.mulVec_mulVec, frontSwap_slot1, consExt_slot0 _ true h1, eq_of_heq hb]
    · cases k with
      | zero =>
        have e1 : l' = r' := Fin.ext (by have := l'.isLt; have := r'.isLt; omega)
        subst e1
        exact absurd (hl.symm.trans hr) (by decide)
      | succ k =>
        obtain ⟨rest', β', h1, h2, h3, h4, h5⟩ := placeFront_exists s' l' r' hl hr
        have hf1 := frontSwap_listIso (shoreFamily M) true x0 rest'
        have hf2 := frontSwap_listIso (shoreFamily M) false x0 (Fin.cons true rest')
        refine ⟨Fin.cons x0 rest', consExt (shoreFamily M) x0 β' * (frontSwap (shoreFamily M) false x0
            (Fin.cons true rest') * consExt (shoreFamily M) false (frontSwap (shoreFamily M) true x0 rest')),
          (consExt_listIso _ x0 h1 h2).comp' (hf2.comp' (consExt_listIso _ false hf1
            (frontSwap_listPassNatural _ true x0 rest'))),
          ListPassNatural.comp (consExt_listPassNatural _ x0 h2) (ListPassNatural.comp
            (frontSwap_listPassNatural _ false x0 (Fin.cons true rest'))
            (consExt_listPassNatural _ false (frontSwap_listPassNatural _ true x0 rest'))),
          ((consExt_realisable M xfer positive false (frontSwap_realisable M xfer conj keep positive true x0 rest')).comp
            (frontSwap_realisable M xfer conj keep positive false x0 (Fin.cons true rest'))).comp
            (consExt_realisable M xfer positive x0 h3), ?_, ?_⟩
        · intro a a' ha
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, consExt_slot0 _ false hf1, frontSwap_slot0]
          exact consExt_slotSucc (shoreFamily M) x0 β' 0 a l' a' (h4 a a' ha)
        · intro b b' hb
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            consExt_slotSucc (shoreFamily M) false (frontSwap (shoreFamily M) true x0 rest') 0 b
              (0 : Fin (k + 1)).succ b (frontSwap_slot0 (shoreFamily M) true x0 rest' b),
            frontSwap_slotTail (shoreFamily M) false x0 (Fin.cons true rest') 0 b]
          exact consExt_slotSucc (shoreFamily M) x0 β' (0 : Fin (k + 1)).succ b r' b' (h5 b b' hb)


/-- **The numbers of a place moved to the front** (proof of Lemma 15.59, `𝒩 = 𝒪 ⊗ ℛ` with `𝒪` the two numbers of the
place `c = (𝔩, 𝔯)`): a realisable renumbering `β : 𝒪 ⊗ ℛ → 𝒩`, with realisable inverse, natural for the passages
of all wires through the lists, carrying the labels at the two numbers of `𝒪` to those at `𝔩` and `𝔯`, and the place
of `𝒪`, constant on `ℛ` (itself a place), to the place `c`. -/
theorem placeBraid_exists {k : ℕ} (sort : Fin (k + 2) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    ∃ (l r : Fin (k + 2)) (_ : sort l = false) (_ : sort r = true) (rest : Fin k → Bool)
      (β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ)
      (p0 : (shoreFamily M).Tup bundleSort → ℂ),
      IsPlace M bundleSort p0 ∧
      IsPlace M (CodeFamily.appendSort rest bundleSort) ((shoreFamily M).appendedConst rest bundleSort p0) ∧
      ListIso β ∧ ListPassNatural β ∧
      ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
        ((shoreKindCharts M).listChart sort) β ∧
      ((shoreKindCharts M).listChart sort).Realisable
        ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ ∧
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort p0 = pc ∧
      (∀ (a : (shoreFamily M).X false) (a' : (shoreFamily M).X (sort l)), HEq a a' →
        β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 0 a) =
          slotPoint (shoreFamily M) sort l a') ∧
      (∀ (b : (shoreFamily M).X true) (b' : (shoreFamily M).X (sort r)), HEq b b' →
        β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 1 b) =
          slotPoint (shoreFamily M) sort r b') := by
  obtain ⟨l, r, hl0, hr0, a, b, ha, hb, rfl⟩ := hpc
  obtain ⟨rest, β0, h1, h2, h3, h4, h5⟩ := placeFront_exists M xfer conj keep positive sort l r hl0 hr0
  let β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ := β0
  have h1' : ListIso β := h1
  have h2' : ListPassNatural β := h2
  have h3' : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
      ((shoreKindCharts M).listChart sort) β := h3
  let a0 : (shoreFamily M).X false := cast (congrArg (shoreFamily M).X hl0) a
  let b0 : (shoreFamily M).X true := cast (congrArg (shoreFamily M).X hr0) b
  have ha0 : HEq a0 a := cast_heq _ _
  have hb0 : HEq b0 b := cast_heq _ _
  have sA : ∀ (a₁ : (shoreFamily M).X false) (a' : (shoreFamily M).X (sort l)), HEq a₁ a' →
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 0 a₁) =
        slotPoint (shoreFamily M) sort l a' := fun a₁ a' h => h4 a₁ a' h
  have sB : ∀ (b₁ : (shoreFamily M).X true) (b' : (shoreFamily M).X (sort r)), HEq b₁ b' →
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 1 b₁) =
        slotPoint (shoreFamily M) sort r b' := fun b₁ b' h => h5 b₁ b' h
  refine ⟨l, r, hl0, hr0, rest, β, place (shoreFamily M) bundleSort 0 1 a0 b0,
    ⟨0, 1, rfl, rfl, a0, b0, ha0.trans ha, hb0.trans hb, rfl⟩,
    ⟨0, 1, rfl, rfl, a0, b0, ha0.trans ha, hb0.trans hb, ?_⟩, h1', h2', h3', h3'.adjoint C conj keep, ?_, sA, sB⟩
  · funext Z
    have h01 : (0 : Fin (k + 2)) < 1 := by rw [Fin.lt_def]; simp
    simp only [CodeFamily.appendedConst]
    rw [place_apply (shoreFamily M) bundleSort (l := 0) (r := 1) (by decide) a0 b0,
      place_apply (shoreFamily M) (CodeFamily.appendSort rest bundleSort) (l := 0) (r := 1) h01 a0 b0]
    rfl
  · show β *ᵥ (shoreFamily M).appendedConst rest bundleSort ((shoreFamily M).frameProd bundleSort
        (slotPoint (shoreFamily M) bundleSort 0 a0) (slotPoint (shoreFamily M) bundleSort 1 b0)) =
      (shoreFamily M).frameProd sort (slotPoint (shoreFamily M) sort l a) (slotPoint (shoreFamily M) sort r b)
    rw [← frameProd_appendedConst, brd_listIso_frameProd h1', sA a0 a ha0, sB b0 b hb0]

end Shore

end SymPlGH.Paper.Section15Steps
