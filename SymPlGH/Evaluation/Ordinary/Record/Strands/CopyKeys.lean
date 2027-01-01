module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedChain

/-!
# The copy from letters read off by keys

See Lemma 17.27. The value of a copy at strand coordinates is the product of its row, column and cup
letters at positions of the strand lists (`copyVal_eq_posVal`), and the condition and the positions determine the
lists (`copyPos_det`). A nonzero entry of its program is a nonzero value of its letters (`copyMoves_posVal_ne`). With
letters read off by keys, the form of the copy atom and its output and input conditions follow (`copy_lform_of_keys`,
`copy_out_of_keys`, `copy_kill_of_keys`), and its block vanishes off the law when its nonzero entries step the labels
by the tags (`copy_hlaw_of_steps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## Condition and positions -/

section Positions

variable {G : Type} [Monoid G] {n sd : ℕ} [NeZero n] [NeZero sd] (crd : G × Fin n ↪ Fin sd)

/-- **The condition of a copy at strand coordinates**: the copy is admissible at `g`, the strands of the first output
sit at `g.2.1`, those of the second at `g.2.2` and those of the input at `g.1`. -/
def CopyCond (g : G × G × G) (ys xs : List (Fin sd)) : Prop :=
  g.1 = g.2.2 * g.2.1 ∧
    ys = [crd (g.2.1, crdAt crd ys 0), crd (g.2.1, crdAt crd ys 1), crd (g.2.2, crdAt crd ys 2),
      crd (g.2.2, crdAt crd ys 3)] ∧
    xs = [crd (g.1, crdAt crd xs 0), crd (g.1, crdAt crd xs 1)]

/-- **The positions of the letters of a copy**: the row letter from the input to the first output, the column letter
from the input to the second output, and the cup letter joining the column of the first output with the row of the
second. -/
def copyPos : Fin 3 → List (Fin sd) → List (Fin sd) → Fin n × Fin n :=
  ![fun ys xs => (crdAt crd ys 0, crdAt crd xs 0), fun ys xs => (crdAt crd ys 3, crdAt crd xs 1),
    fun ys _ => (crdAt crd ys 2, crdAt crd ys 1)]

variable [DecidableEq G] {K : Type} [Field K]

/-- The value of a copy is the value of its letters at their positions. -/
theorem copyVal_eq_posVal (g : G × G × G) (M : Fin 3 → Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd)) :
    copyVal crd g (M 0) (M 1) (M 2) ys xs = posVal (CopyCond crd g) (copyPos crd) M ys xs := by
  unfold copyVal posVal CopyCond
  split_ifs <;> simp [Fin.prod_univ_three, copyPos]

omit [DecidableEq G] in
/-- The condition and the positions of a copy determine the strand lists. -/
theorem copyPos_det (g : G × G × G) (ys xs ys' xs' : List (Fin sd)) (h : CopyCond crd g ys xs)
    (h' : CopyCond crd g ys' xs') (hp : ∀ j, copyPos crd j ys xs = copyPos crd j ys' xs') :
    ys = ys' ∧ xs = xs' := by
  obtain ⟨-, hy, hx⟩ := h
  obtain ⟨-, hy', hx'⟩ := h'
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  simp only [copyPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Prod.mk.injEq] at h0 h1 h2
  constructor
  · rw [hy, hy', h0.1, h2.2, h2.1, h1.1]
  · rw [hx, hx', h0.2, h1.2]

end Positions

/-! ## Nonzero entries of the program -/

section Kernels

variable {K : Type} [Field K] {sd : ℕ} [NeZero sd] {G : Type} [_root_.Group G] [DecidableEq G] {n : ℕ} [NeZero n]
  (crd : G × Fin n ↪ Fin sd) (par : Fin sd → ZMod 2)

/-- **A nonzero entry of the copy program**: the input word has two strands and the output four, followed by the
same further strands, with nonzero entries of the three letters. -/
theorem kern_copy_shape_rest (A B C : Matrix (Fin sd) (Fin sd) K) (x y : List (Fin sd))
    (hk : kern par [.mat 0 A, .mat 1 B, .cup 1 C] y x ≠ 0) :
    ∃ y₀ y₁ y₂ y₃ x₀ x₁ rest, y = y₀ :: y₁ :: y₂ :: y₃ :: rest ∧ x = x₀ :: x₁ :: rest ∧ A y₀ x₀ ≠ 0 ∧
      B y₃ x₁ ≠ 0 ∧ C y₂ y₁ ≠ 0 := by
  have hS := suppIn_cup par (suppIn_mat par (suppIn_mat par (suppIn_delta (K := K) x) 0 A) 1 B) 1 C
  obtain ⟨hlen, hC, h1, u, hB, h0, v, hA, hx⟩ := hS y hk
  rcases y with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, rest⟩⟩⟩⟩ <;> simp [eraseTwo] at hlen h1 h0
  simp [eraseTwo, at'] at hC hB hA hx
  exact ⟨y₀, y₁, y₂, y₃, v, u, rest, rfl, hx.symm, hA, hB, hC⟩

/-- **A nonzero entry of the program of a copy** is a nonzero value of its letters at their positions, when one of
its words has its length. -/
theorem copyMoves_posVal_ne (g g₁ g₂ : G) (M : Fin 3 → Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd))
    (hk : kern par (copyMoves crd g g₁ g₂ (M 0) (M 1) (M 2)) ys xs ≠ 0) (hlen : ys.length = 4 ∨ xs.length = 2) :
    posVal (CopyCond crd (g, g₁, g₂)) (copyPos crd) M ys xs ≠ 0 := by
  unfold copyMoves CopyOK at hk
  split_ifs at hk with hok
  · obtain ⟨y₀, y₁, y₂, y₃, x₀, x₁, rest, rfl, rfl, hA, hB, hC⟩ := kern_copy_shape_rest par _ _ _ _ _ hk
    have hrest : rest = [] := by
      rcases hlen with h | h <;> simpa using h
    subst hrest
    obtain ⟨j₀, i₀, rfl, rfl, hRm⟩ := exists_of_gradedL_moveL_ne crd hA
    obtain ⟨j₃, i₁, rfl, rfl, hCm⟩ := exists_of_gradedL_moveL_ne crd hB
    obtain ⟨j₂, j₁, rfl, rfl, hUm⟩ := exists_of_gradedL_moveL_ne crd hC
    refine posVal_ne_zero_iff.2 ⟨by simp [CopyCond, crdAt, crdIdx_crd, hok], fun j => ?_⟩
    fin_cases j
    · simpa [copyPos, crdAt, crdIdx_crd] using hRm
    · simpa [copyPos, crdAt, crdIdx_crd] using hCm
    · simpa [copyPos, crdAt, crdIdx_crd] using hUm
  · exfalso
    obtain ⟨_, _, _, _, _, _, _, _, _, hA, _, _⟩ := kern_copy_shape_rest par _ _ _ _ _ hk
    exact hA rfl

end Kernels

/-! ## The copy -/

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}
  {σ' : Fin T.letters → ι} {κ : Lp.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

omit [Fintype G] [Fintype J₀] [DecidableEq J₀] in
/-- **A nonzero entry of the program of a copy at a label** is a nonzero value of its letters at the
configuration and the label, when one of its words has its length. -/
theorem copy_posVal_of_kern [NeZero n] {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (ys xs : List (Fin sd))
    (hk : κ (kern par (roleProgAt ρ (xTrs tagTr lineR trXL l) crd (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt
        plainML l)
      (.copy) t refs) ys xs) ≠ 0) (hlen : ys.length = 4 ∨ xs.length = 2) :
    posVal (CopyCond crd (cfgTr tagTr t refs)) (copyPos crd)
      (fun j => frCfg frL t refs (![Slot.copyR, Slot.copyC, Slot.copyU] j) l) ys xs ≠ 0 := by
  have hk' := (map_ne_zero κ).1 hk
  unfold roleProgAt at hk'
  rw [progMoves_copy] at hk'
  exact copyMoves_posVal_ne crd par _ _ _ (fun j => frCfg frL t refs (![Slot.copyR, Slot.copyC, Slot.copyU] j) l) ys xs
    hk' hlen

/-- **The form of a copy from letters read off by keys** (Lemma 17.27). -/
theorem copy_lform_of_keys [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ}
    (refs : TagRefs) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.copy)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.copy))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (CopyCond crd (tagTr v, tagTr v₁, tagTr v₂))
      (copyPos crd) (fun j => frL (![Slot.copyR, Slot.copyC, Slot.copyU] j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hBc : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.copy)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.copy))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.copy)), refs) p = some q →
      tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.copy)), refs) t p =
        Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.copy)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.copy))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.copy)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (hlaw : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.copy)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.copy))))),
      EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.copy)), refs) p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.copy)), refs) t p o i = 0) :
    LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.copy)), refs) (kt := kt) Fr legs idx Ψ :=
  lform_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr tup hB htotL legs idx Ψ
    (fun v v₁ v₂ _ => CopyCond crd (tagTr v, tagTr v₁, tagTr v₂)) (copyPos crd)
    (fun v v₁ v₂ l j => frL (![Slot.copyR, Slot.copyC, Slot.copyU] j) v v₁ v₂ l)
    (fun t l o i => (copy_atomMatAt_tup ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj t refs l Fr
      tup o i).trans
        (copyVal_eq_posVal crd _ (fun j => frCfg frL t refs (![Slot.copyR, Slot.copyC, Slot.copyU] j) l) _ _))
    Bc hread hBc hfit hlaw

omit [Fintype G] in
/-- **The output condition of a copy from letters read off by keys.** -/
theorem copy_out_of_keys [NeZero n] {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.copy)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.copy))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (CopyCond crd (tagTr v, tagTr v₁, tagTr v₂))
      (copyPos crd) (fun j => frL (![Slot.copyR, Slot.copyC, Slot.copyU] j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.copy)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.copy))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.copy)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LOutTwo ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.copy) (kt := kt) refs Fr
      (ρ.letter .even) (ρ.letter .even) (cfgTrAt tagTr 1 refs) (cfgTrAt tagTr 2 refs) :=
  lout_two_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.copy) refs Fr tup hsp
    (ρ.letter .even) (ρ.letter .even) (cfgTrAt tagTr 1 refs) (cfgTrAt tagTr 2 refs) (copy_output ρ _ rfl)
    (by rw [sOf_even]; norm_num) (by rw [sOf_even]; norm_num)
    (fun v v₁ v₂ _ => CopyCond crd (tagTr v, tagTr v₁, tagTr v₂)) (copyPos crd)
    (fun v v₁ v₂ l j => frL (![Slot.copyR, Slot.copyC, Slot.copyU] j) v v₁ v₂ l)
    Bc
    (fun v v₁ v₂ l => (hread v v₁ v₂ l).ex)
    (fun t l _ _ xs hk => copy_posVal_of_kern ρ tagTr lineR trXL crd frL frRL frSh plainML par t refs l _ xs
      hk (Or.inl (by rw [List.length_append, digits_trCoord, digits_trCoord, List.length_ofFn, List.length_ofFn,
        sOf_even])))
    hfit

omit [Fintype G] in
/-- **The input condition of a copy from letters read off by keys.** -/
theorem copy_kill_of_keys [NeZero n] {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Bc : Fin d → Fin d → Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.copy)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.copy))))) ℂ)
    (hread : ∀ v v₁ v₂ l, ReadOff κ (CopyCond crd (tagTr v, tagTr v₁, tagTr v₂))
      (copyPos crd) (fun j => frL (![Slot.copyR, Slot.copyC, Slot.copyU] j) v v₁ v₂ l)
      (fun o i => Bc v v₁ v₂ l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.copy)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.copy))))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.copy)), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
          (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LKillOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.copy) (kt := kt) refs Fr
      (ρ.letter .even) (cfgTrAt tagTr 0 refs) :=
  lkill_one_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.copy) refs Fr tup hsp
    (ρ.letter .even) (cfgTrAt tagTr 0 refs) (copy_input ρ _ rfl) (by rw [sOf_even]; norm_num)
    (fun v v₁ v₂ _ => CopyCond crd (tagTr v, tagTr v₁, tagTr v₂)) (copyPos crd)
    (fun v v₁ v₂ l j => frL (![Slot.copyR, Slot.copyC, Slot.copyU] j) v v₁ v₂ l)
    Bc
    (fun v v₁ v₂ l => (hread v v₁ v₂ l).ex)
    (fun t l _ ys hk => copy_posVal_of_kern ρ tagTr lineR trXL crd frL frRL frSh plainML par t refs l ys _
      hk (Or.inr (by rw [digits_trCoord, List.length_ofFn, sOf_even])))
    hfit

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
