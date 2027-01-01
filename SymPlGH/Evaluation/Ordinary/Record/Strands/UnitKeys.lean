module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedChain

/-!
# The root and the counit from letters read off by keys

See Lemma 17.27. At a label the strand letter of the root is the graded letter at the unit transition
of a cup matrix (`hplain`); the counit reads the tag of its input, and its letter is the cap at the unit transition of
its slot matrix when the tag reads the unit transition and zero otherwise. The value of the root at strand coordinates
is its cup matrix at the two strands of its output (`root_gradedL_eq_posVal`), that of the counit its cap matrix at the
two strands of its input when its tag reads the unit transition (`counit_gradedL_eq_posVal`, `counit_cfgL_eq_posVal`,
`counit_posVal_ne`). With the matrices read off by keys from their blocks, the counit block vanishing off the unit
transition (`hguard`), the forms of the root and the counit atoms hold (`root_lform_of_keys`, `counit_lform_of_keys`),
the root letter sits at the unit transition (`root_tr`), and a nonzero entry of their programs has its index tuple in
the support along its path (`root_unit_of_keys`, `counit_kill_of_keys`). The root reads no tags and its law holds at
every pair of label paths with common ends (`root_hlaw`); the counit reads the tag of its input
(`counit_hlaw_of_steps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## Conditions and positions -/

section Positions

variable {G : Type} [_root_.Group G] {n sd : ℕ} [NeZero n] [NeZero sd] (crd : G × Fin n ↪ Fin sd)

/-- **The condition of the root at strand coordinates**: the two strands of the output at the unit transition and the
empty input. -/
def rootCond (ys xs : List (Fin sd)) : Prop :=
  ys = [crd (1, crdAt crd ys 0), crd (1, crdAt crd ys 1)] ∧ xs = []

/-- **The position of the cup matrix of the root**: the second strand of the output, then the first. -/
def rootPos (_ : Fin 1) (ys _ : List (Fin sd)) : Fin n × Fin n := (crdAt crd ys 1, crdAt crd ys 0)

/-- **The condition of the counit at strand coordinates**: the empty output and the two strands of the input at the
unit transition. -/
def CounitCond (ys xs : List (Fin sd)) : Prop :=
  ys = [] ∧ xs = [crd (1, crdAt crd xs 0), crd (1, crdAt crd xs 1)]

/-- **The position of the cap matrix of the counit**: the second strand of the input, then the first. -/
def counitPos (_ : Fin 1) (_ xs : List (Fin sd)) : Fin n × Fin n := (crdAt crd xs 1, crdAt crd xs 0)

/-- The condition and the position of the root determine the strand lists. -/
theorem rootPos_det (ys xs ys' xs' : List (Fin sd)) (h : rootCond crd ys xs) (h' : rootCond crd ys' xs')
    (hp : ∀ j, rootPos crd j ys xs = rootPos crd j ys' xs') : ys = ys' ∧ xs = xs' := by
  obtain ⟨hy, hx⟩ := h
  obtain ⟨hy', hx'⟩ := h'
  have e := hp 0
  simp only [rootPos, Prod.mk.injEq] at e
  refine ⟨?_, hx.trans hx'.symm⟩
  rw [hy, hy', e.1, e.2]

/-- The condition and the position of the counit determine the strand lists. -/
theorem counitPos_det (ys xs ys' xs' : List (Fin sd)) (h : CounitCond crd ys xs) (h' : CounitCond crd ys' xs')
    (hp : ∀ j, counitPos crd j ys xs = counitPos crd j ys' xs') : ys = ys' ∧ xs = xs' := by
  obtain ⟨hy, hx⟩ := h
  obtain ⟨hy', hx'⟩ := h'
  have e := hp 0
  simp only [counitPos, Prod.mk.injEq] at e
  refine ⟨hy.trans hy'.symm, ?_⟩
  rw [hx, hx', e.1, e.2]

omit [_root_.Group G] [NeZero n] [NeZero sd] in
/-- A function on two indices from its two values. -/
theorem fun_eq_of_two {m : ℕ} (hm : m = 2) {α : Type} (f g : Fin m → α) (h0 : f ⟨0, by omega⟩ = g ⟨0, by omega⟩)
    (h1 : f ⟨1, by omega⟩ = g ⟨1, by omega⟩) : f = g := by
  subst hm
  funext j
  fin_cases j
  · exact h0
  · exact h1

variable [DecidableEq G] {K : Type} [Field K]

/-- **The value of the root at an output coordinate** is the value of its cup matrix at its position. -/
theorem root_gradedL_eq_posVal (U : Matrix (Fin n) (Fin n) K) (h : G) (j₀ j₁ : Fin n) :
    gradedL crd (moveL 1 1 U) ([crd (h, j₀), crd (h, j₁)].getD 1 0) ([crd (h, j₀), crd (h, j₁)].getD 0 0) =
      posVal (rootCond crd) (rootPos crd) (fun _ => U) [crd (h, j₀), crd (h, j₁)] [] := by
  simp only [List.getD_cons_succ, List.getD_cons_zero, gradedL_moveL_apply]
  unfold posVal rootCond rootPos
  by_cases hh : h = 1 <;> simp [hh, crdAt, crdIdx_crd]

/-- **The value of the counit at an input coordinate** is the value of its cap matrix at its position. -/
theorem counit_gradedL_eq_posVal (E : Matrix (Fin n) (Fin n) K) (h : G) (i₀ i₁ : Fin n) :
    gradedL crd (moveL 1 1 E) ([crd (h, i₀), crd (h, i₁)].getD 1 0) ([crd (h, i₀), crd (h, i₁)].getD 0 0) =
      posVal (CounitCond crd) (counitPos crd) (fun _ => E) [] [crd (h, i₀), crd (h, i₁)] := by
  simp only [List.getD_cons_succ, List.getD_cons_zero, gradedL_moveL_apply]
  unfold posVal CounitCond counitPos
  by_cases hh : h = 1 <;> simp [hh, crdAt, crdIdx_crd]

/-- **The value of the counit read at the transition `g` of its tag at an input coordinate** is the value of its cap
matrix at its position when `g` is the unit transition, and zero otherwise. -/
theorem counit_cfgL_eq_posVal (g : G) (E : Matrix (Fin n) (Fin n) K) (h : G) (i₀ i₁ : Fin n) :
    cfgL crd (g = 1) 1 1 E ([crd (h, i₀), crd (h, i₁)].getD 1 0) ([crd (h, i₀), crd (h, i₁)].getD 0 0) =
      posVal (fun ys xs => g = 1 ∧ CounitCond crd ys xs) (counitPos crd) (fun _ => E) []
        [crd (h, i₀), crd (h, i₁)] := by
  unfold cfgL
  by_cases hg : g = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg), counit_gradedL_eq_posVal]
    unfold posVal
    split_ifs <;> first | rfl | (exfalso; tauto)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hg), Matrix.zero_apply]
    unfold posVal
    simp [hg]

/-- **A nonzero entry of the counit read at the transition `g` of its tag** on two input strands is a nonzero value of
its cap matrix at its position. -/
theorem counit_posVal_ne (par : Fin sd → ZMod 2) (g : G) (E : Matrix (Fin n) (Fin n) K) (ys xs : List (Fin sd))
    (hx : xs.length = 2) (hk : kern par [.cap 0 (cfgL crd (g = 1) 1 1 E)] ys xs ≠ 0) :
    posVal (fun ys xs => g = 1 ∧ CounitCond crd ys xs) (counitPos crd) (fun _ => E) ys xs ≠ 0 := by
  obtain ⟨-, a, b, hC, hab⟩ := suppIn_cap par (suppIn_delta (K := K) xs) 0 _ ys hk
  have hy : ys = [] := by
    have hl := congrArg List.length hab
    simp only [insertTwo, List.take_zero, List.drop_zero, List.nil_append, List.length_cons] at hl
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hy
  simp only [insertTwo, List.take_zero, List.drop_zero, List.nil_append] at hab
  subst hab
  obtain ⟨hg, i₁, i₀, rfl, rfl, hE⟩ := exists_of_cfgL_ne crd hC
  refine posVal_ne_zero_iff.2 ⟨⟨hg, by simp [CounitCond, crdAt, crdIdx_crd]⟩, fun j => ?_⟩
  simpa [counitPos, crdAt, crdIdx_crd] using hE

end Positions

/-! ## The root and the counit -/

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

omit [Fintype G] [DecidableEq G] in
/-- **The law of the root holds at every pair of label paths with common ends**: the root reads no tags and its
output letter is free. -/
theorem root_hlaw (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (refs : TagRefs)
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ) :
    ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root)))),
      EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon .root), refs) p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon .root), refs) t p o i = 0 := by
  have hcs : ∀ t : Fin kt → Fin d, atomCs lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon .root), refs) = ([], [none]) := by
    intro t
    rw [atomCs_coupon, hinj]
    simp [roleCs, roleTags, isGuardedRole, wordCs, CompiledRole.input, CompiledRole.output]
  refine hlaw_of_steps (tagTr := tagTr) (lineR := lineR) (ρ := ρ) (roleOf := roleOf) _ legs idx Ψ
    (fun t => by rw [hcs]; simp) (fun t => by rw [hcs, root_output ρ]; rfl) fun t p q _ _ _ _ _ _ => ?_
  rw [hcs]
  exact ⟨trivial, fun _ h => absurd h (by simp), trivial⟩

/-- **The form of the root from its cup matrix read off by keys** (Lemma 17.27): when the root letter at every
label is the graded letter at the unit transition of a matrix (`hplain`) read off by keys from the block of the root at
the label (`hlet`), whose nonzero entries satisfy the condition of the root (`hpat`), the form of the root atom
holds. -/
theorem root_lform_of_keys [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (U : J₀ → Matrix (Fin n) (Fin n) Lp.K) (hplain : ∀ l, plainML .rootU l = gradedL crd (moveL 1 1 (U l)))
    (Bc : J₀ →
      Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root))))
        (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root)))) ℂ)
    (hlet : ∀ l, U l = keyLetters κ (rootPos crd) 0 (fun o i => Bc l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) 0)
    (hpat : ∀ l o i, Bc l o i ≠ 0 →
      rootCond crd (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hincl : ∀ l o i, ∃ c', κ c' = Bc l o i)
    (hBc : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root)))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon .root), refs) p = some q →
      tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon .root), refs) t p = Bc (p 0))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root)))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon .root), refs) p = some q →
      ∀ o i, Bc (p 0) o i ≠ 0 → LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon .root), refs) (kt := kt) Fr legs idx Ψ :=
  lform_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr tup hB htotL legs idx Ψ
    (fun _ _ _ _ => rootCond crd) (rootPos crd) (fun _ _ _ l _ => U l)
    (fun t l o i => by
      rw [root_atomMatAt_tup ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj t refs l Fr tup o i,
        hplain]
      obtain ⟨h, j₀, j₁, hy⟩ := toListS_tupCoords_one_two Φ (someL σ') crd (sOf ρ) Fr.gr tup _ (root_output ρ)
        (sOf_even ρ) o
      have hx := toListS_tupCoords_zero Φ (someL σ') crd (sOf ρ) Fr.gr tup (root_input ρ) i
      rw [hy, hx]
      exact root_gradedL_eq_posVal crd (U l) h j₀ j₁)
    (fun _ _ _ l => Bc l)
    (fun _ _ _ l => ReadOff.of_eq (funext fun j => by rw [Subsingleton.elim j 0]; exact hlet l)
      (keyLetters_readOff κ (rootPos_det crd) (hpat l)
        (keyedBy_of_const fun _ _ _ _ _ _ j hj => absurd (Subsingleton.elim j 0) hj) (hincl l)))
    hBc hfit (root_hlaw ρ roleOf tagTr lineR hinj refs legs idx Ψ)

/-- **The form of the counit from its cap matrix read off by keys** (Lemma 17.27): the counit reads the tag of its
input; when its slot matrix is read off by keys from its block at the tag and the label (`hlet`), its block vanishes
unless the tag reads the unit transition (`hguard`) and its nonzero entries satisfy the condition of the counit
(`hpat`), the form of the counit atom holds. -/
theorem counit_lform_of_keys [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Bc : Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit)))) ℂ)
    (hlet : ∀ v v₁ v₂ l, frL .counitU v v₁ v₂ l = keyLetters κ (counitPos crd) 0 (fun o i => Bc v l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) 0)
    (hguard : ∀ v l o i, Bc v l o i ≠ 0 → tagTr v = 1)
    (hpat : ∀ v l o i, Bc v l o i ≠ 0 →
      CounitCond crd (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hincl : ∀ v l o i, ∃ c', κ c' = Bc v l o i)
    (hBc : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit)))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon .counit), refs) p = some q →
      tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon .counit), refs) t p =
        Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (p 0))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit)))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon .counit), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (hlaw : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit)))),
      EndsAgree p q →
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon .counit), refs) p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon .counit), refs) t p o i = 0) :
    LForm ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon .counit), refs) (kt := kt) Fr legs idx Ψ :=
  lform_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr tup hB htotL legs idx Ψ
    (fun v _ _ _ ys xs => tagTr v = 1 ∧ CounitCond crd ys xs) (counitPos crd)
      (fun v v₁ v₂ l _ => frL .counitU v v₁ v₂ l)
    (fun t l o i => by
      rw [counit_atomMatAt_tup ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj t refs l Fr tup o i]
      have hy := toListS_tupCoords_zero Φ (someL σ') crd (sOf ρ) Fr.gr tup (counit_output ρ) o
      obtain ⟨h, i₀, i₁, hx⟩ := toListS_tupCoords_one_two Φ (someL σ') crd (sOf ρ) Fr.gr tup _ (counit_input ρ)
        (sOf_even ρ) i
      rw [hy, hx]
      exact counit_cfgL_eq_posVal crd _ _ h i₀ i₁)
    (fun v _ _ l => Bc v l)
    (fun v v₁ v₂ l => ReadOff.of_eq (funext fun j => by rw [Subsingleton.elim j 0]; exact hlet v v₁ v₂ l)
      (keyLetters_readOff κ (fun ys xs ys' xs' h h' hp => counitPos_det crd ys xs ys' xs' h.2 h'.2 hp)
        (fun o i hne => ⟨hguard v l o i hne, hpat v l o i hne⟩)
        (keyedBy_of_const fun _ _ _ _ _ _ j hj => absurd (Subsingleton.elim j 0) hj) (hincl v l)))
    hBc hfit hlaw

omit [Fintype G] [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] in
/-- The root letter sits at the unit transition. -/
theorem root_tr (U : J₀ → Matrix (Fin n) (Fin n) Lp.K)
    (hplain : ∀ l, plainML .rootU l = gradedL crd (moveL 1 1 (U l))) (l : J₀) :
    TrLetter crd (plainML .rootU l) 1 1 := by
  rw [hplain]
  exact trLetter_gradedL_moveL crd 1 1 (U l)

omit [Fintype G] [MulAction G J₀] in
/-- **The output condition of the root from its cup matrix read off by keys**: when the nonzero entries of the block of
the root at a label fit the constant path at the label (`hfit`), a nonzero entry of the cup of the root letter has its
index tuple in the support at the label and the unit transition. -/
theorem root_unit_of_keys [NeZero n] (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (U : J₀ → Matrix (Fin n) (Fin n) Lp.K) (hplain : ∀ l, plainML .rootU l = gradedL crd (moveL 1 1 (U l)))
    (Bc : J₀ →
      Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root))))
        (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root)))) ℂ)
    (hlet : ∀ l, U l = keyLetters κ (rootPos crd) 0 (fun o i => Bc l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) 0)
    (hpat : ∀ l o i, Bc l o i ≠ 0 →
      rootCond crd (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ l o i, Bc l o i ≠ 0 → LabelsFit Φ (someL σ') _
      (fun _ => l : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root)))) o)
    (l : J₀) (ι' : Fin (sOf ρ (ρ.letter .even)) → Fin n)
    (hk : κ (kern par [.cup 0 (plainML .rootU l)] (digits (sOf ρ) (ρ.letter .even) (trCoord crd 1 ι')) []) ≠ 0) :
    Fr.sp (ρ.letter .even) l l 1 ι' := by
  have hk' := (map_ne_zero κ).1 hk
  rw [hplain, digits_trCoord, ofFn_of_eq_two (sOf_even ρ), kern_cup0_apply, gradedL_moveL_apply,
    ite_eq_left ⟨rfl, rfl⟩, hlet l, keyLetters, ite_eq_left rfl] at hk'
  obtain ⟨o, i, hne, h1, h0⟩ := keyMat_ne_zero κ hk'
  obtain ⟨t₁, hdec, hl1⟩ := toListS_tupCoords_one_fit Φ (someL σ') crd (sOf ρ) Fr.gr tup _ (root_output ρ) o _
    (hfit l o i hne)
  have hc := (hpat l o i hne).1
  simp only [rootPos] at h1 h0
  rw [hdec, ofFn_of_eq_two (sOf_even ρ)] at hc h1 h0
  simp only [crdAt, List.getD_cons_succ, List.getD_cons_zero, crdIdx_crd, List.cons.injEq,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true] at hc h1 h0
  have hl : coordLabels Φ (someL σ') (ρ.letter .even) t₁ = (l, l) := by
    rw [hl1]
    simp [lab]
  suffices h : ∀ a b : J₀, (a, b) = coordLabels Φ (someL σ') (ρ.letter .even) t₁ →
      Fr.sp (ρ.letter .even) a b 1 ι' from h l l hl.symm
  intro a b hab
  obtain ⟨rfl, rfl⟩ : a = (coordLabels Φ (someL σ') (ρ.letter .even) t₁).1 ∧
      b = (coordLabels Φ (someL σ') (ρ.letter .even) t₁).2 := by
    rw [← hab]
    exact ⟨rfl, rfl⟩
  rw [hsp]
  exact ⟨((totEquiv Φ (someL σ') (ρ.letter .even)).symm t₁).2, hc.1, fun_eq_of_two (sOf_even ρ) _ _ h0 h1⟩

omit [Fintype G] in
/-- **The input condition of the counit from its cap matrix read off by keys**: when the nonzero entries of its block
fit the label paths of the law (`hfit`), a nonzero entry of its program at the label of the left face has its input
index tuple in the support along the input path, at the transition of its tag. -/
theorem counit_kill_of_keys [NeZero n] {kt : ℕ} (refs : TagRefs) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Bc : Fin d → J₀ →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit)))) ℂ)
    (hlet : ∀ v v₁ v₂ l, frL .counitU v v₁ v₂ l = keyLetters κ (counitPos crd) 0 (fun o i => Bc v l o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) 0)
    (hguard : ∀ v l o i, Bc v l o i ≠ 0 → tagTr v = 1)
    (hpat : ∀ v l o i, Bc v l o i ≠ 0 →
      CounitCond crd (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit)))),
      fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon .counit), refs) p = some q →
      ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (p 0) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LKillOne ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) .counit (kt := kt) refs Fr
      (ρ.letter .even) (cfgTrAt tagTr 0 refs) :=
  lkill_one_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par .counit refs Fr tup hsp _
    (cfgTrAt tagTr 0 refs) (counit_input ρ) (by rw [sOf_even]; norm_num)
    (fun v _ _ _ ys xs => tagTr v = 1 ∧ CounitCond crd ys xs) (counitPos crd)
      (fun v v₁ v₂ l _ => frL .counitU v v₁ v₂ l)
    (fun v _ _ l => Bc v l)
    (fun v v₁ v₂ l _ _ h => exists_of_posVal_ne_of_eq κ
      (funext fun j => by rw [Subsingleton.elim j 0]; exact hlet v v₁ v₂ l)
      (fun ys xs ys' xs' h h' hp => counitPos_det crd ys xs ys' xs' h.2 h'.2 hp)
      (fun o i hne => ⟨hguard v l o i hne, hpat v l o i hne⟩)
      (keyedBy_of_const fun _ _ _ _ _ _ j hj => absurd (Subsingleton.elim j 0) hj) h)
    (fun t l ι ys hk => by
      have hk' := (map_ne_zero κ).1 hk
      unfold roleProgAt at hk'
      rw [progMoves_counit] at hk'
      exact counit_posVal_ne crd par _ _ ys _ (by rw [length_digits, sOf_even]) hk') hfit

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
