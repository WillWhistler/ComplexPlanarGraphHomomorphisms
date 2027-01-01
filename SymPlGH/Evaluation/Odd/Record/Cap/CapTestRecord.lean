module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalLast
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalRule

/-!
# The cap tests of the local cap order on labels

See Lemma 15.23.

On the support before a cap the two tests of the local cap order read only the labels decoded from the legs. The
cap test passes exactly when the legs decode on the prefix of the next depth, the root and the comp label after the
cap carry `1`, and the state after the cap, started at some column of `L_h`, is nonzero (`keep_record_iff`); at the
last cap the prefix of the next depth is the whole expression and the comp label after the cap is that of the final
identity. The kernel test passes exactly when the raw keys of the window agree and the kernel of the passed states at
the labels of the two prefixes is nonzero (`same_record_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) {laws : R.Laws}

/-! ### The end of a cap chain -/

/-- **Beyond its last cap a cap system reads the label `1`.** -/
theorem lastLab_capCount {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ ℓ : Expr.Labels R.Perms R.readerCount c, R.lastLab c ℓ (R.capCount c) = 1 := by
  induction hc with
  | done => intro ℓ; rfl
  | @cap l r k hk rest hrest ih =>
    intro ℓ
    exact ih ℓ.2.2

/-- **The labels of a cap system end with its final identity.** -/
theorem arity_eq_spineOffset_capCount {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    Expr.arity c = R.spineOffset c (R.capCount c) + 1 := by
  induction hc with
  | done => rfl
  | @cap l r k hk rest hrest ih =>
    show 1 + _ + Expr.arity rest = 1 + _ + R.spineOffset rest (R.capCount rest) + 1
    rw [ih]
    omega

/-- **At the last cap the prefix of the next depth is the whole record expression.** -/
theorem capPre_capCount {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : IsCapSystem c) : R.capPre (Expr.comp m c) (R.capCount c) = Expr.arity (Expr.comp m c) := by
  show 1 + Expr.arity m + R.spineOffset c (R.capCount c) + 1 = 1 + Expr.arity m + Expr.arity c
  rw [R.arity_eq_spineOffset_capCount hc]
  omega

/-! ### The cap test on labels -/

variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

/-- **Legs decoded on the whole record expression have the labels of their codes.** -/
theorem capLabels_capCount_iff {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : IsCapSystem c) (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) :
    R.capLabels code hr CL (Expr.comp m c) (R.capCount c) t = some ℓ ↔
      Decodes (CL.termWidth (Expr.comp m c)) (CL.termBlocks code (Expr.comp m c))
        (Expr.codeTuple code hr (Expr.comp m c) ℓ) t := by
  have hpre := R.capPre_capCount m hc
  constructor
  · intro h i
    obtain ⟨-, hdec, -⟩ := R.capLabels_spec code hr CL h
    exact hdec i (by rw [hpre]; exact i.isLt)
  · intro hdec
    obtain ⟨ℓ', hℓ'⟩ := R.capLabels_isSome code hr CL ⟨ℓ⟩ ℓ (fun i _ => hdec i)
      (fun i hi => absurd i.isLt (by rw [hpre] at hi; omega))
    obtain ⟨-, hdec', -⟩ := R.capLabels_spec code hr CL hℓ'
    have heq : ℓ' = ℓ := Expr.codeTuple_injective code hr _ (funext fun i =>
      CL.termBlocks_injective code _ i _ _ _ (hdec' i (by rw [hpre]; exact i.isLt)) (hdec i))
    rw [hℓ', heq]

open Classical in
/-- **The cap test on labels** (Lemma 15.23): on the support before the `j`-th cap, the test passes exactly when
the legs decode on the prefix of the next depth to labels whose root and comp label after the cap carry `1`, with a
nonzero state after the cap at some column of `L_h`. -/
theorem keep_record_iff (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root)
    {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []} (hc : IsCapSystem c)
    (hnat : R.CapsNatural laws c) {j : ℕ} (hj : j < R.capCount c)
    (t : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q) (ht : R.capMLoc code hr CL (Expr.comp m c) j t ≠ 0) :
    (R.capMLoc code hr CL (Expr.comp m c) j t * R.capGLoc code hr CL (Expr.comp m c) j).trace ≠ 0 ↔
      ∃ ℓ, R.capLabels code hr CL (Expr.comp m c) (j + 1) t = some ℓ ∧ R.topLabel _ ℓ = 1 ∧
        R.lastLab (Expr.comp m c) ℓ (j + 2) = 1 ∧ ∃ s, R.spineNZ laws (Expr.comp m c) ℓ (R.rootStart s) (j + 2) := by
  rcases Nat.lt_or_ge (j + 1) (R.capCount c) with hj1 | hj1
  · have hstep := R.capMLoc_succ_ne_zero_iff code hr CL m hc hnat j hj1 t
    rw [and_iff_right ht] at hstep
    rw [← hstep, R.capMLoc_ne_zero_iff code hr CL m hc (j + 1) hj1 t]
    refine exists_congr fun ℓ => and_congr_right fun _ => ?_
    have hoff : (Expr.encode code hr (Expr.comp m c) ℓ).getD (1 + Expr.arity m + R.spineOffset c (j + 1)) (code 1) =
        code (R.lastLab (Expr.comp m c) ℓ (j + 2)) :=
      R.encode_getD_spineOffset code hr (Expr.comp m c) ℓ (j + 2) (by simp only [capCount]; omega)
    rw [hoff, code.injective.eq_iff]
    tauto
  · have hjc : j + 1 = R.capCount c := by omega
    have hj2 : j + 2 = R.capCount c + 1 := by omega
    rw [R.trace_capMLoc_capGLoc_last_iff code hr CL hRS hself m hc hnat hjc t,
      R.blockRecord_record_ne_zero_iff code hr CL, hjc, hj2]
    have hlast : ∀ ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c),
        R.lastLab (Expr.comp m c) ℓ (R.capCount c + 1) = 1 := fun ℓ => R.lastLab_capCount hc ℓ.2.2
    constructor
    · rintro ⟨ℓ, hdec, hrec⟩
      have hcons : R.Consistent laws _ ℓ := by
        by_contra hn
        exact hrec (R.recordOf_eq_zero_of_not_consistent laws _ ℓ hn)
      have htop : R.topLabel _ ℓ = 1 := hcons.2
      obtain ⟨s, hs⟩ := (R.recordOf_ne_zero_iff_state hRS hself _ ℓ htop).mp hrec
      refine ⟨ℓ, (R.capLabels_capCount_iff code hr CL m hc t ℓ).mpr hdec, htop, hlast ℓ, s, ?_⟩
      have hp := (R.spinePass_last_iff hc m ℓ (R.rootStart s)).mpr hs
      exact (R.spineNZ_succ laws _ ℓ _ _).mpr ⟨R.spineNZ_of_spinePass laws _ ℓ _ _ hp, hp⟩
    · rintro ⟨ℓ, hℓ, htop, -, s, hs⟩
      refine ⟨ℓ, (R.capLabels_capCount_iff code hr CL m hc t ℓ).mp hℓ,
        (R.recordOf_ne_zero_iff_state hRS hself _ ℓ htop).mpr ⟨s, ?_⟩⟩
      exact (R.spinePass_last_iff hc m ℓ (R.rootStart s)).mp ((R.spineNZ_succ laws _ ℓ _ _).mp hs).2

/-! ### The kernel test on labels -/

open Classical in
/-- **The kernel test on labels** (Lemma 15.23): on the support before the `j`-th cap, `Tr(M_a M_b) ≠ 0` exactly when
the raw keys of the window agree and the kernel of the passed states at the labels decoded from the two tuples, summed
over the columns of `L_h`, is nonzero. -/
theorem same_record_iff {e : Expr R.signature [] []} (he : Bend.ReadRecordShape e) {j : ℕ} (hj : j < R.capSteps e)
    (a b : Fin (R.legArity laws CL e) → Fin q) (ha : R.capMLoc code hr CL e j a ≠ 0)
    (hb : R.capMLoc code hr CL e j b ≠ 0) :
    (R.capMLoc code hr CL e j a * R.capMLoc code hr CL e j b).trace ≠ 0 ↔
      R.capKey CL e j a = R.capKey CL e j b ∧ ∃ ℓ ℓ', R.capLabels code hr CL e j a = some ℓ ∧
        R.capLabels code hr CL e j b = some ℓ' ∧
          ∑ s, ∑ s', R.spineK0 laws e ℓ (R.rootStart s) ℓ' (R.rootStart s') (j + 1) ≠ 0 := by
  rw [R.trace_capMLoc_mul code hr CL he j hj a b]
  unfold CapWindowLoc capK0Loc
  have hl : (fun i => Fin.append a b (Fin.castAdd (R.legArity laws CL e) i)) = a := funext fun i => Fin.append_left a b i
  have hr' : (fun i => Fin.append a b (Fin.natAdd (R.legArity laws CL e) i)) = b :=
    funext fun i => Fin.append_right a b i
  simp only [hl, hr']
  unfold capMLoc at ha hb
  rcases h1 : R.capLabels code hr CL e j a with _ | ℓ
  · rw [h1] at ha; exact absurd rfl ha
  rcases h2 : R.capLabels code hr CL e j b with _ | ℓ'
  · rw [h2] at hb; exact absurd rfl hb
  rw [h1] at ha
  rw [h2] at hb
  simp only at ha hb
  have c1 : (Expr.encode code hr e ℓ)[R.spineOffset e (j + 1)]? = some (code 1) ∧ R.topLabel e ℓ = 1 := by
    by_contra hn
    simp only [hn, ↓reduceIte] at ha
    exact ha rfl
  have c2 : (Expr.encode code hr e ℓ')[R.spineOffset e (j + 1)]? = some (code 1) ∧ R.topLabel e ℓ' = 1 := by
    by_contra hn
    simp only [hn, ↓reduceIte] at hb
    exact hb rfl
  simp only [c1, c2, and_self, ↓reduceIte, Option.some.injEq, exists_and_left, exists_eq_left']
  by_cases hw : R.capKey CL e j a = R.capKey CL e j b
  · simp only [hw, ↓reduceIte, true_and]
  · simp only [hw, ↓reduceIte, ne_eq, not_true_eq_false, false_and]

/-! ### The labels of a test -/

/-- **The labels of a cap system are slot permutations.** -/
theorem kindIdx_capSystem {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    Expr.kindIdx c = List.replicate (Expr.arity c) 0 := by
  induction hc with
  | done => rfl
  | @cap l r k hk rest hrest ih =>
    have hX : Expr.arity (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) = 1 :=
      (R.labels_cast_coupon k [] hk).2
    show 0 :: (0 :: ((0 :: ([0] ++ Expr.kindIdx (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []))) ++
      [0]) ++ Expr.kindIdx rest) = List.replicate (1 + (1 + (1 + 1 + Expr.arity
        (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) + 1) + Expr.arity rest) 0
    rw [R.kindIdx_cast_coupon k [] hk, ih, hX]
    simp [List.replicate_succ, List.replicate_add]

/-- **After the tree state every label of a record expression is a slot permutation.** -/
theorem kindAt_comp_capSystem {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : IsCapSystem c) (i : Fin (Expr.arity (Expr.comp m c))) (hi : 1 + Expr.arity m ≤ i.val) :
    Expr.kindAt (Expr.comp m c) i = 0 := by
  rw [kindAt_eq_getD]
  show (0 :: (Expr.kindIdx m ++ Expr.kindIdx c)).getD i.val 0 = 0
  rw [show i.val = 1 + (Expr.kindIdx m).length + (i.val - 1 - Expr.arity m) by
    rw [Expr.length_kindIdx]; omega, getD_cons_append_right, R.kindIdx_capSystem hc]
  simp

open Classical in
/-- **The labels of a test**: labels whose codes on the prefix before the `n`-th cap are the blocks of the tuple and
whose later codes are `code 1`. -/
def testLabels (e : Expr R.signature [] []) (n : ℕ) (t : Fin (R.legArity laws CL e) → Fin q) :
    Option (Expr.Labels R.Perms R.readerCount e) :=
  if h : ∃ ℓ : Expr.Labels R.Perms R.readerCount e,
      (∀ i : Fin (Expr.arity e), i.val < R.capPre e n →
        CL.termBlocks code e i (Expr.codeTuple code hr e ℓ i) = some (blocksOf (CL.termWidth e) t i)) ∧
      ∀ i : Fin (Expr.arity e), R.capPre e n ≤ i.val → Expr.codeTuple code hr e ℓ i = code 1
  then some (Classical.choose h) else none

/-- The labels returned by the label test encode the legs. -/
theorem testLabels_spec {e : Expr R.signature [] []} {n : ℕ} {t : Fin (R.legArity laws CL e) → Fin q}
    {ℓ : Expr.Labels R.Perms R.readerCount e} (h : R.testLabels code hr CL e n t = some ℓ) :
    (∀ i : Fin (Expr.arity e), i.val < R.capPre e n →
      CL.termBlocks code e i (Expr.codeTuple code hr e ℓ i) = some (blocksOf (CL.termWidth e) t i)) ∧
    ∀ i : Fin (Expr.arity e), R.capPre e n ≤ i.val → Expr.codeTuple code hr e ℓ i = code 1 := by
  unfold testLabels at h
  split_ifs at h with hex
  obtain rfl := Option.some.inj h
  exact Classical.choose_spec hex

/-- **Legs read before a cap have the labels of a test**, agreeing on the prefix, when the labels after the prefix
are slot permutations. -/
theorem exists_testLabels_of_capLabels {e : Expr R.signature [] []} {n : ℕ} {t : Fin (R.legArity laws CL e) → Fin q}
    (hkind : ∀ i : Fin (Expr.arity e), R.capPre e n ≤ i.val → Expr.kindAt e i = 0)
    {ℓ : Expr.Labels R.Perms R.readerCount e} (hℓ : R.capLabels code hr CL e n t = some ℓ) :
    ∃ ℓ', R.testLabels code hr CL e n t = some ℓ' ∧
      ∀ i : Fin (Expr.arity e), i.val < R.capPre e n → Expr.codeTuple code hr e ℓ' i = Expr.codeTuple code hr e ℓ i := by
  classical
  obtain ⟨-, hdec, -⟩ := R.capLabels_spec code hr CL hℓ
  let valid : List ℕ := (Finset.univ : Finset R.Perms).toList.map fun g => (code g).val
  let rc : ℕ → ℕ := fun a => if h : a < R.letters then R.readerCount ⟨a, h⟩ else 0
  have hvalid : ∀ c : ℕ, c ∈ valid ↔ ∃ g : R.Perms, (code g).val = c := by
    intro c
    simp [valid]
  have hrc : ∀ a : Fin R.letters, rc a.val = R.readerCount a := fun a => by simp [rc, a.isLt]
  let cs : List (Fin d) := List.ofFn fun i : Fin (Expr.arity e) =>
    if i.val < R.capPre e n then Expr.codeTuple code hr e ℓ i else code 1
  have hlen : (Expr.kindIdx e).length = Expr.arity e := Expr.length_kindIdx e
  have h1 := checkK_encode code hr valid rc hvalid hrc e ℓ
  rw [checkK_iff] at h1
  obtain ⟨_, hall⟩ := h1
  have hck : checkK valid rc ((Expr.kindIdx e).map Fin.val) (cs.map Fin.val) = true := by
    rw [checkK_iff]
    refine ⟨by simp [cs, hlen], fun i hi => ?_⟩
    have hi' : i < Expr.arity e := by simpa [hlen] using hi
    by_cases hp : i < R.capPre e n
    · have := hall i (by simpa using hi)
      simpa [cs, hp, Expr.codeTuple] using this
    · have hk := hkind ⟨i, hi'⟩ (by simp only; omega)
      rw [kindAt_eq_getD, List.getD_eq_getElem _ _ (by omega)] at hk
      have hcs : (cs.map Fin.val)[i]'(by simpa [cs] using hi') = (code 1).val := by
        simp [cs, hp]
      have hK : ((Expr.kindIdx e).map Fin.val)[i]'(by simpa using hi) = 0 := by
        simp only [List.getElem_map, hk]
        rfl
      unfold okKind
      rw [hK, hcs]
      simp only [↓reduceIte, decide_eq_true_eq]
      exact (hvalid _).mpr ⟨1, rfl⟩
  obtain ⟨ℓ1, hℓ1⟩ := eq_encode_of_checkK code hr valid rc hvalid hrc e cs hck
  have hc1 : ∀ i : Fin (Expr.arity e), Expr.codeTuple code hr e ℓ1 i =
      if i.val < R.capPre e n then Expr.codeTuple code hr e ℓ i else code 1 := by
    intro i
    have := congrArg (fun l : List (Fin d) => l[i.val]?) hℓ1
    simp only [cs, List.getElem?_ofFn] at this
    rw [← R.getD_encode_eq_codeTuple code hr e ℓ1 i, List.getD_eq_getElem?_getD, ← this]
    simp
  have hex : ∃ ℓ' : Expr.Labels R.Perms R.readerCount e,
      (∀ i : Fin (Expr.arity e), i.val < R.capPre e n →
        CL.termBlocks code e i (Expr.codeTuple code hr e ℓ' i) = some (blocksOf (CL.termWidth e) t i)) ∧
      ∀ i : Fin (Expr.arity e), R.capPre e n ≤ i.val → Expr.codeTuple code hr e ℓ' i = code 1 :=
    ⟨ℓ1, fun i hi => by rw [hc1 i]; simp only [hi, ↓reduceIte]; exact hdec i hi,
      fun i hi => by rw [hc1 i]; simp only [show ¬ i.val < R.capPre e n by omega, ↓reduceIte]⟩
  refine ⟨Classical.choose hex, by unfold testLabels; simp only [hex, ↓reduceDIte], fun i hi => ?_⟩
  exact R.codeTuple_eq_of_blocks code hr CL i ((Classical.choose_spec hex).1 i hi) (hdec i hi)

/-- **The labels of a test have labels read before the cap**, agreeing on the prefix. -/
theorem exists_capLabels_of_testLabels {e : Expr R.signature [] []} {n : ℕ} {t : Fin (R.legArity laws CL e) → Fin q}
    {ℓ' : Expr.Labels R.Perms R.readerCount e} (hℓ' : R.testLabels code hr CL e n t = some ℓ') :
    ∃ ℓ, R.capLabels code hr CL e n t = some ℓ ∧
      ∀ i : Fin (Expr.arity e), i.val < R.capPre e n → Expr.codeTuple code hr e ℓ i = Expr.codeTuple code hr e ℓ' i := by
  classical
  obtain ⟨hdec', -⟩ := R.testLabels_spec code hr CL hℓ'
  have hn : Nonempty (Expr.Labels R.Perms R.readerCount e) := ⟨ℓ'⟩
  obtain ⟨ℓm, hm⟩ := exists_codeTuple_mix code hr e
    (fun i => if i.val < R.capPre e n then ℓ' else Classical.choice hn)
  obtain ⟨ℓ, hℓ⟩ := R.capLabels_isSome code hr CL (j := n) (t := t) hn ℓm
    (fun i hi => by simp only [hm, hi, ↓reduceIte]; exact hdec' i hi)
    (fun i hi => by simp only [hm, not_lt.mpr hi, ↓reduceIte])
  obtain ⟨-, hdec, -⟩ := R.capLabels_spec code hr CL hℓ
  exact ⟨ℓ, hℓ, fun i hi => R.codeTuple_eq_of_blocks code hr CL i (hdec i hi) (hdec' i hi)⟩

/-- **The kernel of the passed states before a layer depends only on the labels up to its node.** -/
theorem spineK0_local : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ₁ ℓ₂ ℓ₁' ℓ₂' : Expr.Labels R.Perms R.readerCount c) (x x' : R.Reg × WordIdx R.letterDim u → L.K) (j : ℕ),
    (∀ i ≤ R.spineOffset c j, (Expr.encode code hr c ℓ₁).getD i (code 1) = (Expr.encode code hr c ℓ₁').getD i (code 1)) →
    (∀ i ≤ R.spineOffset c j, (Expr.encode code hr c ℓ₂).getD i (code 1) = (Expr.encode code hr c ℓ₂').getD i (code 1)) →
    R.spineK0 laws c ℓ₁ x ℓ₂ x' j = R.spineK0 laws c ℓ₁' x ℓ₂' x' j
  | _, _, .comp _ _, _, _, _, _, _, _, 0, _, _ => rfl
  | _, _, .comp m rest, ℓ₁, ℓ₂, ℓ₁', ℓ₂', x, x', j + 1, h₁, h₂ => by
    have hL₁ : R.layerCodes code hr m rest ℓ₁ = R.layerCodes code hr m rest ℓ₁' := by
      funext i
      unfold layerCodes
      exact h₁ i.val (by simp only [spineOffset]; have := i.isLt; omega)
    have hL₂ : R.layerCodes code hr m rest ℓ₂ = R.layerCodes code hr m rest ℓ₂' := by
      funext i
      unfold layerCodes
      exact h₂ i.val (by simp only [spineOffset]; have := i.isLt; omega)
    simp only [spineK0]
    rw [R.spineNext_congr laws code hr m rest ℓ₁ ℓ₁' hL₁ x, R.spineNext_congr laws code hr m rest ℓ₂ ℓ₂' hL₂ x']
    refine spineK0_local rest ℓ₁.2.2 ℓ₂.2.2 ℓ₁'.2.2 ℓ₂'.2.2 _ _ j (fun i hi => ?_) (fun i hi => ?_)
    · have := h₁ (Expr.arity m + i + 1) (by simp only [spineOffset]; omega)
      rw [R.encode_comp_getD_succ code hr, R.encode_comp_getD_succ code hr,
        List.getD_append_right _ _ _ _ (by rw [Expr.length_encode]; omega),
        List.getD_append_right _ _ _ _ (by rw [Expr.length_encode]; omega), Expr.length_encode,
        Expr.length_encode, Nat.add_sub_cancel_left] at this
      exact this
    · have := h₂ (Expr.arity m + i + 1) (by simp only [spineOffset]; omega)
      rw [R.encode_comp_getD_succ code hr, R.encode_comp_getD_succ code hr,
        List.getD_append_right _ _ _ _ (by rw [Expr.length_encode]; omega),
        List.getD_append_right _ _ _ _ (by rw [Expr.length_encode]; omega), Expr.length_encode,
        Expr.length_encode, Nat.add_sub_cancel_left] at this
      exact this
  | _, _, .coupon _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, .id _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, .read _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, .tensor _ _, _, _, _, _, _, _, _, _, _ => rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
