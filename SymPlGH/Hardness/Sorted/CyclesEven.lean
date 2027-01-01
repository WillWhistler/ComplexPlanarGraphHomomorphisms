module

public import SymPlGH.Hardness.Sorted.CyclesNormal

/-!
# (Section 27): the normalized member and its two-leg slices

See Section 27. A nonzero member `f` of the class gives a
member `Q` whose diagonal (Walsh entries at tuples of constant labels)
is nonzero exactly on the even tuples, related to `f` by the translation
of the first label by `p` and finitely many pair operations
`I + t X_j X_{j+1}` with `t ≠ ±1` (`PlaneClass.normalize`).

* `applyOpsW`: a list of pair operations on the Walsh side.
* `sweep`, `exists_sweep`: adjacent pair flips by constant labels, swept
  from left to right, reach every tuple of constant labels with the same
  sum (the adjacent pair flips generate the even bit strings).
* `PlaneClass.macro_op`, `PlaneClass.sweep_ops`: one pair operation per
  group and adjacent pair; the support grows by every constant flip.
* `PlaneClass.normalize` (Section 27, the normalization).
* `PlaneClass.twoLeg` (Lemma 27.5, the two-leg slices): with all but two
  legs pinned at constant labels with sum `d`, the slice vanishes unless
  `b = a + d`, and along that relation it is a nonzero constant times a
  tied product of one-bit functions, all of whose values are nonzero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.Core
open scoped ComplexConjugate
open PlaneClass

variable {e : ℕ} {G : Type}

/-- A list of pair operations `(g₀, j, t)`, the first applied first. -/
def applyOpsW (group : Fin e → G) : List (G × ℕ × ℂ) → (List (Cube e) → ℂ) →
    List (Cube e) → ℂ
  | [], F => F
  | op :: ops, F => applyOpsW group ops (opW group op.1 op.2.1 op.2.2 F)

/-- Applying a concatenation of operations applies them in turn. -/
theorem applyOpsW_append (group : Fin e → G) :
    ∀ (ops ops' : List (G × ℕ × ℂ)) (F : List (Cube e) → ℂ),
      applyOpsW group (ops ++ ops') F = applyOpsW group ops' (applyOpsW group ops F)
  | [], _, _ => rfl
  | _ :: ops, ops', _ => applyOpsW_append group ops ops' _

/-- A Walsh operation preserves agreement on lists of length `N`. -/
theorem opW_congr (group : Fin e → G) (g₀ : G) {N j : ℕ} (hj : j + 2 ≤ N) (t : ℂ)
    {F F' : List (Cube e) → ℂ} (h : ∀ as : List (Cube e), as.length = N → F as = F' as)
    (as : List (Cube e)) (has : as.length = N) : opW group g₀ j t F as = opW group g₀ j t F' as := by
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h _ (by rw [length_pairAdd j c as (by omega), has])]

/-- Admissible Walsh operations preserve agreement on lists of length `N`. -/
theorem applyOpsW_congr (group : Fin e → G) {N : ℕ} :
    ∀ (ops : List (G × ℕ × ℂ)), (∀ op ∈ ops, op.2.1 + 2 ≤ N) →
      ∀ {F F' : List (Cube e) → ℂ}, (∀ as : List (Cube e), as.length = N → F as = F' as) →
        ∀ as : List (Cube e), as.length = N → applyOpsW group ops F as = applyOpsW group ops F' as
  | [], _, _, _, h => h
  | op :: ops, hops, F, F', h => applyOpsW_congr group ops (fun o ho => hops o (by simp [ho]))
      (opW_congr group op.1 (hops op (by simp)) op.2.2 h)

/-- The translation of the first label. -/
def shiftFirst (p : Cube e) : List (Cube e) → List (Cube e)
  | [] => []
  | b :: bs => cadd b p :: bs

/-! ### Reachability -/

/-- Adjacent pair flips by the constant labels `d 0, d 1, …`, swept from
left to right. -/
def sweep : List (Cube e) → (ℕ → Cube e) → List (Cube e)
  | [], _ => []
  | [x], _ => [x]
  | x :: y :: rest, d => cadd x (d 0) :: sweep (cadd y (d 0) :: rest) (fun j => d (j + 1))
termination_by as => as.length

/-- The sweep reaches every tuple of constant labels with the same sum. -/
theorem exists_sweep {group : Fin e → G} :
    ∀ (as b : List (Cube e)), as.length = b.length → (∀ x ∈ as, IsConst group x) →
      (∀ x ∈ b, IsConst group x) → listSum as = listSum b →
      ∃ d : ℕ → Cube e, (∀ j, IsConst group (d j)) ∧ sweep as d = b
  | [], [], _, _, _, _ => ⟨fun _ => cube0, fun _ => isConst_cube0 group, by simp [sweep]⟩
  | [x], [y], _, _, _, hs => ⟨fun _ => cube0, fun _ => isConst_cube0 group, by
      simp only [listSum_cons, listSum_nil, cadd_cube0] at hs
      simp [sweep, hs]⟩
  | x :: y :: rest, x' :: b'', hl, ha, hb, hs => by
    obtain ⟨d', hd', hsw⟩ := exists_sweep (cadd y (cadd x x') :: rest) b''
      (by simpa using hl)
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact isConst_cadd (ha y (by simp)) (isConst_cadd (ha x (by simp)) (hb x' (by simp)))
        · exact ha z (by simp [hz]))
      (fun z hz => hb z (by simp [hz]))
      (by
        simp only [listSum_cons] at hs ⊢
        have := congrArg (cadd x') hs
        rw [cadd_cancel_left] at this
        rw [← this]
        funext i
        simp only [cadd_apply]
        cases x i <;> cases x' i <;> cases y i <;> simp)
    refine ⟨fun j => if j = 0 then cadd x x' else d' (j - 1), fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact isConst_cadd (ha x (by simp)) (hb x' (by simp))
      · exact hd' _
    · rw [sweep]
      simp only [↓reduceIte, cadd_cancel_left, Nat.add_sub_cancel, Nat.add_eq_zero_iff,
        one_ne_zero, and_false]
      rw [show (fun j => d' j) = d' from rfl, hsw]
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | [_], _ :: _ :: _, hl, _, _, _ => by simp at hl

/-- Pair flips at the positions of `L`, in order, by `d`. -/
def applySeq (L : List ℕ) (d : ℕ → Cube e) (x : List (Cube e)) : List (Cube e) :=
  L.foldl (fun y j => pairAdd j (d j) y) x

/-- Applying a sequence starting with `j` applies the pair addition at `j` first. -/
theorem applySeq_cons (j : ℕ) (L : List ℕ) (d : ℕ → Cube e) (x : List (Cube e)) :
    applySeq (j :: L) d x = applySeq L d (pairAdd j (d j) x) := rfl

/-- Applying a shifted sequence acts on the tail. -/
theorem applySeq_map_succ : ∀ (L : List ℕ) (d : ℕ → Cube e) (x : Cube e) (xs : List (Cube e)),
    applySeq (L.map (· + 1)) d (x :: xs) = x :: applySeq L (fun j => d (j + 1)) xs
  | [], _, _, _ => rfl
  | j :: L, d, x, xs => by
    simp only [List.map_cons, applySeq_cons, pairAdd_succ_cons]
    exact applySeq_map_succ L d x _

/-- The sweep is the sequence of pair additions at `0, …, n - 1`. -/
theorem sweep_eq_applySeq : ∀ (n : ℕ) (as : List (Cube e)) (d : ℕ → Cube e),
    as.length = n + 1 → sweep as d = applySeq (List.range n) d as
  | 0, [x], d, _ => by simp [sweep, applySeq]
  | n + 1, x :: y :: rest, d, h => by
    rw [sweep, List.range_succ_eq_map, applySeq_cons, pairAdd_zero, applySeq_map_succ,
      sweep_eq_applySeq n _ _ (by simpa using h)]

/-! ### Iterating the pair operations -/

variable {group : Fin e → G} (C : PlaneClass group)

namespace PlaneClass

/-- **One generic pair operation.** -/
theorem generic_step (g₀ : G) {N j : ℕ} (hj : j + 2 ≤ N) {Q : Tensor e} (hQ : Q ∈ C.mem N) :
    ∃ t : ℂ, t ≠ 1 ∧ t ≠ -1 ∧ ∃ Q' ∈ C.mem N,
      (∀ as : List (Cube e), as.length = N →
        walshL as Q' = opW group g₀ j t (fun bs => walshL bs Q) as) ∧
      ∀ as : List (Cube e), as.length = N →
        (walshL as Q ≠ 0 ∨ walshL (pairAdd j (groupInd group g₀) as) Q ≠ 0) → walshL as Q' ≠ 0 := by
  classical
  obtain ⟨m, ht, hgen⟩ := exists_generic_t (group := group) g₀ N j hj (fun bs => walshL bs Q)
    {1, -1}
  obtain ⟨Q', hQ', hval⟩ := C.pairOp g₀ m (natCast_mem C.coeff m) j (N - j - 2)
    (C.mem_of_eq hQ (by omega))
  refine ⟨m, fun h => ht (by simp [h]), fun h => ht (by simp [h]),
    Q', C.mem_of_eq hQ' (by omega), fun as has => hval as (by omega), fun as has hnz => ?_⟩
  rw [hval as (by omega)]
  exact hgen as has hnz

/-- A constant label supported on the groups of `Lg`. -/
def InSpan (group : Fin e → G) (Lg : List G) (c : Cube e) : Prop :=
  IsConst group c ∧ ∀ i, c i = true → group i ∈ Lg

open Classical in
/-- **One position, all groups**: after one pair operation per group of
`Lg` at the legs `j, j + 1`, the support contains every translate of the
old support by a flip supported on those groups. -/
theorem macro_op {N j : ℕ} (hj : j + 2 ≤ N) :
    ∀ (Lg : List G) {Q : Tensor e}, Q ∈ C.mem N → ∀ (P : List (Cube e) → Prop),
      (∀ x, P x → x.length = N ∧ walshL x Q ≠ 0) →
      ∃ Q' ∈ C.mem N, ∃ ops : List (G × ℕ × ℂ),
        (∀ op ∈ ops, op.2.1 = j ∧ op.2.2 ≠ 1 ∧ op.2.2 ≠ -1) ∧
        (∀ as : List (Cube e), as.length = N →
          walshL as Q' = applyOpsW group ops (fun bs => walshL bs Q) as) ∧
        ∀ x c, P x → InSpan group Lg c → walshL (pairAdd j c x) Q' ≠ 0
  | [], Q, hQ, P, hP => ⟨Q, hQ, [], by simp, fun _ _ => rfl, fun x c hx hc => by
      have hc0 : c = cube0 := by
        funext i
        by_contra h
        have := hc.2 i (by simpa [cube0] using h)
        simp at this
      rw [hc0, pairAdd_cube0 j x (by rw [(hP x hx).1]; exact hj)]
      exact (hP x hx).2⟩
  | g :: Lg, Q, hQ, P, hP => by
    obtain ⟨t, ht1, ht2, Q1, hQ1, hval1, hgrow⟩ := C.generic_step g hj hQ
    let P1 : List (Cube e) → Prop := fun y => P y ∨ ∃ x, P x ∧ y = pairAdd j (groupInd group g) x
    have hP1 : ∀ y, P1 y → y.length = N ∧ walshL y Q1 ≠ 0 := by
      rintro y (hy | ⟨x, hx, rfl⟩)
      · exact ⟨(hP y hy).1, hgrow y (hP y hy).1 (Or.inl (hP y hy).2)⟩
      · have hl := (hP x hx).1
        have hlen : (pairAdd j (groupInd group g) x).length = N := by
          rw [length_pairAdd _ _ _ (by omega), hl]
        refine ⟨hlen, hgrow _ hlen (Or.inr ?_)⟩
        rw [pairAdd_pairAdd _ _ _ _ (by omega), cadd_self, pairAdd_cube0 _ _ (by omega)]
        exact (hP x hx).2
    obtain ⟨Q', hQ', ops, hops, hval, hsupp⟩ := macro_op hj Lg hQ1 P1 hP1
    refine ⟨Q', hQ', (g, j, t) :: ops, ?_, fun as has => ?_, fun x c hx hc => ?_⟩
    · intro op hop
      rcases List.mem_cons.mp hop with rfl | hop
      · exact ⟨rfl, ht1, ht2⟩
      · exact hops op hop
    · rw [hval as has]
      exact applyOpsW_congr group ops (fun op hop => by rw [(hops op hop).1]; exact hj)
        (fun bs hbs => hval1 bs hbs) as has
    · have hl := (hP x hx).1
      by_cases hg : ∃ i, group i = g ∧ c i = true
      · obtain ⟨i0, hi0, hci0⟩ := hg
        have hc' : InSpan group Lg (cadd c (groupInd group g)) := by
          refine ⟨isConst_cadd hc.1 (isConst_groupInd group g), fun i hi => ?_⟩
          by_cases hgi : group i = g
          · have : c i = true := by rw [hc.1 i i0 (hgi.trans hi0.symm)]; exact hci0
            simp [groupInd, hgi, this] at hi
          · have hci : c i = true := by simpa [groupInd, hgi] using hi
            rcases List.mem_cons.mp (hc.2 i hci) with h | h
            · exact absurd h hgi
            · exact h
        have := hsupp (pairAdd j (groupInd group g) x) _ (Or.inr ⟨x, hx, rfl⟩) hc'
        rwa [pairAdd_pairAdd _ _ _ _ (by omega), ← cadd_assoc, cadd_comm (groupInd group g) c,
          cadd_assoc, cadd_self, cadd_cube0] at this
      · push Not at hg
        refine hsupp x c (Or.inl hx) ⟨hc.1, fun i hi => ?_⟩
        rcases List.mem_cons.mp (hc.2 i hi) with h | h
        · exact absurd hi (hg i h)
        · exact h

open Classical in
/-- The list of the groups in use. -/
def groupList (group : Fin e → G) : List G := (Finset.univ.image group).toList

/-- Every constant label lies in the span of the group list. -/
theorem inSpan_groupList {c : Cube e} (hc : IsConst group c) : InSpan group (groupList group) c :=
  ⟨hc, fun i _ => by simp [groupList]⟩

/-- **All adjacent positions**: after the pair operations of every group
at every position of `L`, in order, the support contains every image of
the old support by constant pair flips at those positions. -/
theorem sweep_ops {N : ℕ} :
    ∀ (L : List ℕ), (∀ j ∈ L, j + 2 ≤ N) → ∀ {Q : Tensor e}, Q ∈ C.mem N →
      ∀ (P : List (Cube e) → Prop), (∀ x, P x → x.length = N ∧ walshL x Q ≠ 0) →
      ∃ Q' ∈ C.mem N, ∃ ops : List (G × ℕ × ℂ),
        (∀ op ∈ ops, op.2.1 + 2 ≤ N ∧ op.2.2 ≠ 1 ∧ op.2.2 ≠ -1) ∧
        (∀ as : List (Cube e), as.length = N →
          walshL as Q' = applyOpsW group ops (fun bs => walshL bs Q) as) ∧
        ∀ x (d : ℕ → Cube e), P x → (∀ j, IsConst group (d j)) → walshL (applySeq L d x) Q' ≠ 0
  | [], _, Q, hQ, P, hP => ⟨Q, hQ, [], by simp, fun _ _ => rfl, fun x d hx _ => (hP x hx).2⟩
  | j :: L, hL, Q, hQ, P, hP => by
    have hj := hL j (by simp)
    obtain ⟨Q1, hQ1, ops1, hops1, hval1, hsupp1⟩ := C.macro_op hj (groupList group) hQ P hP
    let P1 : List (Cube e) → Prop := fun y => ∃ x c, P x ∧ IsConst group c ∧ y = pairAdd j c x
    have hP1 : ∀ y, P1 y → y.length = N ∧ walshL y Q1 ≠ 0 := by
      rintro y ⟨x, c, hx, hc, rfl⟩
      exact ⟨by rw [length_pairAdd _ _ _ (by rw [(hP x hx).1]; exact hj), (hP x hx).1],
        hsupp1 x c hx (inSpan_groupList hc)⟩
    obtain ⟨Q', hQ', ops2, hops2, hval2, hsupp2⟩ :=
      sweep_ops L (fun j' hj' => hL j' (by simp [hj'])) hQ1 P1 hP1
    refine ⟨Q', hQ', ops1 ++ ops2, fun op hop => ?_, fun as has => ?_, fun x d hx hd => ?_⟩
    · rcases List.mem_append.mp hop with h | h
      · obtain ⟨h1, h2, h3⟩ := hops1 op h
        exact ⟨by rw [h1]; exact hj, h2, h3⟩
      · exact hops2 op h
    · rw [hval2 as has, applyOpsW_append]
      exact applyOpsW_congr group ops2 (fun op hop => (hops2 op hop).1) (fun bs hbs => hval1 bs hbs)
        as has
    · rw [applySeq_cons]
      exact hsupp2 _ d ⟨x, d j, hx, hd j, rfl⟩ hd

end PlaneClass

/-- Shifting the first entry of a list by `p` shifts its sum by `p`. -/
theorem listSum_shiftFirst (p : Cube e) (b : Cube e) (bs : List (Cube e)) :
    listSum (shiftFirst p (b :: bs)) = cadd p (listSum (b :: bs)) := by
  simp only [shiftFirst, listSum_cons]
  funext i
  simp only [cadd_apply]
  cases b i <;> cases p i <;> simp

namespace PlaneClass

/-- **(Lemma 27.4), normalization.** Every nonzero member `f` of arity
`n + 1` gives a member `Q` whose diagonal is nonzero exactly on the
even tuples of constant labels, with value one at the zero tuple, and
whose transform is a nonzero multiple of the transform of `f` after the
translation of the first label by a constant `p` and finitely many pair
operations `I + t X_j X_{j+1}`, `t ≠ ±1`. -/
theorem normalize_core (n : ℕ) {f : Tensor e} (hf : f ∈ C.mem (n + 1))
    (hnz : ∃ x : Fin (n + 1) → Cube e, f (List.ofFn x) ≠ 0) :
    ∃ Q ∈ C.mem (n + 1),
      (∀ as : List (Cube e), as.length = n + 1 → (∀ x ∈ as, IsConst group x) →
        (walshL as Q ≠ 0 ↔ listSum as = cube0)) ∧
      walshL (List.replicate (n + 1) cube0) Q = 1 ∧
      ∃ (p : Cube e) (ops : List (G × ℕ × ℂ)) (κ : ℂ), IsConst group p ∧ κ ≠ 0 ∧
        (∀ op ∈ ops, op.2.1 + 2 ≤ n + 1 ∧ op.2.2 ≠ 1 ∧ op.2.2 ≠ -1) ∧
        ∀ as : List (Cube e), as.length = n + 1 →
          walshL as Q = κ * applyOpsW group ops (fun bs => walshL (shiftFirst p bs) f) as := by
  classical
  -- a nonzero diagonal entry
  obtain ⟨bits, hbits⟩ := C.exists_const_walsh_core n hf hnz
  set as0 := List.ofFn fun j => constLabel group (bits j) with has0
  have has0nz : walshL as0 f ≠ 0 := by rwa [has0, walshL_ofFn]
  have has0c : ∀ x ∈ as0, IsConst group x := fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact isConst_constLabel group _
  have hlen0 : as0.length = n + 1 := by simp [has0]
  obtain ⟨a0, rest0, has0eq⟩ : ∃ a0 rest0, as0 = a0 :: rest0 := by
    match as0, hlen0 with
    | a0 :: rest0, _ => exact ⟨a0, rest0, rfl⟩
  -- the character of the sum of its labels
  set p := listSum as0 with hp
  have hpc : IsConst group p := isConst_listSum has0c
  have hchar : (fun l => chr p (l.getD 0 cube0)) ∈ C.mem 1 := by
    have hne : as0 ≠ [] := List.ne_nil_of_length_pos (by rw [hlen0]; omega)
    have hsplit := List.dropLast_append_getLast hne
    have := C.unary_char as0.dropLast (as0.getLast hne)
      (f := f) (C.mem_of_eq hf (by simp [hlen0]))
      (fun c hc => has0c c (List.mem_of_mem_dropLast hc)) (by rwa [hsplit])
    rwa [hsplit] at this
  obtain ⟨f1, hf1, hf1val⟩ := C.translate_first p hchar hf
  have hf1eq : ∀ bs : List (Cube e), bs.length = n + 1 →
      walshL bs f1 = walshL (shiftFirst p bs) f := fun bs hbs => by
    match bs, hbs with
    | b :: bs, _ => exact hf1val b bs
  -- the even starting tuple
  set x0 := shiftFirst p as0 with hx0
  have hx0len : x0.length = n + 1 := by
    have := hlen0
    rw [has0eq] at this
    rw [hx0, has0eq]
    simpa [shiftFirst] using this
  have hx0c : ∀ y ∈ x0, IsConst group y := fun y hy => by
    rw [hx0, has0eq] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact isConst_cadd (has0c a0 (by simp [has0eq])) hpc
    · exact has0c y (by simp [has0eq, hy])
  have hx0sum : listSum x0 = cube0 := by
    rw [hx0, has0eq, listSum_shiftFirst, ← has0eq, ← hp, cadd_self]
  have hx0nz : walshL x0 f1 ≠ 0 := by
    rw [hf1eq x0 hx0len, hx0, has0eq]
    simp only [shiftFirst, cadd_assoc, cadd_self, cadd_cube0]
    rwa [← has0eq]
  -- all pair operations
  obtain ⟨Q2, hQ2, ops, hops, hval2, hsupp2⟩ := C.sweep_ops (List.range n)
    (fun j hj => by simp at hj; omega) hf1 (fun x => x = x0)
    (fun x hx => by subst hx; exact ⟨hx0len, hx0nz⟩)
  have heven : ∀ b : List (Cube e), b.length = n + 1 → (∀ y ∈ b, IsConst group y) →
      listSum b = cube0 → walshL b Q2 ≠ 0 := fun b hb hbc hbs => by
    obtain ⟨d, hd, hsw⟩ := exists_sweep x0 b (by rw [hx0len, hb]) hx0c hbc (by rw [hx0sum, hbs])
    rw [← hsw, sweep_eq_applySeq n x0 d hx0len]
    exact hsupp2 x0 d rfl hd
  have hrep : ∀ y ∈ List.replicate (n + 1) (cube0 : Cube e), IsConst group y := fun y hy => by
    rw [List.eq_of_mem_replicate hy]; exact isConst_cube0 group
  have hrepsum : ∀ m : ℕ, listSum (List.replicate m (cube0 : Cube e)) = cube0 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih]
  set κ0 := walshL (List.replicate (n + 1) cube0) Q2 with hκ0def
  have hκ0 : κ0 ≠ 0 := heven _ (by simp) hrep (hrepsum _)
  have hκcoef : κ0⁻¹ ∈ C.coeff :=
    C.coeff.inv_mem (walshL_mem C.coeff _ fun l hl => C.val hQ2 l (by simpa using hl))
  refine ⟨fun l => κ0⁻¹ * Q2 l, C.smul _ hκcoef hQ2, ?_, ?_, p, ops, κ0⁻¹, hpc, inv_ne_zero hκ0,
    hops, fun as has => ?_⟩
  · intro as has hasc
    rw [walshL_mul_left]
    constructor
    · intro hnz'
      -- the last label is the unique even completion
      have hne : as ≠ [] := List.ne_nil_of_length_pos (by rw [has]; omega)
      have hsplit := List.dropLast_append_getLast hne
      set pre := as.dropLast
      set a := as.getLast hne
      have hprec : ∀ c ∈ pre, IsConst group c := fun c hc => hasc c (List.mem_of_mem_dropLast hc)
      have hprelen : pre.length = n := by simp [pre, has]
      obtain ⟨a1, -, huniq⟩ := C.lastLeg_unique pre (C.mem_of_eq hQ2 (by omega)) hprec
      have h1 : walshL (pre ++ [a]) Q2 ≠ 0 := by
        rw [hsplit]; exact right_ne_zero_of_mul hnz'
      have h2 : walshL (pre ++ [listSum pre]) Q2 ≠ 0 := heven _ (by simp [hprelen])
        (fun y hy => by
          rcases List.mem_append.mp hy with hy | hy
          · exact hprec y hy
          · rw [List.mem_singleton.mp hy]; exact isConst_listSum hprec)
        (by simp [listSum_append])
      have := (huniq a h1).trans (huniq _ h2).symm
      rw [← hsplit, listSum_append, this]
      simp
    · intro hs
      exact mul_ne_zero (inv_ne_zero hκ0) (heven as has hasc hs)
  · rw [walshL_mul_left, ← hκ0def, inv_mul_cancel₀ hκ0]
  · rw [walshL_mul_left, hval2 as has]
    congr 1
    exact applyOpsW_congr group ops (fun op hop => (hops op hop).1) hf1eq as has

end PlaneClass

end SymPlGH.Hardness.Sorted.Cycles
