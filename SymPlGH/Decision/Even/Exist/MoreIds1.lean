module

public import SymPlGH.Decision.Even.CertMoreSound

@[expose] public section

attribute [local simp] Function.swap

/-!
# The identities of the passages, of `H` and of the crossing from their laws

Theorem 42.1, test 2, read in the converse direction (Theorem 42.2: the individual local tests are verified at
these data). Each identity of an even certificate is a pair of token expressions;
when the laws it encodes hold, both sides evaluate, at the same size, to matrices agreeing in the box
(`pairAt_of_ev`). This gives the magic identities of a passage from its magic laws (`magicIds_of_laws`), the mate
identities from the mate law (`mateIds_of_laws`), the Hadamard identities of `H` (`hadIds_of_laws`) and the
crossing identities (`crossIds_of_laws`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert Finset
open SymPlGH.Record.Direct

variable {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-- **An identity holds** when its two sides evaluate at one size to matrices that agree in the box. -/
theorem pairAt_of_ev {e : List MTok × List MTok} {r c : ℕ} {F G : FM}
    (h1 : Ev (fOps mat) rows cols e.1 (r, c, F)) (h2 : Ev (fOps mat) rows cols e.2 (r, c, G))
    (h : ∀ i < r, ∀ j < c, F i j = G i j) : PairAt mat rows cols e := by
  refine ⟨r, c, F, G, h1.mres, h2.mres, ?_⟩
  funext i j
  simp only [fbox]
  split_ifs with hij
  · exact h i hij.1 j hij.2
  · rfl

/-- Every block of a passage matrix is boxed to size `d × d`. -/
theorem boxed_blockOf (P : FM) (q d j i : ℕ) : Boxed d d (blockOf P q d j i) := fun x y hxy => by
  simp [blockOf, hxy]

/-! ### The magic identities -/

/-- **The magic identities of a passage from its magic laws.** -/
theorem magicIds_of_laws {d p q : ℕ} {u : ℕ → ℕ}
    (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (hp : rows p = d * q ∧ cols p = q * d) (hm : MagicAt q d (passBlock (mat p) q d)) :
    ∀ e ∈ magicIds d p q u, PairAt mat rows cols e := by
  have ev : ∀ j i, j < q → i < q → Ev (fOps mat) rows cols (bT d p u j i) (d, d, blockOf (mat p) q d j i) :=
    fun j i hj hi => ev_blockToks hj hi (hu j hj) (hu i hi) hp
  have hB : ∀ j i, j < q → i < q → ∀ a b, blockOf (mat p) q d j i a b = passBlock (mat p) q d j i a b :=
    fun j i hj hi a b => (passBlock_eq hj hi a b).symm
  have prod : ∀ j i k l, j < q → i < q → k < q → l < q → ∀ a b, a < d → b < d →
      fmul d d d (blockOf (mat p) q d j i) (blockOf (mat p) q d k l) a b =
        ∑ c : Fin d, passBlock (mat p) q d j i a c * passBlock (mat p) q d k l c b := by
    intro j i k l hj hi hk hl a b ha hb
    rw [fmul_entry ha hb]
    exact Finset.sum_congr rfl fun c _ => by rw [hB j i hj hi, hB k l hk hl]
  intro e he
  unfold magicIds at he
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 he
      obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
      have hj' := List.mem_range.1 hj
      have hi' := List.mem_range.1 hi
      rcases List.mem_append.1 he with he | he
      · rcases List.mem_cons.1 he with rfl | he
        · refine pairAt_of_ev (Ev.mul (ev j i hj' hi') (ev j i hj' hi') rfl) (ev j i hj' hi') fun a ha b hb => ?_
          show fmul d d d _ _ a b = _
          rw [prod j i j i hj' hi' hj' hi' a b ha hb, hm.idempotent j i hj' hi' a b ha hb, hB j i hj' hi']
        · rw [List.mem_singleton] at he
          subst he
          refine pairAt_of_ev (Ev.adj (ev j i hj' hi')) (ev j i hj' hi') fun a ha b hb => ?_
          show fadj d d _ a b = _
          simp only [fadj, ha, hb, and_self, ↓reduceIte]
          rw [hB j i hj' hi', hB j i hj' hi', hm.selfAdjoint]
      · obtain ⟨k, hk, he⟩ := List.mem_flatMap.1 he
        have hk' := List.mem_range.1 hk
        rcases List.mem_append.1 he with he | he
        · split_ifs at he with hjk
          · exact absurd he List.not_mem_nil
          · rw [List.mem_singleton] at he
            subst he
            have hX := Ev.mul (ev j i hj' hi') (ev k i hk' hi') rfl
            refine pairAt_of_ev (Ev.add hX hX rfl rfl) hX fun a ha b hb => ?_
            have h0 : fmul d d d (blockOf (mat p) q d j i) (blockOf (mat p) q d k i) a b = 0 := by
              rw [prod j i k i hj' hi' hk' hi' a b ha hb]
              exact hm.orthogonal j k i hj' hk' hi' hjk a b ha hb
            show fbox d d (fmul d d d _ _ + fmul d d d _ _) a b = fmul d d d _ _ a b
            simp only [fbox, ha, hb, and_self, ↓reduceIte, Pi.add_apply, h0, add_zero]
        · split_ifs at he with hik
          · exact absurd he List.not_mem_nil
          · rw [List.mem_singleton] at he
            subst he
            have hX := Ev.mul (ev j i hj' hi') (ev j k hj' hk') rfl
            refine pairAt_of_ev (Ev.add hX hX rfl rfl) hX fun a ha b hb => ?_
            have h0 : fmul d d d (blockOf (mat p) q d j i) (blockOf (mat p) q d j k) a b = 0 := by
              rw [prod j i j k hj' hi' hj' hk' a b ha hb, hm.rowOrthogonal j i k hj' hi' hk' a b ha hb,
                ite_eq_right hik]
            show fbox d d (fmul d d d _ _ + fmul d d d _ _) a b = fmul d d d _ _ a b
            simp only [fbox, ha, hb, and_self, ↓reduceIte, Pi.add_apply, h0, add_zero]
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
      have hi' := List.mem_range.1 hi
      have hs := ev_sumToks (o := fOps mat) (rows := rows) (cols := cols) (fun _ _ _ _ => rfl)
        (T := fun j => bT d p u j i) (F := fun j => blockOf (mat p) q d j i) (fun j => boxed_blockOf _ _ _ _ _)
        (List.range q) (by simp only [ne_eq, List.range_eq_nil]; omega)
        (fun j hj => ev j i (List.mem_range.1 hj) hi')
      refine pairAt_of_ev hs (ev_id d) fun a ha b hb => ?_
      show ((List.range q).map fun j => blockOf (mat p) q d j i).sum a b = fid d a b
      rw [list_sum_apply, sum_range_fin, fid_entry ha, ← hm.column i hi' a b ha hb]
      exact Finset.sum_congr rfl fun j _ => hB j i j.isLt hi' a b
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    have hj' := List.mem_range.1 hj
    have hs := ev_sumToks (o := fOps mat) (rows := rows) (cols := cols) (fun _ _ _ _ => rfl)
      (T := fun i => bT d p u j i) (F := fun i => blockOf (mat p) q d j i) (fun i => boxed_blockOf _ _ _ _ _)
      (List.range q) (by simp only [ne_eq, List.range_eq_nil]; omega)
      (fun i hi => ev j i hj' (List.mem_range.1 hi))
    refine pairAt_of_ev hs (ev_id d) fun a ha b hb => ?_
    show ((List.range q).map fun i => blockOf (mat p) q d j i).sum a b = fid d a b
    rw [list_sum_apply, sum_range_fin, fid_entry ha, ← hm.row j hj' a b ha hb]
    exact Finset.sum_congr rfl fun i _ => hB j i hj' i.isLt a b

/-! ### The mate identities -/

/-- **The mate identities from the mate law.** -/
theorem mateIds_of_laws {d P Q q : ℕ} {u w : ℕ → ℕ}
    (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (hw : ∀ a < d, rows (w a) = d ∧ cols (w a) = 1 ∧ mat (w a) = unitCol d a)
    (hP : rows P = d * q ∧ cols P = q * d) (hQ : rows Q = d * q ∧ cols Q = q * d)
    (hm : ∀ j i a b, passBlock (mat Q) q d j i a b = passBlock (mat P) q d i j b a) :
    ∀ e ∈ mateIds d P Q q u w, PairAt mat rows cols e := by
  intro e he
  obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 he
  obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
  obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
  rw [List.mem_range] at hj hi ha hb
  have eQ := ev_entryToks ⟨(hw a ha).1, (hw a ha).2.1⟩ (ev_blockToks hj hi (hu j hj) (hu i hi) hQ)
    ⟨(hw b hb).1, (hw b hb).2.1⟩
  have eP := ev_entryToks ⟨(hw b hb).1, (hw b hb).2.1⟩ (ev_blockToks hi hj (hu i hi) (hu j hj) hP)
    ⟨(hw a ha).1, (hw a ha).2.1⟩
  refine pairAt_of_ev eQ eP fun x hx y hy => ?_
  obtain rfl : x = 0 := Nat.lt_one_iff.mp hx
  obtain rfl : y = 0 := Nat.lt_one_iff.mp hy
  rw [(hw a ha).2.2, (hw b hb).2.2, entryToks_apply ha hb, entryToks_apply hb ha, ← passBlock_eq hj hi,
    ← passBlock_eq hi hj]
  exact hm j i a b

/-! ### The Hadamard and crossing identities -/

/-- **The Hadamard identities of the slot `H` from the Hadamard property.** -/
theorem hadIds_of_laws {q H : ℕ} {u : ℕ → ℕ} (hq : 0 < q)
    (hu : ∀ a < q, rows (u a) = q ∧ cols (u a) = 1 ∧ mat (u a) = unitCol q a) (hH : rows H = q ∧ cols H = q)
    (hh : (hadOf q (mat H)).IsHadamard) : ∀ e ∈ hadIds q H u, PairAt mat rows cols e := by
  have eH := ev_slotH (mat := mat) (rows := rows) (cols := cols) hH
  have eA := ev_adjH (mat := mat) (rows := rows) (cols := cols) hH
  have eI := ev_copiesToks (mat := mat) (rows := rows) (cols := cols) hq (boxed_fid q) (ev_id q)
  have entry : ∀ i j : Fin q, mat H i j * star (mat H i j) = 1 := by
    intro i j
    have := (Unitary.mem_iff.1 (hh.apply_mem i j)).2
    simpa [hadOf] using this
  intro e he
  unfold hadIds at he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    rw [List.mem_range] at hi hj
    obtain ⟨Y1, e1, -, v1⟩ := ev_entX hu eH hi hj
    obtain ⟨Y2, e2, -, v2⟩ := ev_entX hu eA hj hi
    refine pairAt_of_ev (Ev.mul e1 e2 rfl) (ev_id 1) fun x hx y hy => ?_
    obtain rfl : x = 0 := Nat.lt_one_iff.mp hx
    obtain rfl : y = 0 := Nat.lt_one_iff.mp hy
    show fmul 1 1 1 Y1 Y2 0 0 = fid 1 0 0
    rw [fmul11, v1, v2, show fid 1 0 0 = 1 by simp [fid]]
    simp only [fadj, hj, hi, and_self, ↓reduceIte]
    exact entry ⟨i, hi⟩ ⟨j, hj⟩
  · have prodEq : ∀ (F G : FM), (∀ a < q, ∀ b < q, ∑ k : Fin q, F a k * G k b = if a = b then (q : ℂ) else 0) →
        ∀ a < q, ∀ b < q, fmul q q q F G a b = ((q : ℂ) • fid q) a b := by
      intro F G hFG a ha b hb
      rw [fmul_entry ha hb, hFG a ha b hb]
      simp only [Pi.smul_apply, smul_eq_mul, fid_entry ha, mul_ite, mul_one, mul_zero]
    rcases List.mem_cons.1 he with rfl | he
    · refine pairAt_of_ev (Ev.mul eH eA rfl) eI (prodEq _ _ fun a ha b hb => ?_)
      have := congrFun (congrFun hh.mul_conjTranspose ⟨a, ha⟩) ⟨b, hb⟩
      simp only [hadOf, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.card_fin,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Fin.mk.injEq] at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [fadj, k.isLt, hb]
    · rw [List.mem_singleton] at he
      subst he
      refine pairAt_of_ev (Ev.mul eA eH rfl) eI (prodEq _ _ fun a ha b hb => ?_)
      have := congrFun (congrFun hh.conjTranspose_mul ⟨a, ha⟩) ⟨b, hb⟩
      simp only [hadOf, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.card_fin,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Fin.mk.injEq] at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [fadj, k.isLt, ha]

/-- **The crossing identities of the slot `S` from the crossing of the two shores.** -/
theorem crossIds_of_laws {q H S : ℕ} {u v : ℕ → ℕ} (hq : 0 < q)
    (hu : ∀ a < q, rows (u a) = q ∧ cols (u a) = 1 ∧ mat (u a) = unitCol q a)
    (hv : ∀ a < q * q, rows (v a) = q * q ∧ cols (v a) = 1 ∧ mat (v a) = unitCol (q * q) a)
    (hH : rows H = q ∧ cols H = q) (hS : rows S = q * q ∧ cols S = q * q)
    (hc : ∀ f c y x, f < q → c < q → y < q → x < q →
      mat S (f * q + c) (y * q + x) = crossingEntry (hadOf q (mat H)) f c y x) :
    ∀ e ∈ crossIds q H S u v, PairAt mat rows cols e := by
  intro e he
  obtain ⟨f, hf, he⟩ := List.mem_flatMap.1 he
  obtain ⟨c, hc', he⟩ := List.mem_flatMap.1 he
  obtain ⟨y, hy, he⟩ := List.mem_flatMap.1 he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  rw [List.mem_range] at hf hc' hy hx
  have eH := ev_slotH (mat := mat) (rows := rows) (cols := cols) hH
  have eA := ev_adjH (mat := mat) (rows := rows) (cols := cols) hH
  have hr : f * q + c < q * q := by nlinarith
  have hcol : y * q + x < q * q := by nlinarith
  obtain ⟨Y, eY', bY, hY⟩ := ev_entX hv (ev_slotH (mat := mat) (rows := rows) (cols := cols) hS) hr hcol
  have eY : Ev (fOps mat) rows cols (entS v S (f * q + c) (y * q + x)) (1, 1, Y) := eY'
  obtain ⟨A1, e1, -, v1⟩ := ev_entX hu eH hx hc'
  obtain ⟨A2, e2, -, v2⟩ := ev_entX hu eA hc' hf
  obtain ⟨A3, e3, -, v3⟩ := ev_entX hu eA hy hx
  obtain ⟨A4, e4, -, v4⟩ := ev_entX hu eH hf hy
  refine pairAt_of_ev (ev_copiesToks hq bY eY) (Ev.mul (Ev.mul (Ev.mul e1 e2 rfl) e3 rfl) e4 rfl)
    fun i hi j hj => ?_
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  show ((q : ℂ) • Y) 0 0 = fmul 1 1 1 (fmul 1 1 1 (fmul 1 1 1 A1 A2) A3) A4 0 0
  rw [fmul11, fmul11, fmul11, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, hY, v1, v2, v3, v4,
    hc f c y x hf hc' hy hx]
  simp only [fadj, hf, hc', hx, hy, and_self, ↓reduceIte]
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [crossingEntry, natEntry, hadOf, Matrix.of_apply, hx, hc', hf, hy, and_self, dite_true]
  field_simp

end SymPlGH.Decision.Even.Exist
