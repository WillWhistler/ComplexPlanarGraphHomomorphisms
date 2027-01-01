module

public import SymPlGH.Decision.Even.CertFamilies

/-!
# The pair tests of an even certificate

Theorem 42.2 (the zero tests are required on those lists, with all pairs for the last
contraction of the output space) with Theorem 41.3. The unit columns of the augmented shape are literal
(`evenAug_mat_unitP`, `evenAug_mat_unitPP`), so a test identity `u† S v = u'† S v'` says that two entries of a
list vector agree, and `W v = W v'` for the row `W = D (X ⊗ Y)` that two of its entries agree. The flat index
of a replica tuple of four digits is its number in `finFunctionFinEquiv`, the first digit least significant
(`finFun_head`, `headIdx_eq`). Hence the test identities give the
flat pair tests of `FlatTests` (`flatTests_of_extra`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Even.Cert

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Even SymPlGH.Decision.Replica
open SymPlGH.Decision.Run SymPlGH.Decision.Arithmetic

variable (s : Shape) (lay : EvenLayout)

/-- The matrices of the shape, the list matrices and the coefficient matrices together have `base3`
    entries. -/
theorem length_prefix3 : (s.mats ++ listMats s lay ++ coefMats s lay).length = base3 s lay := by
  simp [base3, base2, base, matsLen_listMats, coefMats]
  ring

/-- The `a`-th unit slot of the even augmentation is the literal unit column `a` of length `P`. -/
theorem evenAug_getD_unitP {a : ℕ} (ha : a < lay.P) :
    (evenAug s lay).mats.getD (unitP s lay a) (0, 0, none) = (lay.P, 1, some (unitLit lay.P a)) := by
  rw [evenAug_mats, unitP, ← length_prefix3, getD_append_right, unitMats,
    getD_append_left _ _ _ (by simpa using ha)]
  simp [List.getD_eq_getElem?_getD, ha]

/-- The `a`-th pair unit slot of the even augmentation is the literal unit column `a` of length
    `P²`. -/
theorem evenAug_getD_unitPP {a : ℕ} (ha : a < lay.P * lay.P) :
    (evenAug s lay).mats.getD (unitPP s lay a) (0, 0, none) =
      (lay.P * lay.P, 1, some (unitLit (lay.P * lay.P) a)) := by
  rw [evenAug_mats, unitPP, ← length_prefix3, Nat.add_assoc, getD_append_right, unitMats,
    show lay.P + a = ((List.range lay.P).map fun a => (lay.P, 1, some (unitLit lay.P a))).length + a by simp,
    getD_append_right]
  simp [List.getD_eq_getElem?_getD, ha]

variable {s lay}

/-- With literal entries, a slot listed as the literal unit column `a` of length `n` holds that
    column. -/
theorem mat_unitLit {k n a : ℕ} {A : ℕ → FM} {L : List ℝ} (hl : (evenAug s lay).Lits L A)
    (hk : (evenAug s lay).mats.getD k (0, 0, none) = (n, 1, some (unitLit n a))) :
    (evenAug s lay).mat A k = unitCol n a := by
  have hr : (evenAug s lay).rows k = n := by rw [Shape.rows, hk]
  have hc : (evenAug s lay).cols k = 1 := by rw [Shape.cols, hk]
  have hlit : (evenAug s lay).litOf k = some (unitLit n a) := by rw [Shape.litOf, hk]
  funext i j
  simp only [Shape.mat, fbox, hr, hc, unitCol]
  by_cases hij : i < n ∧ j < 1
  · simp only [hij.1, hij.2, and_self, ↓reduceIte]
    rw [(hl k _ hlit i (hr ▸ hij.1) j (hc ▸ hij.2)).2]
    obtain rfl : j = 0 := by omega
    simp only [Shape.lnum, unitLit, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hij.1,
      Option.map_some, Option.getD_some, List.getElem?_cons_zero]
    by_cases hia : i = a
    · subst hia
      simp [NumC.val, CP.eval_int, hij.1]
    · simp [hia, NumC.val, CP.eval_int]
  · simp only [hij, ↓reduceIte]
    split_ifs with h'
    · exact absurd ⟨h'.2.1, by omega⟩ hij
    · rfl

/-- The tuple index of `n + 1` digits adds the new digit times `q^n`. -/
theorem tupIdx_succ (q : ℕ) (f : ℕ → ℕ) (n : ℕ) : tupIdx q f (n + 1) = tupIdx q f n + f n * q ^ n := by
  simp [tupIdx, List.range_succ, List.sum_append]

/-- The tuple index is the sum of the digits times the powers of `q`. -/
theorem tupIdx_eq (q : ℕ) (f : ℕ → ℕ) (n : ℕ) : tupIdx q f n = ∑ i ∈ Finset.range n, f i * q ^ i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tupIdx_succ, ih, Finset.sum_range_succ]

/-- The flat index of the head tuple of four digits, the first digit least significant. -/
theorem finFun_head {q : ℕ} (x y : Fin q) :
    (finFunctionFinEquiv (replicaHead 3 x y) : ℕ) = headIdx q x y := by
  rw [finFunctionFinEquiv_apply, headIdx, tupIdx_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [replicaHead]
  split_ifs <;> rfl

/-- The flat index of the tail tuple of four digits. -/
theorem finFun_tail {q : ℕ} (x y : Fin q) :
    (finFunctionFinEquiv (replicaTail 3 x y) : ℕ) = tailIdx q x y :=
  finFun_head y x

/-- Every quadruple of colours below `q` is listed. -/
theorem mem_quads {a b c e : ℕ} (ha : a < lay.q) (hb : b < lay.q) (hc : c < lay.q) (he : e < lay.q) :
    (a, b, c, e) ∈ quads lay := by
  simp only [quads, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨a, ha, b, hb, c, hc, e, he, rfl⟩

/-- The product of `W` with the unit column `b` has first entry `W 0 b`. -/
theorem fmul_unitCol {r n : ℕ} (hr : 0 < r) (W : FM) {b : ℕ} (hb : b < n) :
    fmul r n 1 W (unitCol n b) 0 0 = W 0 b := by
  simp only [fmul, hr, Nat.zero_lt_one, and_self, ↓reduceIte, unitCol]
  rw [Finset.sum_eq_single b]
  · simp [hb]
  · intro m _ hm; simp [hm]
  · intro h; exact absurd (Finset.mem_range.mpr hb) h

/-- An extra identity whose two sides evaluate to `1 × 1` matrices equates their entries. -/
theorem extra_00 {s' : Shape} {A : ℕ → FM} (hEx : s'.Extra A) {e : List MTok × List MTok} (he : e ∈ s'.extra)
    {F G : FM} (h1 : mres (fOps (s'.mat A)) s'.rows s'.cols e.1 = some (1, 1, F))
    (h2 : mres (fOps (s'.mat A)) s'.rows s'.cols e.2 = some (1, 1, G)) : F 0 0 = G 0 0 := by
  obtain ⟨r, c, F', G', e1, e2, e3⟩ := hEx e he
  rw [h1] at e1; rw [h2] at e2
  simp only [Option.some.injEq, Prod.mk.injEq] at e1 e2
  obtain ⟨rfl, rfl, rfl⟩ := e1
  obtain ⟨-, -, rfl⟩ := e2
  have := congrFun (congrFun e3 0) 0
  simpa [fbox] using this

section Tests

variable {A : ℕ → FM} (M : Model (evenAug s lay) A) (Dt : M.WData)
  (h : EvenFlat M.r M.R M.D) (hP : Dt.P.Unitary M.d) (hE : Dt.E.Isometric M.d)
  (hok : LayOK s lay) (hD : Dt.Matches) (hS : M.SlotsRead) (ht : TrivFlat M.r)
  (hEx : (evenAug s lay).Extra A) {L : List ℝ} (hl : (evenAug s lay).Lits L A)
  (hq : lay.q ^ 4 = lay.kd lay.mk)

include hq in
/-- The head index of a pair of colours is below `P`. -/
theorem headIdx_lt (x y : Fin lay.q) : headIdx lay.q x y < lay.P := by
  rw [← finFun_head, EvenLayout.P, ← hq]; exact Fin.isLt _

include hq in
/-- The tail index of a pair of colours is below `P`. -/
theorem tailIdx_lt (x y : Fin lay.q) : tailIdx lay.q x y < lay.P := by
  rw [← finFun_tail, EvenLayout.P, ← hq]; exact Fin.isLt _

/-- The tuple index of a replica head pair is its head index. -/
theorem tix_head (x y : Fin lay.q) :
    tix (numOf M Dt h hP hE lay) (mkOf M Dt h hP hE hok) (markEquiv M Dt h hP hE lay (mkOf M Dt h hP hE hok) hq)
      (replicaHead 3 x y) = headIdx lay.q x y := finFun_head x y

/-- The tuple index of a replica tail pair is its tail index. -/
theorem tix_tail (x y : Fin lay.q) :
    tix (numOf M Dt h hP hE lay) (mkOf M Dt h hP hE hok) (markEquiv M Dt h hP hE lay (mkOf M Dt h hP hE hok) hq)
      (replicaTail 3 x y) = tailIdx lay.q x y := finFun_tail x y

include hD hS ht hEx hl in
/-- **The flat pair tests of an even certificate** (for Theorem 42.1), from the test identities of its augmented
shape. -/
theorem flatTests_of_extra :
    FlatTests (numOf M Dt h hP hE lay) (mkOf M Dt h hP hE hok) (namesOf M Dt h hP hE)
      (markEquiv M Dt h hP hE lay (mkOf M Dt h hP hE hok) hq) (flatL M Dt h hP hE) (DFof M Dt h hP hE) where
  mark := by
    intro S hS' x₁ x₂ y₁ y₂
    obtain ⟨m, hm, rfl⟩ := mem_flatL M Dt h hP hE hS'
    have hk := keyOf_mem M Dt h hP hE hok (.inr (.inl (some (mkOf M Dt h hP hE hok),
      (namesOf M Dt h hP hE).zero, (namesOf M Dt h hP hE).zero))) rfl
    have hkey : keyOf M Dt h hP hE (.inr (.inl (some (mkOf M Dt h hP hE hok), (namesOf M Dt h hP hE).zero,
      (namesOf M Dt h hP hE).zero))) = (2, lay.mk, [], 0, 0) := rfl
    rw [hkey] at hm hk ⊢
    simp only [tix_head M Dt h hP hE hok hq, tix_tail M Dt h hP hE hok hq]
    have hmw := lt_of_lt_of_le hm (nOf_le_wid hk)
    have hrS : (evenAug s lay).rows (listSlot s lay (2, lay.mk, [], 0, 0) m) = lay.P := by
      rw [evenAug_rows_listSlot s lay hk hmw]; simp [rowsK, dimC]
    have hcS : (evenAug s lay).cols (listSlot s lay (2, lay.mk, [], 0, 0) m) = lay.P := by
      rw [evenAug_cols_listSlot s lay hk hmw]; simp [colsK, EvenLayout.P]
    have hU : ∀ {a}, a < lay.P → (evenAug s lay).rows (unitP s lay a) = lay.P ∧
        (evenAug s lay).cols (unitP s lay a) = 1 ∧ (evenAug s lay).mat A (unitP s lay a) = unitCol lay.P a :=
      fun ha => ⟨by rw [Shape.rows, evenAug_getD_unitP s lay ha], by rw [Shape.cols, evenAug_getD_unitP s lay ha],
        mat_unitLit hl (evenAug_getD_unitP s lay ha)⟩
    have hent : ∀ {a b}, a < lay.P → b < lay.P → mres (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows
        (evenAug s lay).cols (entryToks (unitP s lay a) (listSlot s lay (2, lay.mk, [], 0, 0) m) (unitP s lay b)) =
        some (1, 1, fmul 1 lay.P 1 (fmul 1 lay.P lay.P (fadj lay.P 1 (unitCol lay.P a))
          ((evenAug s lay).mat A (listSlot s lay (2, lay.mk, [], 0, 0) m))) (unitCol lay.P b)) := by
      intro a b ha hb
      rw [mres_entryToks _ _ _ (by rw [(hU ha).1, hrS]) (hU ha).2.1 (by rw [(hU hb).1, hcS]) (hU hb).2.1,
        hcS, hrS, (hU ha).2.2, (hU hb).2.2]
    have hmem : (entryToks (unitP s lay (headIdx lay.q x₂ y₂)) (listSlot s lay (2, lay.mk, [], 0, 0) m)
          (unitP s lay (headIdx lay.q x₁ y₁)),
        entryToks (unitP s lay (tailIdx lay.q x₂ y₂)) (listSlot s lay (2, lay.mk, [], 0, 0) m)
          (unitP s lay (tailIdx lay.q x₁ y₁))) ∈ (evenAug s lay).extra := by
      rw [evenAug_extra]
      refine List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,
        List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩, List.mem_map.mpr ⟨(x₁.val, x₂.val, y₁.val, y₂.val),
        mem_quads x₁.isLt x₂.isLt y₁.isLt y₂.isLt, rfl⟩⟩))
    have e := extra_00 hEx hmem (hent (headIdx_lt hq x₂ y₂) (headIdx_lt hq x₁ y₁))
      (hent (tailIdx_lt hq x₂ y₂) (tailIdx_lt hq x₁ y₁))
    rwa [entryToks_apply (headIdx_lt hq x₂ y₂) (headIdx_lt hq x₁ y₁),
      entryToks_apply (tailIdx_lt hq x₂ y₂) (tailIdx_lt hq x₁ y₁)] at e
  pair := by
    intro i j b hb X hX Y hY x₁ x₂ y₁ y₂
    obtain ⟨mX, hmX, rfl⟩ := mem_flatL M Dt h hP hE hX
    obtain ⟨mY, hmY, rfl⟩ := mem_flatL M Dt h hP hE hY
    obtain ⟨t, htg, hel, ht1, hev⟩ := dec_at M Dt h hP hE hok hD hS ht i j b
    have ht0 : t.1 = 0 := by rw [ht1, hb]; rfl
    have hkX := keyOf_mem M Dt h hP hE hok (.inl (.inl (some (mkOf M Dt h hP hE hok), i))) rfl
    have hkY := keyOf_mem M Dt h hP hE hok (.inl (.inl (some (mkOf M Dt h hP hE hok), j))) rfl
    simp only [tix_head M Dt h hP hE hok hq, tix_tail M Dt h hP hE hok hq]
    have hidx : ∀ {a b : ℕ}, a < lay.P → b < lay.P → a * lay.P + b < lay.P * lay.P := by
      intro a b ha hb; nlinarith
    have hU : ∀ {a}, a < lay.P * lay.P → (evenAug s lay).rows (unitPP s lay a) = lay.P * lay.P ∧
        (evenAug s lay).cols (unitPP s lay a) = 1 ∧ (evenAug s lay).mat A (unitPP s lay a) = unitCol (lay.P * lay.P) a :=
      fun ha => ⟨by rw [Shape.rows, evenAug_getD_unitPP s lay ha], by rw [Shape.cols, evenAug_getD_unitPP s lay ha],
        mat_unitLit hl (evenAug_getD_unitPP s lay ha)⟩
    have hW := Ev.mul hev (Ev.kron (ev_listSlot (A := A) hkX hmX) (ev_listSlot (A := A) hkY hmY)) rfl
    have hval : ∀ {a}, a < lay.P * lay.P → mres (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows
        (evenAug s lay).cols (bin (bin t.2 (bin (slotTok (listSlot s lay (keyOf M Dt h hP hE
          (.inl (.inl (some (mkOf M Dt h hP hE hok), i)))) mX)) (slotTok (listSlot s lay (keyOf M Dt h hP hE
          (.inl (.inl (some (mkOf M Dt h hP hE hok), j)))) mY)) 3) 2) (slotTok (unitPP s lay a)) 2) =
        some (1, 1, fmul 1 (lay.P * lay.P) 1 (fmul 1 (dimC s ((evenAug s lay).ocode i) * dimC s ((evenAug s lay).ocode j))
          (lay.P * lay.P) (DFof M Dt h hP hE i j b)
          (fkron (dimC s ((evenAug s lay).ocode i)) lay.P (dimC s ((evenAug s lay).ocode j)) lay.P
            ((evenAug s lay).mat A (listSlot s lay (keyOf M Dt h hP hE (.inl (.inl (some (mkOf M Dt h hP hE hok), i))))
              mX))
            ((evenAug s lay).mat A (listSlot s lay (keyOf M Dt h hP hE (.inl (.inl (some (mkOf M Dt h hP hE hok), j))))
              mY)))) (unitCol (lay.P * lay.P) a)) := by
      intro a ha
      rw [(Ev.mul hW (ev_slot (unitPP s lay a)) (by rw [(hU ha).1]; rfl)).mres]
      simp only [fOps, (hU ha).2.1, (hU ha).2.2, ht0]
      rfl
    have hmem : (bin (bin t.2 (bin (slotTok (listSlot s lay (keyOf M Dt h hP hE
          (.inl (.inl (some (mkOf M Dt h hP hE hok), i)))) mX)) (slotTok (listSlot s lay (keyOf M Dt h hP hE
          (.inl (.inl (some (mkOf M Dt h hP hE hok), j)))) mY)) 3) 2)
          (slotTok (unitPP s lay (headIdx lay.q x₁ y₁ * lay.P + headIdx lay.q x₂ y₂))) 2,
        bin (bin t.2 (bin (slotTok (listSlot s lay (keyOf M Dt h hP hE
          (.inl (.inl (some (mkOf M Dt h hP hE hok), i)))) mX)) (slotTok (listSlot s lay (keyOf M Dt h hP hE
          (.inl (.inl (some (mkOf M Dt h hP hE hok), j)))) mY)) 3) 2)
          (slotTok (unitPP s lay (tailIdx lay.q x₁ y₁ * lay.P + tailIdx lay.q x₂ y₂))) 2) ∈
        (evenAug s lay).extra := by
      rw [evenAug_extra]
      refine List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(evenAug s lay).ocode i,
        ocode_mem_names i, List.mem_flatMap.mpr ⟨(evenAug s lay).ocode j, ocode_mem_names j,
        List.mem_flatMap.mpr ⟨b.val, List.mem_range.mpr hel, ?_⟩⟩⟩))
      rw [htg, ht0]
      simp only [↓reduceIte]
      exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨mX, List.mem_range.mpr hmX, rfl⟩,
        List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨mY, List.mem_range.mpr hmY, rfl⟩,
        List.mem_map.mpr ⟨(x₁.val, x₂.val, y₁.val, y₂.val), mem_quads x₁.isLt x₂.isLt y₁.isLt y₂.isLt, rfl⟩⟩⟩
    have hh := hidx (headIdx_lt hq x₁ y₁) (headIdx_lt hq x₂ y₂)
    have htl := hidx (tailIdx_lt hq x₁ y₁) (tailIdx_lt hq x₂ y₂)
    have e := extra_00 hEx hmem (hval hh) (hval htl)
    rw [fmul_unitCol Nat.one_pos _ hh, fmul_unitCol Nat.one_pos _ htl] at e
    simp only [hn_n M Dt h hP hE hok, pn_mk]
    exact e

end Tests

end SymPlGH.Decision.Even.Cert
