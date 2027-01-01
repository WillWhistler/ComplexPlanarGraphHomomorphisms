module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotTransport
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.Relabel
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.TerminalSplit
public import SymPlGH.Util.SharedFacts

/-!
# Reordering the positions of a word by a graded permutation

See Section 15.

For an order `π` of the positions of a word `u`, the reorder matrix `R` sends the basis vector with
index list `y` to the basis vector of the relabelled word with index list `y ∘ π`, with the Koszul
sign `(-1)^{kz(y, π)}` (`reorderMat`).

* `reorderMat_unitary`: `R` is unitary.
* `embedH_apply`: the entries of a graded embedding.
* `reorder_embedH`: `R` carries the graded embedding at the position `i` to the graded embedding at
  the position of `i` in the order `π` (`kz_bump`: changing the parity at one position changes the
  Koszul exponent by the parities of the positions inverted with it).
* `reorderMat_apply_vec`: a vector is recovered from its reordering with the Koszul sign.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix Koszul
open scoped Kronecker
open GradedDensity (SpinIdx idxList tot)

variable {S : SiteAlphabet}

/-! ### A Koszul exponent with one parity changed -/

/-- Changing the parity at one position by `e` changes the sum of the earlier cross terms by `q x ·
    e`. -/
theorem sum_bump (q : ℕ → ZMod 2) (e : ZMod 2) (i x : ℕ) : ∀ l : List ℕ, l.Nodup → i ∈ l →
    (l.map fun y => if y < x then q x * (if y = i then q y + e else q y) else 0).sum =
      (l.map fun y => if y < x then q x * q y else 0).sum + (if i < x then q x * e else 0)
  | [], _, h => absurd h (List.not_mem_nil)
  | y :: l, nd, h => by
    rw [List.nodup_cons] at nd
    simp only [List.map_cons, List.sum_cons]
    by_cases hy : y = i
    · subst hy
      have hrest : (l.map fun z => if z < x then q x * (if z = y then q z + e else q z) else 0) =
          l.map fun z => if z < x then q x * q z else 0 := by
        refine List.map_congr_left fun z hz => ?_
        have hzy : z ≠ y := fun h => nd.1 (h ▸ hz)
        simp [hzy]
      rw [hrest]
      by_cases hyx : y < x
      · simp [hyx]; ring
      · simp [hyx]
    · have hi : i ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hy
        · exact h
      rw [sum_bump q e i x l nd.2 hi]
      simp only [hy, ite_false]
      ring

/-- **Changing the parity at one position** changes the Koszul exponent of an order by the
parities of the positions inverted with it: those before it in the order plus those below it. -/
theorem kz_bump (q : ℕ → ZMod 2) (e : ZMod 2) (i : ℕ) : ∀ l : List ℕ, l.Nodup → i ∈ l →
    kz (fun k => if k = i then q k + e else q k) l + kz q l =
      e * (((l.take (l.idxOf i)).map q).sum + (l.map fun k => if k < i then q k else 0).sum)
  | [], _, h => absurd h (List.not_mem_nil)
  | x :: l, nd, h => by
    rw [List.nodup_cons] at nd
    have two : ∀ z : ZMod 2, z + z = 0 := by decide
    by_cases hx : x = i
    · subst hx
      have hcongr : kz (fun k => if k = x then q k + e else q k) l = kz q l := by
        apply kz_congr
        intro y hy
        have : y ≠ x := fun h => nd.1 (h ▸ hy)
        simp [this]
      have hsum : (l.map fun y => if y < x then (q x + e) * (if y = x then q y + e else q y)
            else 0).sum + (l.map fun y => if y < x then q x * q y else 0).sum =
          e * (l.map fun y => if y < x then q y else 0).sum := by
        rw [← List.sum_map_add, ← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun y hy => ?_
        have hyx : y ≠ x := fun h => nd.1 (h ▸ hy)
        by_cases h1 : y < x
        · simp only [h1, hyx, ite_true, ite_false]
          rw [show (q x + e) * q y + q x * q y = e * q y + (q x * q y + q x * q y) by ring, two,
            add_zero]
        · simp [h1]
      have e1 : kz (fun k => if k = x then q k + e else q k) (x :: l) =
          (l.map fun y => if y < x then (q x + e) * (if y = x then q y + e else q y) else 0).sum +
            kz (fun k => if k = x then q k + e else q k) l := by simp [kz]
      have e2 : kz q (x :: l) = (l.map fun y => if y < x then q x * q y else 0).sum + kz q l := rfl
      rw [e1, e2, hcongr, List.idxOf_cons_self, List.take_zero, List.map_cons, List.sum_cons]
      simp only [List.map_nil, List.sum_nil, lt_irrefl, ite_false, zero_add]
      rw [show (l.map fun y => if y < x then (q x + e) * (if y = x then q y + e else q y)
            else 0).sum + kz q l + ((l.map fun y => if y < x then q x * q y else 0).sum + kz q l) =
          ((l.map fun y => if y < x then (q x + e) * (if y = x then q y + e else q y)
            else 0).sum + (l.map fun y => if y < x then q x * q y else 0).sum) +
            (kz q l + kz q l) by ring, hsum, two, add_zero]
    · have hi : i ∈ l := (List.mem_cons.mp h).resolve_left (Ne.symm hx)
      have ih := kz_bump q e i l nd.2 hi
      have hb := sum_bump q e i x l nd.2 hi
      have e1 : kz (fun k => if k = i then q k + e else q k) (x :: l) =
          (l.map fun y => if y < x then q x * (if y = i then q y + e else q y) else 0).sum +
            kz (fun k => if k = i then q k + e else q k) l := by simp [kz, hx]
      have e2 : kz q (x :: l) = (l.map fun y => if y < x then q x * q y else 0).sum + kz q l := rfl
      have hidx : (x :: l).idxOf i = l.idxOf i + 1 := List.idxOf_cons_ne l hx
      rw [e1, e2, hb, hidx, List.take_succ_cons, List.map_cons, List.sum_cons, List.map_cons,
        List.sum_cons]
      generalize (l.map fun y => if y < x then q x * q y else 0).sum = A
      generalize kz (fun k => if k = i then q k + e else q k) l = KQ at ih ⊢
      generalize kz q l = Kq at ih ⊢
      generalize ((l.take (l.idxOf i)).map q).sum = T at ih ⊢
      generalize (l.map fun k => if k < i then q k else 0).sum = F' at ih ⊢
      rcases lt_or_gt_of_ne hx with h1 | h1
      · simp only [h1, not_lt.mpr h1.le, ite_true, ite_false]
        rw [show A + 0 + KQ + (A + Kq) = (KQ + Kq) + (A + A) by ring, two, add_zero, ih,
          show e * (q x + T + (q x + F')) = e * (T + F') + e * (q x + q x) by ring, two, mul_zero,
          add_zero]
      · simp only [h1, not_lt.mpr h1.le, ite_true, ite_false]
        rw [show A + q x * e + KQ + (A + Kq) = q x * e + (KQ + Kq) + (A + A) by ring, two,
          add_zero, ih]
        ring

/-! ### Entries of a graded embedding -/

/-- An `if` with a true condition is its first branch. -/
alias ite_of := SymPlGH.Shared.ite_of_2

/-- An `if` with a false condition is its second branch. -/
alias ite_of_not := SymPlGH.Shared.ite_of_not_2

/-- The parity of the positions before `i` of a list of basis indices. -/
def strL (u : List (Fin S.types)) (l : List ℕ) (i : ℕ) : ZMod 2 :=
  ((List.range i).map (parL u l)).sum

/-- The letter parity of `f :: u` at `k + 1` is that of `u` at `k`. -/
theorem parL_cons_succ (f : Fin S.types) (u : List (Fin S.types)) (a : ℕ) (l : List ℕ) (k : ℕ) :
    parL (f :: u) (a :: l) (k + 1) = parL u l k := by
  simp [parL]

/-- The letter parity of `f :: u` at `0` is the parity of the first letter. -/
theorem parL_cons_zero (f : Fin S.types) (u : List (Fin S.types)) (a : ℕ) (l : List ℕ) :
    parL (f :: u) (a :: l) 0 = S.parity f a := by
  simp [parL]

/-- The string parity of `f :: u` at `a :: l` at the shifted position `i + 1` is the parity of `f`
    at `a` plus the string parity of `u` at `l` at `i`. -/
theorem strL_cons_succ (f : Fin S.types) (u : List (Fin S.types)) (a : ℕ) (l : List ℕ) (i : ℕ) :
    strL (f :: u) (a :: l) (i + 1) = S.parity f a + strL u l i := by
  unfold strL
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, parL_cons_zero]
  congr 2
  exact List.map_congr_left fun k _ => parL_cons_succ f u a l k

/-- Lists of equal length with equal entries are equal. -/
theorem list_eq_of_getD {l l' : List ℕ} (h : l.length = l'.length)
    (h' : ∀ k, l.getD k 0 = l'.getD k 0) : l = l' := by
  apply List.ext_getElem h
  intro k h1 h2
  have := h' k
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

/-- The index list of an index of `f :: u`. -/
theorem idxList_cons {f : Fin S.types} {u : List (Fin S.types)} (a : SpinIdx S (f :: u)) :
    idxList a = a.1.val :: idxList a.2 := rfl

open Classical in
/-- **The entries of a graded embedding**: the indices agree off `i`, the entry of `x` at `i`, and
the sign of the parities before `i` to the power `e`. -/
theorem embedH_apply (e : ZMod 2) (x : ℕ → ℕ → ℂ) : ∀ (u : List (Fin S.types)) (i : ℕ),
    i < u.length → ∀ a b : SpinIdx S u, embedH u i e x a b =
      if (∀ k, k ≠ i → (idxList a).getD k 0 = (idxList b).getD k 0) then
        x ((idxList a).getD i 0) ((idxList b).getD i 0) *
          Algebra.Super.sgn (e * strL u (idxList a) i)
      else 0
  | [], _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | f :: u, 0, _, a, b => by
    have hiff : (∀ k, k ≠ 0 → (idxList a).getD k 0 = (idxList b).getD k 0) ↔ a.2 = b.2 := by
      constructor
      · intro h
        apply idxList_injective
        apply list_eq_of_getD (by rw [length_idxList, length_idxList])
        intro k
        have := h (k + 1) (Nat.succ_ne_zero k)
        rwa [idxList_cons a, idxList_cons b, List.getD_cons_succ, List.getD_cons_succ] at this
      · intro h k hk
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [idxList_cons a, idxList_cons b, List.getD_cons_succ, List.getD_cons_succ, h]
    change x a.1.val b.1.val * (if a.2 = b.2 then 1 else 0) = _
    by_cases h : a.2 = b.2
    · rw [ite_of (hiff.mpr h)]
      simp [h, strL, idxList_cons, Algebra.Super.sgn_zero]
    · rw [ite_of_not (fun h' => h (hiff.mp h'))]
      simp [h]
  | f :: u, i + 1, hi, a, b => by
    have ih := embedH_apply e x u i (by simpa using hi) a.2 b.2
    change (if a.1 = b.1 then Algebra.Super.sgn (e * S.parity f a.1.val) else 0) *
      embedH u i e x a.2 b.2 = _
    rw [ih]
    have hiff : (∀ k, k ≠ i + 1 → (idxList a).getD k 0 = (idxList b).getD k 0) ↔
        (a.1 = b.1 ∧ ∀ k, k ≠ i → (idxList a.2).getD k 0 = (idxList b.2).getD k 0) := by
      constructor
      · intro h
        refine ⟨Fin.ext ?_, fun k hk => ?_⟩
        · have := h 0 (by omega)
          simpa [idxList_cons a, idxList_cons b] using this
        · have := h (k + 1) (by omega)
          rwa [idxList_cons a, idxList_cons b, List.getD_cons_succ, List.getD_cons_succ] at this
      · rintro ⟨h1, h2⟩ k hk
        cases k with
        | zero => simp [idxList_cons a, idxList_cons b, h1]
        | succ k =>
          rw [idxList_cons a, idxList_cons b, List.getD_cons_succ, List.getD_cons_succ]
          exact h2 k (by omega)
    by_cases h1 : a.1 = b.1
    · by_cases h2 : ∀ k, k ≠ i → (idxList a.2).getD k 0 = (idxList b.2).getD k 0
      · rw [ite_of (hiff.mpr ⟨h1, h2⟩), ite_of h1, ite_of h2, idxList_cons a, idxList_cons b,
          List.getD_cons_succ, List.getD_cons_succ, strL_cons_succ, mul_add, Algebra.Super.sgn_add]
        ring
      · rw [ite_of_not (fun h' => h2 (hiff.mp h').2), ite_of_not h2]
        simp
    · rw [ite_of_not (fun h' => h1 (hiff.mp h').1), ite_of_not h1]
      simp

/-! ### Index tuples and valid lists -/

/-- The index list of a spin index is a valid assignment. -/
theorem idxList_mem : ∀ {u : List (Fin S.types)} (a : SpinIdx S u), idxList a ∈ Factor.validLists u
  | [], _ => by rw [Factor.mem_validLists]; simp [idxList]
  | f :: u, a => by
    have ih := (Factor.mem_validLists u _).mp (idxList_mem a.2)
    rw [Factor.mem_validLists]
    refine ⟨by simp [idxList_cons, ih.1], fun j hj ht => ?_⟩
    cases j with
    | zero => simp [idxList_cons]
    | succ j =>
      have := ih.2 j (by simpa [idxList_cons] using hj) (by simpa using ht)
      simpa [idxList_cons] using this

/-- Every valid assignment is the index list of a spin index. -/
theorem exists_of_mem {u : List (Fin S.types)} {l : List ℕ} (h : l ∈ Factor.validLists u) :
    ∃ a : SpinIdx S u, idxList a = l :=
  Doubling.exists_idxList u l (validLetters_of_mem u l h)

variable {u : List (Fin S.types)} {π : List ℕ}

/-- Unrelabelling the relabelled letters recovers a valid list. -/
theorem unrel_rel (hπ : π.Perm (List.range u.length)) {y : List ℕ} (hy : y ∈ Factor.validLists u) :
    unrelabelLetters π u.length (relabelLetters π y) = y := by
  have hm := (Factor.mem_validLists u y).mp hy
  apply List.ext_getElem
  · simp [unrelabelLetters, hm.1]
  · intro p h1 h2
    have hp : p < u.length := by simpa [unrelabelLetters] using h1
    simp only [unrelabelLetters, List.getElem_map, List.getElem_range]
    rw [relabelLetters_getD hπ hp, List.getD_eq_getElem _ _ h2]

/-- Relabelling the unrelabelled letters recovers a valid list of the relabelled word. -/
theorem rel_unrel (hπ : π.Perm (List.range u.length)) {z : List ℕ}
    (hz : z ∈ Factor.validLists (relabelWord π u)) :
    relabelLetters π (unrelabelLetters π u.length z) = z := by
  have hm := (Factor.mem_validLists _ z).mp hz
  have hlen : π.length = u.length := by rw [hπ.length_eq, List.length_range]
  apply List.ext_getElem
  · simp [relabelLetters, hm.1, length_relabelWord hπ, hlen]
  · intro i h1 h2
    have hi : i < π.length := by simpa [relabelLetters] using h1
    have hp : π[i] < u.length := (mem_order hπ).mp (List.getElem_mem hi)
    simp only [relabelLetters, List.getElem_map, unrelabelLetters]
    rw [List.getD_eq_getElem _ _ (by simpa using hp)]
    simp only [List.getElem_map, List.getElem_range]
    rw [(hπ.nodup_iff.mpr List.nodup_range).idxOf_getElem, List.getD_eq_getElem _ _ h2]

/-- The index tuple of the original word with a given relabelled index tuple. -/
def unrelI (hπ : π.Perm (List.range u.length)) (z : SpinIdx S (relabelWord π u)) : SpinIdx S u :=
  (exists_of_mem (unrelabelLetters_mem hπ (idxList_mem z))).choose

/-- The entries of the unrelabelled index are the unrelabelled letters. -/
theorem idxList_unrelI (hπ : π.Perm (List.range u.length)) (z : SpinIdx S (relabelWord π u)) :
    idxList (unrelI hπ z) = unrelabelLetters π u.length (idxList z) :=
  (exists_of_mem (unrelabelLetters_mem hπ (idxList_mem z))).choose_spec

/-- Relabelling the unrelabelled index returns the index. -/
theorem rel_unrelI (hπ : π.Perm (List.range u.length)) (z : SpinIdx S (relabelWord π u)) :
    relabelLetters π (idxList (unrelI hπ z)) = idxList z := by
  rw [idxList_unrelI, rel_unrel hπ (idxList_mem z)]

/-- An index is the relabelling of `y` exactly when `y` is its unrelabelling. -/
theorem rel_iff (hπ : π.Perm (List.range u.length)) (z : SpinIdx S (relabelWord π u))
    (y : SpinIdx S u) : idxList z = relabelLetters π (idxList y) ↔ y = unrelI hπ z := by
  constructor
  · intro h
    apply idxList_injective
    rw [idxList_unrelI, h, unrel_rel hπ (idxList_mem y)]
  · rintro rfl
    rw [rel_unrelI]

/-- Unrelabelling is injective. -/
theorem unrelI_injective (hπ : π.Perm (List.range u.length)) {z z' : SpinIdx S (relabelWord π u)}
    (h : unrelI hπ z = unrelI hπ z') : z = z' := by
  apply idxList_injective
  rw [← rel_unrelI hπ z, ← rel_unrelI hπ z', h]

/-- Unrelabelling is surjective. -/
theorem exists_unrelI (hπ : π.Perm (List.range u.length)) (y : SpinIdx S u) :
    ∃ z, unrelI hπ z = y := by
  obtain ⟨z, hz⟩ := exists_of_mem (relabelLetters_mem hπ (idxList_mem y))
  exact ⟨z, ((rel_iff hπ z y).mp hz).symm⟩

/-! ### The reorder matrix -/

/-- The Koszul sign of an index tuple in the order `π`. -/
def kzSign (π : List ℕ) (u : List (Fin S.types)) (y : SpinIdx S u) : ℂ :=
  Algebra.Super.sgn (kz (parL u (idxList y)) π)

/-- The Koszul sign squares to one. -/
theorem kzSign_mul_self (y : SpinIdx S u) : kzSign π u y * kzSign π u y = 1 :=
  Algebra.Super.sgn_mul_self _

/-- The Koszul sign of a reordering is real. -/
theorem star_kzSign (y : SpinIdx S u) : star (kzSign π u y) = kzSign π u y :=
  Algebra.Super.star_sgn _

/-- **The reorder matrix** of the order `π`: the basis vector `y` goes to the relabelled basis
vector with the Koszul sign of `y` in the order `π`. -/
def reorderMat (π : List ℕ) (u : List (Fin S.types)) :
    Matrix (SpinIdx S (relabelWord π u)) (SpinIdx S u) ℂ :=
  fun z y => if idxList z = relabelLetters π (idxList y) then kzSign π u y else 0

/-- Entries of the reordering matrix: the Koszul sign at the unrelabelled index and zero elsewhere. -/
theorem reorderMat_apply (hπ : π.Perm (List.range u.length)) (z : SpinIdx S (relabelWord π u))
    (y : SpinIdx S u) : reorderMat π u z y = if y = unrelI hπ z then kzSign π u y else 0 := by
  unfold reorderMat
  by_cases h : y = unrelI hπ z
  · rw [ite_of ((rel_iff hπ z y).mpr h), ite_of h]
  · rw [ite_of_not (fun h' => h ((rel_iff hπ z y).mp h')), ite_of_not h]

/-- **The reorder matrix is unitary.** -/
theorem reorderMat_unitary (hπ : π.Perm (List.range u.length)) :
    (reorderMat π u)ᴴ * reorderMat π u = 1 ∧ reorderMat π u * (reorderMat π u)ᴴ = 1 := by
  constructor
  · ext y y'
    obtain ⟨z0, hz0⟩ := exists_unrelI hπ y
    rw [Matrix.mul_apply, Finset.sum_eq_single z0]
    · simp only [conjTranspose_apply, reorderMat_apply hπ, ← hz0, ite_true, star_kzSign,
        Matrix.one_apply]
      by_cases h : unrelI hπ z0 = y'
      · subst h; rw [ite_of rfl, ite_of rfl, kzSign_mul_self]
      · rw [ite_of_not (Ne.symm h), ite_of_not h, mul_zero]
    · intro z _ hz
      simp only [conjTranspose_apply, reorderMat_apply hπ]
      rw [ite_of_not (fun h => hz (unrelI_injective hπ (h.symm.trans hz0.symm) |>.symm |> fun e => e.symm)),
        star_zero, zero_mul]
    · simp
  · ext z z'
    rw [Matrix.mul_apply, Finset.sum_eq_single (unrelI hπ z)]
    · simp only [conjTranspose_apply, reorderMat_apply hπ, ite_true, Matrix.one_apply]
      by_cases h : z = z'
      · subst h; rw [ite_of rfl, ite_of rfl, star_kzSign, kzSign_mul_self]
      · rw [ite_of_not (fun h' => h (unrelI_injective hπ h')), ite_of_not h, star_zero, mul_zero]
    · intro y _ hy
      simp only [reorderMat_apply hπ]
      rw [ite_of_not hy, zero_mul]
    · simp

/-- Entries of an operator conjugated by the reordering matrix. -/
theorem reorderMat_conj_apply (hπ : π.Perm (List.range u.length)) (M : Matrix (SpinIdx S u) (SpinIdx S u) ℂ)
    (z z' : SpinIdx S (relabelWord π u)) :
    (reorderMat π u * M * (reorderMat π u)ᴴ) z z' =
      kzSign π u (unrelI hπ z) * M (unrelI hπ z) (unrelI hπ z') * kzSign π u (unrelI hπ z') := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (unrelI hπ z')]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (unrelI hπ z)]
    · simp only [conjTranspose_apply, reorderMat_apply hπ, ite_true, star_kzSign]
    · intro y _ hy
      rw [reorderMat_apply hπ, ite_of_not hy, zero_mul]
    · simp
  · intro y _ hy
    rw [conjTranspose_apply, reorderMat_apply hπ, ite_of_not hy, star_zero, mul_zero]
  · simp

/-! ### Graded embeddings under reordering -/

/-- For `i ≤ n`, summing over `k < n` the values `q k` cut off at `k < i` gives the sum of `q k`
    over `k < i`. -/
theorem sum_ite_range (q : ℕ → ZMod 2) (i : ℕ) : ∀ n, i ≤ n →
    ((List.range n).map fun k => if k < i then q k else 0).sum = ((List.range i).map q).sum
  | n, h => by
    induction n with
    | zero =>
      have : i = 0 := by omega
      subst this; rfl
    | succ n ih =>
      rcases Nat.lt_or_ge n i with hn | hn
      · have : i = n + 1 := by omega
        subst this
        congr 1
        exact List.map_congr_left fun k hk => by simp [List.mem_range.mp hk]
      · rw [List.range_succ, List.map_append, List.sum_append, ih hn]
        simp [not_lt.mpr hn]

/-- Mapping `q` over the first `j` entries of `π` is mapping `k ↦ q (π.getD k 0)` over the
    positions `k < j`. -/
theorem map_take_eq (q : ℕ → ZMod 2) (π : List ℕ) (j : ℕ) (hj : j ≤ π.length) :
    (π.take j).map q = (List.range j).map fun k => q (π.getD k 0) := by
  apply List.ext_getElem
  · simp [hj]
  · intro k h1 h2
    have hk : k < j := by simpa using h2
    simp only [List.getElem_map, List.getElem_take, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by omega)]

/-- **A graded embedding reordered** is the graded embedding at the new position. -/
theorem reorder_embedH (hπ : π.Perm (List.range u.length)) (e : ZMod 2) (x : ℕ → ℕ → ℂ) (i : ℕ)
    (hi : i < u.length) (hx : SlotHom u[i] e x) :
    reorderMat π u * embedH u i e x * (reorderMat π u)ᴴ =
      embedH (relabelWord π u) (π.idxOf i) e x := by
  classical
  have hlen : π.length = u.length := by rw [hπ.length_eq, List.length_range]
  have hnd : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
  have hiπ : i ∈ π := (mem_order hπ).mpr hi
  have hj : π.idxOf i < (relabelWord π u).length := by
    rw [length_relabelWord hπ]; exact idxOf_lt hπ hi
  ext z z'
  rw [reorderMat_conj_apply hπ, embedH_apply e x u i hi, embedH_apply e x _ _ hj,
    ← rel_unrelI hπ z, ← rel_unrelI hπ z']
  set y := unrelI hπ z
  set y' := unrelI hπ z'
  have hY := (Factor.mem_validLists u _).mp (idxList_mem y)
  have hY' := (Factor.mem_validLists u _).mp (idxList_mem y')
  have hgetD : ∀ (l : List ℕ), l ∈ Factor.validLists u →
      (relabelLetters π l).getD (π.idxOf i) 0 = l.getD i 0 := fun l _ => relabelLetters_getD hπ hi
  -- the two agreement conditions
  have hagree : (∀ k, k ≠ i → (idxList y).getD k 0 = (idxList y').getD k 0) ↔
      (∀ k, k ≠ π.idxOf i → (relabelLetters π (idxList y)).getD k 0 =
        (relabelLetters π (idxList y')).getD k 0) := by
    constructor
    · intro h k hk
      by_cases hkl : k < π.length
      · have hp : π[k] < u.length := (mem_order hπ).mp (List.getElem_mem hkl)
        have hik : π[k] ≠ i := by
          intro e'; apply hk; rw [← e', hnd.idxOf_getElem]
        have e1 := relabelLetters_getD hπ (y := idxList y) hp
        have e2 := relabelLetters_getD hπ (y := idxList y') hp
        rw [hnd.idxOf_getElem] at e1 e2
        rw [e1, e2, h _ hik]
      · rw [List.getD_eq_default _ _ (by simp [relabelLetters]; omega),
          List.getD_eq_default _ _ (by simp [relabelLetters]; omega)]
    · intro h k hk
      by_cases hku : k < u.length
      · have hne : π.idxOf k ≠ π.idxOf i := by
          intro e'
          apply hk
          rw [← getElem_idxOf hπ hku, ← getElem_idxOf hπ hi]
          simp only [e']
        rw [← relabelLetters_getD hπ (y := idxList y) hku,
          ← relabelLetters_getD hπ (y := idxList y') hku, h _ hne]
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  by_cases hA : ∀ k, k ≠ i → (idxList y).getD k 0 = (idxList y').getD k 0
  · rw [ite_of hA, ite_of (hagree.mp hA), hgetD _ (idxList_mem y), hgetD _ (idxList_mem y')]
    by_cases hx0 : x ((idxList y).getD i 0) ((idxList y').getD i 0) = 0
    · rw [hx0]; ring
    · -- the parities at `i`
      have hyi : (idxList y).getD i 0 < S.spin u[i] := by
        rw [List.getD_eq_getElem _ _ (by rw [hY.1]; exact hi)]; exact hY.2 i _ hi
      have hyi' : (idxList y').getD i 0 < S.spin u[i] := by
        rw [List.getD_eq_getElem _ _ (by rw [hY'.1]; exact hi)]; exact hY'.2 i _ hi
      have hpar := hx ⟨_, hyi⟩ ⟨_, hyi'⟩ hx0
      simp only at hpar
      set q := parL u (idxList y)
      have hq' : ∀ k ∈ π, parL u (idxList y') k = (fun k => if k = i then q k + e else q k) k := by
        intro k _
        by_cases hki : k = i
        · subst hki
          simp only [ite_true, q, parL, hi, ↓reduceDIte]
          have two : ∀ z : ZMod 2, z + z = 0 := by decide
          rw [← hpar, ← add_assoc, two, zero_add]
        · simp only [hki, ite_false, q, parL]
          rw [hA k hki]
      have hk := kz_bump q e i π hnd hiπ
      -- the sums
      have hS1 : (π.map fun k => if k < i then q k else 0).sum = strL u (idxList y) i := by
        rw [(hπ.map _).sum_eq, sum_ite_range q i u.length hi.le]; rfl
      have hS2 : ((π.take (π.idxOf i)).map q).sum =
          strL (relabelWord π u) (relabelLetters π (idxList y)) (π.idxOf i) := by
        rw [map_take_eq q π _ (by rw [hlen]; exact (idxOf_lt hπ hi).le), strL]
        congr 1
        refine List.map_congr_left fun k hk' => ?_
        have hkj : k < π.idxOf i := List.mem_range.mp hk'
        have hkl : k < π.length := lt_of_lt_of_le hkj (by rw [hlen]; exact (idxOf_lt hπ hi).le)
        have hp : π[k] < u.length := (mem_order hπ).mp (List.getElem_mem hkl)
        have := parL_relabel hπ (idxList y) hp
        rw [hnd.idxOf_getElem] at this
        rw [List.getD_eq_getElem _ _ hkl, this]
      rw [hS1, hS2] at hk
      unfold kzSign
      have two : ∀ z : ZMod 2, z + z = 0 := by decide
      rw [show (x ((idxList y).getD i 0) ((idxList y').getD i 0) *
            Algebra.Super.sgn (e * strL u (idxList y) i)) = x ((idxList y).getD i 0)
            ((idxList y').getD i 0) * Algebra.Super.sgn (e * strL u (idxList y) i) from rfl]
      calc Algebra.Super.sgn (kz q π) * (x ((idxList y).getD i 0) ((idxList y').getD i 0) *
              Algebra.Super.sgn (e * strL u (idxList y) i)) *
            Algebra.Super.sgn (kz (parL u (idxList y')) π)
          = x ((idxList y).getD i 0) ((idxList y').getD i 0) *
              Algebra.Super.sgn ((kz (fun k => if k = i then q k + e else q k) π + kz q π) +
                e * strL u (idxList y) i) := by
            rw [kz_congr hq', Algebra.Super.sgn_add, Algebra.Super.sgn_add]; ring
        _ = _ := by
            rw [hk, show e * (strL (relabelWord π u) (relabelLetters π (idxList y)) (π.idxOf i) +
                strL u (idxList y) i) + e * strL u (idxList y) i =
                e * strL (relabelWord π u) (relabelLetters π (idxList y)) (π.idxOf i) +
                  e * (strL u (idxList y) i + strL u (idxList y) i) by ring, two, mul_zero, add_zero]
  · rw [ite_of_not hA, ite_of_not (fun h => hA (hagree.mpr h))]
    ring

/-- A vector is its reordering read back with the Koszul sign. -/
theorem reorderMat_apply_vec (hπ : π.Perm (List.range u.length)) (v : SpinIdx S u → ℂ)
    (z : SpinIdx S (relabelWord π u)) :
    (reorderMat π u *ᵥ v) z = kzSign π u (unrelI hπ z) * v (unrelI hπ z) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (unrelI hπ z)]
  · rw [reorderMat_apply hπ, ite_of rfl]
  · intro y _ hy; rw [reorderMat_apply hπ, ite_of_not hy, zero_mul]
  · simp

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
