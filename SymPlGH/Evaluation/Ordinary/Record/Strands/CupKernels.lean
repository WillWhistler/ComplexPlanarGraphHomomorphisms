module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PureCups
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ListKernels

/-!
# The kernels of the letter cups on strand lists

See Lemma 17.27.

* The nested identity cups of `k` strands create exactly the words whose first half is the reverse of the second
  (`run_cupsAt_delta`).
* The **transition inversion** `jinv` of strand coordinates sends `(g, i)` to `(g⁻¹, i)` and fixes the ghosts; it is
  an involution (`jinv_jinv`).
* The pure cup of a letter over a support, read on strand lists (`pureCupK`), is the identity cup after the
  inversion of the dual half, restricted to letter halves in the support (`pureCupK_append`, `pureCupK_append_kern`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-- Unfolding nested cups on the right. -/
theorem cupsAt_succ_right (q k : ℕ) :
    cupsAt (K := K) (d := d) q (k + 1) = cupsAt q k ++ [Move.cup (q + k) 1] := by
  simp [cupsAt, List.range_succ]

/-- Unfolding nested cups at position zero. -/
theorem cupsAt_zero_succ (k : ℕ) :
    cupsAt (K := K) (d := d) 0 (k + 1) = cupsAt 0 k ++ [Move.cup k 1] := by
  rw [cupsAt_succ_right, Nat.zero_add]

/-- Taking one more entry appends it. -/
theorem take_succ_eq_append {α : Type} (w : List α) (k : ℕ) (hk : k < w.length) :
    w.take (k + 1) = w.take k ++ [w[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  rfl

/-- **The nested identity cups** create the words of length `2 k` whose first half is the reverse of the second. -/
theorem run_cupsAt_delta : ∀ (k : ℕ) (w : List (Fin d)),
    run par (cupsAt 0 k) (delta (K := K) []) w =
      if w.length = 2 * k ∧ w.take k = (w.drop k).reverse then 1 else 0
  | 0, w => by
    show delta (K := K) [] w = _
    simp only [delta, Nat.mul_zero, List.take_zero, List.drop_zero, List.length_eq_zero_iff]
    by_cases h : w = []
    · subst h; simp
    · have h' : ¬ (w = [] ∧ ([] : List (Fin d)) = w.reverse) := fun h' => h h'.1
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]
  | k + 1, w => by
    rw [cupsAt_zero_succ, run_append]
    show step par (Move.cup k 1) (run par (cupsAt 0 k) (delta [])) w = _
    simp only [step]
    by_cases hw : k + 1 < w.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hw), run_cupsAt_delta k, Matrix.one_apply]
      have hlen : (eraseTwo w k).length = w.length - 2 := length_eraseTwo w hw
      have htk : (eraseTwo w k).take k = w.take k := by
        simp only [eraseTwo]
        exact List.take_left' (by simp; omega)
      have hdk : (eraseTwo w k).drop k = w.drop (k + 2) := by
        simp only [eraseTwo]
        exact List.drop_left' (by simp; omega)
      rw [hlen, htk, hdk]
      have hk' : k < w.length := by omega
      have hat : at' w (k + 1) = w[k + 1] ∧ at' w k = w[k] := by
        constructor <;> simp [at', List.getD_eq_getElem?_getD, hw, hk']
      rw [hat.1, hat.2]
      have key : (w[k + 1] = w[k] ∧ w.length - 2 = 2 * k ∧ w.take k = (w.drop (k + 2)).reverse) ↔
          (w.length = 2 * (k + 1) ∧ w.take (k + 1) = (w.drop (k + 1)).reverse) := by
        rw [take_succ_eq_append w k hk', List.drop_eq_getElem_cons hw, List.reverse_cons]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨by omega, ?_⟩
          rw [h3, h1]
        · rintro ⟨h1, h2⟩
          have hl : (w.take k).length = ((w.drop (k + 2)).reverse).length := by simp; omega
          obtain ⟨h3, h4⟩ := List.append_inj h2 hl
          refine ⟨?_, by omega, h3⟩
          simp only [List.cons.injEq, and_true] at h4
          exact h4.symm
      by_cases hc : w.length = 2 * (k + 1) ∧ w.take (k + 1) = (w.drop (k + 1)).reverse
      · obtain ⟨h1, h2, h3⟩ := key.2 hc
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true ⟨h2, h3⟩),
          ite_eq_left_of_eq_true _ _ (eq_true hc), one_mul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        by_cases h1 : w[k + 1] = w[k]
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), one_mul]
          exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hc (key.1 ⟨h1, h⟩))
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
      symm
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hw (by omega))

end Strand

namespace Ribbon

section Inversion

variable {G : Type} [_root_.Group G] [DecidableEq G] {k sd : ℕ} (crd : G × Fin k ↪ Fin sd)

/-- **The transition inversion of strand coordinates**: `(g, i)` goes to `(g⁻¹, i)`; a ghost stays. -/
def jinv (c : Fin sd) : Fin sd :=
  match dec crd c with
  | some p => crd (p.1⁻¹, p.2)
  | none => c

/-- The coordinate inversion inverts the group component. -/
theorem jinv_crd (g : G) (i : Fin k) : jinv crd (crd (g, i)) = crd (g⁻¹, i) := by
  simp [jinv, dec_crd]

/-- Coordinate inversion is an involution. -/
theorem jinv_jinv (c : Fin sd) : jinv crd (jinv crd c) = c := by
  rcases h : dec crd c with _ | ⟨g, i⟩
  · simp [jinv, h]
  · have hc : crd (g, i) = c := (dec_eq_some crd).1 h
    subst hc
    rw [jinv_crd, jinv_crd, inv_inv]

/-- Coordinate inversion is involutive. -/
theorem jinv_involutive : Function.Involutive (jinv crd) := jinv_jinv crd

/-- Inverting coordinates twice gives them back. -/
theorem map_jinv_map_jinv (l : List (Fin sd)) : (l.map (jinv crd)).map (jinv crd) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun c _ => jinv_jinv crd c

end Inversion

section PureKernel

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) (s : Fin T.letters → ℕ)
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (S : ∀ x : CompiledLetter N, G → (Fin (s (ρ.letter x)) → Fin k) → Prop) {sd : ℕ} [NeZero sd]
  (crd : G × Fin k ↪ Fin sd) {K : Type} [CommRing K]

/-- **A letter half in the support**: the strand list of a coordinate of `x` at a transition with a tuple of the
support `S x`. -/
def InCup (x : CompiledLetter N) (c : List (Fin sd)) : Prop :=
  ∃ h ι, S x h ι ∧ c = List.ofFn fun j => crd (h, ι j)

open Classical in
/-- **The pure cup of a letter on strand lists.** -/
def pureCupK (x : CompiledLetter N) (ys xs : List (Fin sd)) : K :=
  if xs = [] ∧ ∃ h ι, S x h ι ∧
      ys = List.ofFn (fun j => crd (h⁻¹, ι (cupRevIdx ρ s hsd x j))) ++ List.ofFn (fun j => crd (h, ι j)) then 1 else 0

/-- The strand list of a two-letter index. -/
theorem toListS_pair (a b : Fin T.letters) (y : WordIdx (strandDim (d := sd) s) [a, b]) :
    toListS s [a, b] y = digits s a y.1 ++ digits s b y.2.1 := by
  simp [toListS]

/-- **The pure cup is its list kernel.** -/
theorem pureCupMat_eq (x : CompiledLetter N)
    (y : WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
    (c : WordIdx (strandDim (d := sd) s) ([] : List (Fin T.letters))) :
    pureCupMat ρ s hsd S crd (K := K) x y c =
      pureCupK ρ s hsd S crd x (toListS s _ y) (toListS s ([] : List (Fin T.letters)) c) := by
  classical
  unfold pureCupMat pureCupK
  rw [toListS_pair]
  have hiff : (∃ h ι, S x h ι ∧ y.2.1 = trCoord crd h ι ∧ y.1 = trCoord crd h⁻¹ (ι ∘ cupRevIdx ρ s hsd x)) ↔
      (toListS s ([] : List (Fin T.letters)) c = [] ∧ ∃ h ι, S x h ι ∧
        digits s (ρ.letter (CompiledLetter.dualL x)) y.1 ++ digits s (ρ.letter x) y.2.1 =
          List.ofFn (fun j => crd (h⁻¹, ι (cupRevIdx ρ s hsd x j))) ++ List.ofFn (fun j => crd (h, ι j))) := by
    constructor
    · rintro ⟨h, ι, hc, e1, e2⟩
      refine ⟨rfl, h, ι, hc, ?_⟩
      rw [e1, e2, digits_trCoord, digits_trCoord]
      rfl
    · rintro ⟨-, h, ι, hc, e⟩
      have hl : (digits s (ρ.letter (CompiledLetter.dualL x)) y.1).length =
          (List.ofFn (fun j => crd (h⁻¹, ι (cupRevIdx ρ s hsd x j)))).length := by
        rw [length_digits, List.length_ofFn]
      obtain ⟨e1, e2⟩ := List.append_inj e hl
      refine ⟨h, ι, hc, ?_, ?_⟩
      · apply digits_injective s (ρ.letter x)
        rw [e2, digits_trCoord]
      · apply digits_injective s (ρ.letter (CompiledLetter.dualL x))
        rw [e1, digits_trCoord]
        rfl
  by_cases hc : ∃ h ι, S x h ι ∧ y.2.1 = trCoord crd h ι ∧ y.1 = trCoord crd h⁻¹ (ι ∘ cupRevIdx ρ s hsd x)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true (hiff.1 hc))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false fun h => hc (hiff.2 h))]

/-- The reversed cup index on inverted coordinates. -/
theorem ofFn_cupRevIdx_jinv (x : CompiledLetter N) (h : G) (ι : Fin (s (ρ.letter x)) → Fin k) :
    (List.ofFn (fun j => crd (h⁻¹, ι (cupRevIdx ρ s hsd x j)))).map (jinv crd) =
      (List.ofFn fun j => crd (h, ι j)).reverse := by
  apply List.ext_getElem
  · simp [hsd x]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, jinv_crd, inv_inv]
    congr 3

open Classical in
/-- **The pure cup on strand lists** is the identity cup after the inversion of the dual half, restricted to a
letter half in the support. -/
theorem pureCupK_append (x : CompiledLetter N) (a c : List (Fin sd))
    (ha : a.length = s (ρ.letter (CompiledLetter.dualL x))) :
    pureCupK ρ s hsd S crd (K := K) x (a ++ c) [] =
      if InCup ρ s S crd x c ∧ a.map (jinv crd) = c.reverse then 1 else 0 := by
  classical
  unfold pureCupK
  have hiff : (([] : List (Fin sd)) = [] ∧ ∃ h ι, S x h ι ∧
      a ++ c = List.ofFn (fun j => crd (h⁻¹, ι (cupRevIdx ρ s hsd x j))) ++ List.ofFn (fun j => crd (h, ι j))) ↔
      (InCup ρ s S crd x c ∧ a.map (jinv crd) = c.reverse) := by
    constructor
    · rintro ⟨-, h, ι, hsupp, e⟩
      have hl : a.length = (List.ofFn (fun j => crd (h⁻¹, ι (cupRevIdx ρ s hsd x j)))).length := by
        rw [ha, List.length_ofFn]
      obtain ⟨e1, e2⟩ := List.append_inj e hl
      refine ⟨⟨h, ι, hsupp, e2⟩, ?_⟩
      rw [e1, e2, ofFn_cupRevIdx_jinv]
    · rintro ⟨⟨h, ι, hsupp, e2⟩, e1⟩
      refine ⟨rfl, h, ι, hsupp, ?_⟩
      have e1' : a = (List.ofFn (fun j => crd (h⁻¹, ι (cupRevIdx ρ s hsd x j)))) := by
        rw [← map_jinv_map_jinv crd a, e1, e2, ← ofFn_cupRevIdx_jinv ρ s hsd crd x h ι, map_jinv_map_jinv]
      rw [e1', e2]
  by_cases hcnd : InCup ρ s S crd x c ∧ a.map (jinv crd) = c.reverse
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 hcnd)), ite_eq_left_of_eq_true _ _ (eq_true hcnd)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hcnd (hiff.1 h)),
      ite_eq_right_of_eq_false _ _ (eq_false hcnd)]

end PureKernel

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
