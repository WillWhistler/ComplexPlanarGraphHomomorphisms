module

public import SymPlGH.Hardness.Sorted.CutMap
public import SymPlGH.Hardness.Sorted.CutWalshParity

/-!
# The cut table as the value of the cut map

In Walsh coordinates the network cut at the link `a` is the cut map
(`PlaneNet.cutCode`) with the Walsh transforms of the constraints at the constraint rows and
the weighted parity tensors at the variable rows (the weight `∏_i s(b, g_i)^{α_i}` at the
target end of every link `b ≠ a`). Its value (`SymPlGH.Geometry.bval`) at the boundary
labels `[β, α]` is the cut table `Net.cutWalsh` at `(α, β)`.

* `listSum_eq_zero_iff`: a sum of labels vanishes exactly when every bit is set an even
  number of times.
* `PlaneNet.prod_rows`: the rows of a rotation system partition the darts.
* `PlaneNet.cutInterior`, `PlaneNet.cutInterior_mem`: the interior tensors are Walsh
  transforms of members.
* `PlaneNet.bval_cut`: the value is the cut table.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.Rows
open SymPlGH.IsingProbes SymPlGH.TwoSorted
open PlanarHom.Boolean (Cube)
open scoped Classical
open SymPlGH.Geometry (ite_of_pos ite_of_neg)

variable {e : ℕ} {G : Type} {group : Fin e → G}

/-- Bit `i` of a sum of labels is the parity of the number of labels with that bit set. -/
theorem listSum_apply_parity (l : List (Cube e)) (i : Fin e) :
    listSum l i = decide (Odd ((l.map fun α => if α i then 1 else 0).sum)) := by
  induction l with
  | nil => simp [cube0]
  | cons α l ih =>
      simp only [listSum_cons, cadd_apply, ih, List.map_cons, List.sum_cons]
      by_cases h : α i
      · rcases Nat.even_or_odd ((l.map fun α => if α i then 1 else 0).sum) with he | ho
        · simp [h, he, Nat.odd_add, Nat.not_odd_iff_even]
        · simp [h, ho, Nat.odd_add, Nat.not_even_iff_odd]
      · simp [h]

/-- A sum of labels is zero exactly when every bit is set in an even number of them. -/
theorem listSum_eq_zero_iff (l : List (Cube e)) :
    listSum l = cube0 ↔ ∀ i, Even ((l.map fun α => if α i then 1 else 0).sum) := by
  constructor
  · intro h i
    have := congrFun h i
    rw [listSum_apply_parity] at this
    simpa [cube0, Nat.not_odd_iff_even] using this
  · intro h
    funext i
    rw [listSum_apply_parity]
    simp [cube0, Nat.not_odd_iff_even, h i]

/-- The weighted product over a mapped row is the product of the tied weights. -/
theorem wprod_map {D : Type} (row : List D) (w : D → G → ℂ) (c : D → Cube e) :
    wprod group (row.map w) (row.map c) = (row.map fun d => tw group (w d) (c d)).prod := by
  induction row with
  | nil => rfl
  | cons d row ih => simp [wprod, ih]

/-- The tied weight with all weights one is one. -/
theorem tw_one (a : Cube e) : tw group (fun _ => (1 : ℂ)) a = 1 := by
  simp [tw]

variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V] [DecidableEq Lk]
variable {N : Net Lk Cn V}

namespace PlaneNet

variable (P : PlaneNet N)

/-- The darts of a row are those hosted at its vertex. -/
theorem toFinset_row (v : Cn ⊕ V) :
    (P.rows.row v).toFinset = Finset.univ.filter fun d => (N.graph.dartPair d).1 = v := by
  ext d
  simp [P.rows.mem]

/-- The rows of a rotation system partition the darts (products). -/
theorem prod_rows {M : Type} [CommMonoid M] (h : Dart Lk → M) :
    ∏ v, ((P.rows.row v).map h).prod = ∏ d, h d := by
  have hv : ∀ v, ((P.rows.row v).map h).prod =
      ∏ d ∈ Finset.univ.filter (fun d => (N.graph.dartPair d).1 = v), h d := fun v => by
    rw [← P.toFinset_row v, List.prod_toFinset _ (P.rows.nodup v)]
  simp only [hv]
  exact Finset.prod_fiberwise Finset.univ (fun d => (N.graph.dartPair d).1) h

/-- The rows of a rotation system partition the darts (sums). -/
theorem sum_row (v : Cn ⊕ V) (f : Dart Lk → ℕ) :
    ((P.rows.row v).map f).sum = ∑ d ∈ Finset.univ.filter (fun d => (N.graph.dartPair d).1 = v), f d := by
  rw [← P.toFinset_row v, List.sum_toFinset _ (P.rows.nodup v)]

end PlaneNet

namespace PlaneNet

variable (P : PlaneNet N) (a : Lk)

/-- The colouring of the cut map from the labels `η` of the links and the label `β` at
the target end of `a`. -/
def cutColour (η : Lk → Cube e) (β : Cube e) : CutDart a → Cube e
  | .inl d => if d.1 = a ∧ d.2 = false then β else η d.1
  | .inr d => if d.val.2 then η a else β

/-- Off the cut link, the cut pairing reverses darts. -/
theorem cutPair_inl_ne {d : Dart Lk} (hd : d.1 ≠ a) :
    cutPair a (.inl d) = .inl (reversePerm Lk d) := by
  change selectedSubdivisionMate _ _ _ _ (.inl d) = _
  rw [selectedSubdivisionMate_old]
  have : ¬ cutTake a d = true := by simpa [cutTake] using hd
  rw [dite_eq_right this]

/-- A selected dart of the cut link is paired with its boundary dart. -/
theorem cutPair_inl_eq {d : Dart Lk} (hd : cutTake a d = true) :
    cutPair a (.inl d) = .inr ⟨d, hd⟩ := by
  change selectedSubdivisionMate _ _ _ _ (.inl d) = _
  rw [selectedSubdivisionMate_old, dite_eq_left hd]

/-- A boundary dart is paired with its selected dart. -/
theorem cutPair_inr (d : SelectedDart (cutTake a)) : cutPair a (.inr d) = .inl d.val := rfl

/-- The cut colouring is consistent with the cut pairing. -/
theorem cutColour_consistent (η : Lk → Cube e) (β : Cube e) (z : CutDart a) :
    cutColour a η β (cutPair a z) = cutColour a η β z := by
  rcases z with ⟨ℓ, b⟩ | d
  · by_cases hℓ : ℓ = a
    · rw [hℓ, cutPair_inl_eq a (d := (a, b)) (by simp [cutTake])]
      cases b <;> simp [cutColour]
    · rw [cutPair_inl_ne a (d := (ℓ, b)) hℓ]
      cases b <;> simp [cutColour, reversePerm, hℓ]
  · rcases mem_selected a d with rfl | rfl <;> simp [cutPair_inr, cutColour, bdSrc, bdTgt]

/-- Every colouring consistent with the cut pairing is a cut colouring. -/
theorem colour_eq_of_consistent {c' : CutDart a → Cube e} (hc : ∀ z, c' (cutPair a z) = c' z) :
    c' = cutColour a (fun ℓ => c' (.inl (ℓ, true))) (c' (.inr (bdTgt a))) := by
  have hsrc : c' (.inr (bdSrc a)) = c' (.inl (a, true)) := by
    have := hc (.inl (a, true))
    rwa [cutPair_inl_eq a (d := (a, true)) (by simp [cutTake])] at this
  have htgt : c' (.inr (bdTgt a)) = c' (.inl (a, false)) := by
    have := hc (.inl (a, false))
    rwa [cutPair_inl_eq a (d := (a, false)) (by simp [cutTake])] at this
  funext z
  rcases z with ⟨ℓ, b⟩ | d
  · by_cases hℓ : ℓ = a
    · rw [hℓ]
      cases b
      · simp [cutColour, htgt]
      · simp [cutColour]
    · cases b
      · have := hc (.inl (ℓ, false))
        rw [cutPair_inl_ne a (d := (ℓ, false)) hℓ] at this
        simp [cutColour, hℓ, reversePerm] at this ⊢
        exact this.symm
      · simp [cutColour, hℓ]
  · rcases mem_selected a d with rfl | rfl
    · simp only [cutColour, bdSrc, ite_true]
      exact hsrc
    · simp [cutColour, bdTgt]

/-- **The consistent colourings of the cut map** with boundary labels `[x, y]` are the
colourings of the links with `η a = y`, the target end of `a` coloured `x`. -/
theorem sum_cutColour (x y : Cube e) (F : (CutDart a → Cube e) → ℂ) :
    (∑ c' : CutDart a → Cube e, if (∀ z, c' (cutPair a z) = c' z) ∧
        [c' (.inr (bdTgt a)), c' (.inr (bdSrc a))] = [x, y] then F c' else 0) =
      ∑ η : Lk → Cube e, if η a = y then F (cutColour a η x) else 0 := by
  have per : ∀ c' : CutDart a → Cube e, (if (∀ z, c' (cutPair a z) = c' z) ∧
      [c' (.inr (bdTgt a)), c' (.inr (bdSrc a))] = [x, y] then F c' else 0) =
      ∑ η : Lk → Cube e, if c' = cutColour a η x ∧ η a = y then F c' else 0 := by
    intro c'
    rw [Finset.sum_eq_single (fun ℓ => c' (.inl (ℓ, true)))]
    · by_cases h : (∀ z, c' (cutPair a z) = c' z) ∧ [c' (.inr (bdTgt a)), c' (.inr (bdSrc a))] = [x, y]
      · obtain ⟨hc, hb⟩ := h
        simp only [List.cons.injEq, and_true] at hb
        have h1 := colour_eq_of_consistent a hc
        rw [hb.1] at h1
        have h2 : c' (.inl (a, true)) = y := by
          have := hc (.inl (a, true))
          rw [cutPair_inl_eq a (d := (a, true)) (by simp [cutTake])] at this
          rw [← this]
          exact hb.2
        rw [ite_of_pos ⟨hc, by rw [hb.1, hb.2]⟩, ite_of_pos ⟨h1, h2⟩]
      · rw [ite_of_neg h, ite_of_neg]
        rintro ⟨h1, h2⟩
        apply h
        rw [h1]
        refine ⟨cutColour_consistent a _ _, ?_⟩
        simp [cutColour, bdSrc, bdTgt, h2]
    · intro η _ hη
      rw [ite_of_neg]
      rintro ⟨h1, -⟩
      apply hη
      funext ℓ
      rw [h1]
      simp [cutColour]
    · simp
  rw [Finset.sum_congr rfl fun c' _ => per c', Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.sum_eq_single (cutColour a η x)]
  · by_cases hy : η a = y
    · rw [ite_of_pos ⟨rfl, hy⟩, ite_of_pos hy]
    · rw [ite_of_neg (fun h => hy h.2), ite_of_neg hy]
  · intro c' _ hc'
    rw [ite_of_neg (fun h => hc' h.1)]
  · simp

variable {C : PlaneClass group} {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
  (hQ : ∀ c, ∃ Q ∈ C.mem (N.ar c), A c = fun α => walshL (List.ofFn α) Q) (s : Lk × G → ℂ)

/-- The weight at a dart: the parameters of `b ≠ a` at the target end of `b`. -/
def cutWeight (d : Dart Lk) : G → ℂ := if d.2 = false ∧ d.1 ≠ a then fun g => s (d.1, g) else fun _ => 1

/-- The tensor at a vertex of the cut map, in Walsh coordinates. -/
def cutTensor : Cn ⊕ V → List (Cube e) → ℂ
  | .inl c => fun l => walshL l (hQ c).choose
  | .inr u => parityW group ((P.rows.row (.inr u)).map (cutWeight a s))

/-- The interior rows of the cut map with their tensors. -/
def cutInterior : List (List (Fin (P.cutCode a).dartCount) × (List (Cube e) → ℂ)) :=
  (Finset.univ.toList : List (Cn ⊕ V)).map fun v => (P.vRow a v, P.cutTensor a hQ s v)

/-- With coefficients in the class, every interior piece of the cut has its Walsh transform in the
    class. -/
theorem cutInterior_mem (hs : ∀ v, s v ∈ C.coeff) :
    ∀ p ∈ P.cutInterior a hQ s, WalshMem C p.1.length p.2 := by
  intro p hp
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
  simp only [vRow, List.length_map]
  rcases v with c | u
  · rw [P.legs c, List.length_ofFn]
    exact ⟨_, (hQ c).choose_spec.1, fun l _ => rfl⟩
  · have := walshMem_parityW C ((P.rows.row (.inr u)).map (cutWeight a s)) (by
      intro t ht g
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
      unfold cutWeight
      split_ifs
      · exact hs _
      · exact C.coeff.one_mem)
    simp only [List.length_map] at this
    exact this

/-- The source end of a link is hosted at its source. -/
theorem host_true (b : Lk) : (N.graph.dartPair (b, true)).1 = N.src b := rfl

/-- The target end of a link is hosted at its target variable. -/
theorem host_false (b : Lk) : (N.graph.dartPair (b, false)).1 = .inr (N.tgt b) := rfl

/-- Every dart in a constraint row is a source end. -/
theorem mem_row_inl {c : Cn} {d : Dart Lk} (hd : d ∈ P.rows.row (.inl c)) : d.2 = true := by
  have h := P.host_of_mem hd
  obtain ⟨b, bb⟩ := d
  cases bb
  · rw [host_false] at h; exact absurd h Sum.inr_ne_inl
  · rfl

/-- The product of the cut tensors at a cut colouring is the weighted indicator of admissibility. -/
theorem prod_cutTensor (η : Lk → Cube e) (x : Cube e) :
    ∏ v, P.cutTensor a hQ s v ((P.rows.row v).map (cutColour a η x ∘ Sum.inl)) =
      if N.VarOKcut a x η then
        (∏ c, A c (η ∘ N.leg c)) * ∏ b, ∏ i, (if b ≠ a ∧ η b i then s (b, group i) else 1) else 0 := by
  set col := cutColour a η x ∘ (Sum.inl : Dart Lk → CutDart a) with hcol
  have colT : ∀ b, col (b, true) = η b := fun b => by simp [hcol, cutColour]
  have colF : ∀ b, col (b, false) = if b = a then x else η b := fun b => by
    by_cases hb : b = a <;> simp [hcol, cutColour, hb]
  rw [Fintype.prod_sum_type]
  have hc : ∀ c, P.cutTensor a hQ s (.inl c) ((P.rows.row (.inl c)).map col) = A c (η ∘ N.leg c) := by
    intro c
    rw [(hQ c).choose_spec.2, P.legs c]
    simp only [cutTensor, List.map_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun k => ?_)
    simp [colT]
  have hu : ∀ u, P.cutTensor a hQ s (.inr u) ((P.rows.row (.inr u)).map col) =
      if listSum ((P.rows.row (.inr u)).map col) = cube0 then
        ((P.rows.row (.inr u)).map fun d => tw group (cutWeight a s d) (col d)).prod else 0 := by
    intro u
    by_cases h : listSum ((P.rows.row (.inr u)).map col) = cube0
    · simp only [cutTensor, parityW, h, ↓reduceIte, wprod_map]
    · simp only [cutTensor, parityW, h, ↓reduceIte]
  simp only [hc, hu]
  rw [Finset.prod_ite_zero]
  -- the parity conditions
  have hpar : (∀ u ∈ (Finset.univ : Finset V),
      listSum ((P.rows.row (.inr u)).map col) = cube0) ↔ N.VarOKcut a x η := by
    simp only [Finset.mem_univ, true_implies, listSum_eq_zero_iff, List.map_map]
    unfold Net.VarOKcut
    refine forall_congr' fun u => forall_congr' fun i => ?_
    rw [P.sum_row, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Function.comp_apply, Fintype.sum_bool, host_true, host_false, colT, colF]
    apply Iff.of_eq
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h1 : N.src b = .inr u <;> by_cases h2 : N.tgt b = u <;>
      by_cases hb : b = a <;> by_cases h3 : η b i <;> by_cases h4 : x i <;>
      simp [h1, h2, hb, h3, h4, add_comm] <;> simp_all
  -- the weights
  have hweight : ∏ u, ((P.rows.row (.inr u)).map fun d => tw group (cutWeight a s d) (col d)).prod =
      ∏ b, ∏ i, (if b ≠ a ∧ η b i then s (b, group i) else 1) := by
    have hall := P.prod_rows fun d => tw group (cutWeight a s d) (col d)
    rw [Fintype.prod_sum_type] at hall
    have hcon : ∀ c, ((P.rows.row (.inl c)).map fun d => tw group (cutWeight a s d) (col d)).prod = 1 := by
      intro c
      refine List.prod_eq_one fun m hm => ?_
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
      have h2 := P.mem_row_inl hd
      have : cutWeight a s d = fun _ => 1 := by simp [cutWeight, h2]
      rw [this, tw_one]
    simp only [hcon, Finset.prod_const_one, one_mul] at hall
    rw [hall, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Fintype.prod_bool]
    have ht : cutWeight a s (b, true) = fun _ => 1 := by simp [cutWeight]
    rw [ht, tw_one, one_mul]
    by_cases hb : b = a
    · have hf : cutWeight a s (b, false) = fun _ => 1 := by simp [cutWeight, hb]
      rw [hf, tw_one]
      simp [hb]
    · have hf : cutWeight a s (b, false) = fun g => s (b, g) := by simp [cutWeight, hb]
      rw [hf, colF, ite_of_neg hb]
      simp [tw, hb]
  rw [mul_ite, mul_zero]
  split_ifs with h1 h2 h2
  · rw [hweight]
  · exact absurd (hpar.mp h1) h2
  · exact absurd (hpar.mpr h2) h1
  · rfl

/-- **The value of the cut map is the cut table.** -/
theorem bval_cut (x y : Cube e) :
    SymPlGH.Geometry.bval (P.cutCode a) (P.bRow a) (P.cutInterior a hQ s) [x, y] =
      N.cutWalsh group A a s y x := by
  unfold SymPlGH.Geometry.bval
  have hsum := Fintype.sum_equiv (Equiv.arrowCongr (P.dname a) (Equiv.refl (Cube e)))
    (fun c' : CutDart a → Cube e => if (∀ z, c' (cutPair a z) = c' z) ∧
        [c' (.inr (bdTgt a)), c' (.inr (bdSrc a))] = [x, y] then
        ∏ v, P.cutTensor a hQ s v ((P.rows.row v).map (c' ∘ Sum.inl)) else 0)
    (fun c : Fin (P.cutCode a).dartCount → Cube e =>
      if (∀ a', c ((P.cutCode a).pairing a') = c a') ∧ ((P.bRow a).map c).reverse = [x, y] then
        ((P.cutInterior a hQ s).map fun p => p.2 (p.1.map c)).prod else 0) (fun c' => ?_)
  · have h2 : (∑ c' : CutDart a → Cube e, if (∀ z, c' (cutPair a z) = c' z) ∧
        [c' (.inr (bdTgt a)), c' (.inr (bdSrc a))] = [x, y] then
        ∏ v, P.cutTensor a hQ s v ((P.rows.row v).map (c' ∘ Sum.inl)) else 0) =
        N.cutWalsh group A a s y x := by
      rw [sum_cutColour]
      unfold Net.cutWalsh
      refine Finset.sum_congr (by convert rfl) fun η _ => ?_
      rw [prod_cutTensor]
      split_ifs <;> first | rfl | (exfalso; tauto) | congr!
    convert hsum.symm.trans h2 using 3
  · have hcons : (∀ a', (Equiv.arrowCongr (P.dname a) (Equiv.refl (Cube e)) c')
        ((P.cutCode a).pairing a') = (Equiv.arrowCongr (P.dname a) (Equiv.refl (Cube e)) c') a') ↔
        ∀ z, c' (cutPair a z) = c' z := by
      constructor
      · intro h z
        have := h (P.dname a z)
        simpa [Equiv.arrowCongr_apply, cutCode_pairing] using this
      · intro h a'
        obtain ⟨z, rfl⟩ := (P.dname a).surjective a'
        simpa [Equiv.arrowCongr_apply, cutCode_pairing] using h z
    have hb : ((P.bRow a).map (Equiv.arrowCongr (P.dname a) (Equiv.refl (Cube e)) c')).reverse =
        [c' (.inr (bdTgt a)), c' (.inr (bdSrc a))] := by
      simp [bRow, Equiv.arrowCongr_apply]
    have hp : ((P.cutInterior a hQ s).map fun p =>
        p.2 (p.1.map (Equiv.arrowCongr (P.dname a) (Equiv.refl (Cube e)) c'))).prod =
        ∏ v, P.cutTensor a hQ s v ((P.rows.row v).map (c' ∘ Sum.inl)) := by
      rw [cutInterior, List.map_map, Finset.prod_map_toList]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [vRow, List.map_map, Function.comp_def, Equiv.arrowCongr_apply]
    split_ifs with h1 h2 h2
    · exact hp.symm
    · exact absurd ⟨hcons.mpr h1.1, hb.trans h1.2⟩ h2
    · exact absurd ⟨hcons.mp h2.1, hb.symm.trans h2.2⟩ h1
    · rfl

end PlaneNet

end SymPlGH.Hardness.Sorted.Cycles
