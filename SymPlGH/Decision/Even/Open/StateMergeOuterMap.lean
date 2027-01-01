module

public import SymPlGH.Decision.Even.Open.StateMergeOuter
public import SymPlGH.Decision.Even.Open.StateM2Outer
public import SymPlGH.Decision.Even.Open.LPRegion

/-!
# The outer map after the merge of a white bigon

Theorems 14.10 and 42.1, on the open state: when the face beyond the stem of the
deleted `P` is outer, the outer reading after the merge replaces the second sides of the stack by the first side of
the root strip of `x`, away from the marks (`MergeData.outer_replace`). The outer map after the merge is then plane
(`MergeData.mg_outer_ok`): on two pieces it is the composite of the old outer map with the old map of the disk
(`OState.mgCompose_mem`); on one piece it is the composite of the map of the interval holding the replaced block,
beside the map of the other interval (`OState.mgCompose_mul`, `OState.mgCompose_mul'`, the cases of the kernel
composites `kernelCompose_mul`, `kernelCompose_mul'`). The legs read by the outer
region are distinct (`StateInv.outer_legs_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### Assignments of concatenated names -/

/-- Assigning an appended name list is assigning the first part and then the second. -/
theorem assign_append (b : ℕ → ℕ) : ∀ (ns₁ ns₂ l₁ l₂ : List ℕ), l₁.length = ns₁.length →
    assign b (ns₁ ++ ns₂) (l₁ ++ l₂) = assign (assign b ns₁ l₁) ns₂ l₂
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | n :: ns₁, ns₂, x :: l₁, l₂, h => by
      simp only [List.cons_append, assign]
      exact assign_append _ ns₁ ns₂ l₁ l₂ (by simpa using h)

/-- The names of a list read their indices whatever the base. -/
theorem assign_base_indep : ∀ (b₁ b₂ : ℕ → ℕ) (ns l : List ℕ) {n : ℕ}, n ∈ ns → l.length = ns.length →
    assign b₁ ns l n = assign b₂ ns l n
  | _, _, [], _, _, h, _ => absurd h List.not_mem_nil
  | _, _, _ :: _, [], _, _, h => by simp at h
  | b₁, b₂, m :: ns, x :: l, n, h, hl => by
      simp only [assign]
      by_cases hn : n ∈ ns
      · exact assign_base_indep _ _ ns l hn (by simpa using hl)
      · rw [assign_of_not_mem _ ns l hn, assign_of_not_mem _ ns l hn, (List.mem_cons.mp h).resolve_right hn,
          Function.update_self, Function.update_self]

/-! ### A kernel read in place of named indices -/

/-- **A map reading a kernel in place of the names `S`**: on the indices `l` of the legs `new`, the sum over the
indices of `S` of the kernel `K` times the map `R` on the legs `old`; zero on lists of another length. The maps reading
the old map of the disk after a merge (`OState.mgCompose`) and the term after the move of a folded white petal
(`OState.lpCompose`) are its cases at the second sides of the stack. -/
def kernelCompose (rng : ℕ → ℕ) (S : List ℕ) (K : (ℕ → ℕ) → ℂ) (old new : List ℕ) (R : List ℕ → ℂ)
    (l : List ℕ) : ℂ :=
  if l.length = new.length then sumVars rng S (fun ℓ₁ => K ℓ₁ * R (old.map ℓ₁)) (assign (fun _ => 0) new l)
  else 0

/-- **The composite of a product whose first factor reads no name of `S`** is the first factor, on lists of its
length, beside the composite of the second, when the kernel reads only `S` and names `V` among the new legs of the
second factor. -/
theorem kernelCompose_mul (rng : ℕ → ℕ) (S V : List ℕ) (K : (ℕ → ℕ) → ℂ)
    (hK : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, n ∈ S ∨ n ∈ V → ℓ₁ n = ℓ₂ n) → K ℓ₁ = K ℓ₂) (old₁ old₂ new₂ : List ℕ)
    (g₁ g₂ : List ℕ → ℂ) (l : List ℕ) (hnd : (old₁ ++ new₂).Nodup) (h₁ : ∀ n ∈ old₁, n ∉ S)
    (hold : ∀ n ∈ old₂, n ∈ S ∨ n ∈ new₂) (hV : ∀ n ∈ V, n ∈ new₂) :
    kernelCompose rng S K (old₁ ++ old₂) (old₁ ++ new₂)
        (fun l₀ => g₁ (l₀.take old₁.length) * g₂ (l₀.drop old₁.length)) l =
      (if (l.take old₁.length).length = old₁.length then g₁ (l.take old₁.length) else 0) *
        kernelCompose rng S K old₂ new₂ g₂ (l.drop old₁.length) := by
  by_cases hl : l.length = old₁.length + new₂.length
  · rw [ite_eq_left (by simp; omega)]
    unfold kernelCompose
    rw [ite_eq_left (by simp; omega), ite_eq_left (by simp; omega)]
    set base := assign (fun _ => 0) (old₁ ++ new₂) l with hbase
    have hmap := map_assign (fun _ => 0) (old₁ ++ new₂) l hnd (by simp; omega)
    rw [← hbase, List.map_append] at hmap
    have hb₁ : old₁.map base = l.take old₁.length := by
      conv_rhs => rw [← hmap]
      rw [List.take_left' (by simp)]
    have hstep : sumVars rng S (fun ℓ₁ =>
        K ℓ₁ * ((fun l₀ => g₁ (l₀.take old₁.length) * g₂ (l₀.drop old₁.length)) ((old₁ ++ old₂).map ℓ₁))) base =
        sumVars rng S (fun ℓ₁ => g₁ (l.take old₁.length) * (K ℓ₁ * g₂ (old₂.map ℓ₁))) base := by
      refine sumVars_congr_on _ _ _ _ _ fun ℓ₁ hv => ?_
      have e : old₁.map ℓ₁ = old₁.map base := List.map_congr_left fun n hn => hv.2 n (h₁ n hn)
      simp only [List.map_append]
      rw [List.take_left' (by simp), List.drop_left' (by simp), e, hb₁]
      ring
    rw [hstep, sumVars_mul_left]
    congr 1
    refine sumVars_base_on _ _ (fun n => n ∈ S ∨ n ∈ V ∨ n ∈ old₂) (fun ℓ₁ ℓ₂ h => ?_) _ _ _ fun n hn hnN => ?_
    · rw [hK ℓ₁ ℓ₂ fun n hn => h n (hn.elim .inl fun hn => .inr (.inl hn)),
        List.map_congr_left fun n hn => h n (.inr (.inr hn))]
    · have hnew : n ∈ new₂ := by
        rcases hn with hn | hn | hn
        · exact absurd hn hnN
        · exact hV n hn
        · exact (hold n hn).resolve_left hnN
      rw [hbase]
      conv_lhs => rw [← List.take_append_drop old₁.length l]
      rw [assign_append _ _ _ _ _ (by simp; omega)]
      exact assign_base_indep _ _ new₂ _ hnew (by simp; omega)
  · have h0 : kernelCompose rng S K (old₁ ++ old₂) (old₁ ++ new₂)
        (fun l₀ => g₁ (l₀.take old₁.length) * g₂ (l₀.drop old₁.length)) l = 0 := by
      unfold kernelCompose
      rw [ite_eq_right (by simp; omega)]
    rw [h0]
    by_cases hs : l.length < old₁.length
    · rw [ite_eq_right (by simp; omega), zero_mul]
    · have h0' : kernelCompose rng S K old₂ new₂ g₂ (l.drop old₁.length) = 0 := by
        unfold kernelCompose
        rw [ite_eq_right (by simp; omega)]
      rw [h0', mul_zero]

/-- **The composite of a product whose second factor reads no name of `S`** is the composite of the first beside the
second, on lists of its length, when the kernel reads only `S` and names `V` among the new legs of the first
factor. -/
theorem kernelCompose_mul' (rng : ℕ → ℕ) (S V : List ℕ) (K : (ℕ → ℕ) → ℂ)
    (hK : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, n ∈ S ∨ n ∈ V → ℓ₁ n = ℓ₂ n) → K ℓ₁ = K ℓ₂) (old₁ new₁ old₂ : List ℕ)
    (g₁ g₂ : List ℕ → ℂ) (l : List ℕ) (hnd : (new₁ ++ old₂).Nodup) (h₂ : ∀ n ∈ old₂, n ∉ S)
    (hold : ∀ n ∈ old₁, n ∈ S ∨ n ∈ new₁) (hV : ∀ n ∈ V, n ∈ new₁) :
    kernelCompose rng S K (old₁ ++ old₂) (new₁ ++ old₂)
        (fun l₀ => g₁ (l₀.take old₁.length) * g₂ (l₀.drop old₁.length)) l =
      kernelCompose rng S K old₁ new₁ g₁ (l.take new₁.length) *
        (if (l.drop new₁.length).length = old₂.length then g₂ (l.drop new₁.length) else 0) := by
  by_cases hl : l.length = new₁.length + old₂.length
  · rw [ite_eq_left (by simp; omega)]
    unfold kernelCompose
    rw [ite_eq_left (by simp; omega), ite_eq_left (by simp; omega)]
    set base := assign (fun _ => 0) (new₁ ++ old₂) l with hbase
    have hmap := map_assign (fun _ => 0) (new₁ ++ old₂) l hnd (by simp; omega)
    rw [← hbase, List.map_append] at hmap
    have hb₂ : old₂.map base = l.drop new₁.length := by
      conv_rhs => rw [← hmap]
      rw [List.drop_left' (by simp)]
    have hstep : sumVars rng S (fun ℓ₁ =>
        K ℓ₁ * ((fun l₀ => g₁ (l₀.take old₁.length) * g₂ (l₀.drop old₁.length)) ((old₁ ++ old₂).map ℓ₁))) base =
        sumVars rng S (fun ℓ₁ => (K ℓ₁ * g₁ (old₁.map ℓ₁)) * g₂ (l.drop new₁.length)) base := by
      refine sumVars_congr_on _ _ _ _ _ fun ℓ₁ hv => ?_
      have e : old₂.map ℓ₁ = old₂.map base := List.map_congr_left fun n hn => hv.2 n (h₂ n hn)
      simp only [List.map_append]
      rw [List.take_left' (by simp), List.drop_left' (by simp), e, hb₂]
      ring
    rw [hstep, sumVars_mul_right]
    congr 1
    refine sumVars_base_on _ _ (fun n => n ∈ S ∨ n ∈ V ∨ n ∈ old₁) (fun ℓ₁ ℓ₂ h => ?_) _ _ _ fun n hn hnN => ?_
    · rw [hK ℓ₁ ℓ₂ fun n hn => h n (hn.elim .inl fun hn => .inr (.inl hn)),
        List.map_congr_left fun n hn => h n (.inr (.inr hn))]
    · have hnew : n ∈ new₁ := by
        rcases hn with hn | hn | hn
        · exact absurd hn hnN
        · exact hV n hn
        · exact (hold n hn).resolve_left hnN
      have hno : n ∉ old₂ := fun h => (List.nodup_append.mp hnd).2.2 n hnew n h rfl
      rw [hbase]
      conv_lhs => rw [← List.take_append_drop new₁.length l]
      rw [assign_append _ _ _ _ _ (by simp; omega), assign_of_not_mem _ _ _ hno]
  · have h0 : kernelCompose rng S K (old₁ ++ old₂) (new₁ ++ old₂)
        (fun l₀ => g₁ (l₀.take old₁.length) * g₂ (l₀.drop old₁.length)) l = 0 := by
      unfold kernelCompose
      rw [ite_eq_right (by simp; omega)]
    rw [h0]
    by_cases hs : l.length < new₁.length
    · have h0' : kernelCompose rng S K old₁ new₁ g₁ (l.take new₁.length) = 0 := by
        unfold kernelCompose
        rw [ite_eq_right (by simp; omega)]
      rw [h0', zero_mul]
    · rw [ite_eq_right (by simp; omega), mul_zero]

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The map reading the old map of the disk is the kernel composite of that map at the second sides of the stack. -/
theorem OState.mgCompose_eq (st : OState D) (pl : MergePlan D) (Kt : OpenKit) (old new : List ℕ)
    (R : List ℕ → ℂ) (l : List ℕ) :
    st.mgCompose pl Kt old new R l = kernelCompose (fun n => Kt.dim (st.ltr n).1) (stackSecond pl.ps)
      (fun ℓ₁ => pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse) old new R l := rfl

omit [Fintype D] [DecidableEq D] in
/-- The old map of the disk reads the second sides of the stack and the first side `a` of the root strip. -/
theorem MergePlan.O_reads (pl : MergePlan D) (ℓ₁ ℓ₂ : ℕ → ℕ)
    (h : ∀ n, n ∈ stackSecond pl.ps ∨ n ∈ pl.a → ℓ₁ n = ℓ₂ n) :
    pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse =
      pl.O ((stackSecond pl.ps).map ℓ₂).reverse (pl.a.map ℓ₂).reverse := by
  rw [List.map_congr_left fun n hn => h n (.inl hn), List.map_congr_left fun n hn => h n (.inr hn)]

/-- **The composite of a product whose first factor reads no second side of the stack** is the first factor, on lists
of its length, beside the composite of the second. -/
theorem OState.mgCompose_mul (st : OState D) (pl : MergePlan D) (Kt : OpenKit) (old₁ old₂ new₂ : List ℕ)
    (g₁ g₂ : List ℕ → ℂ) (l : List ℕ) (hnd : (old₁ ++ new₂).Nodup)
    (h₁ : ∀ n ∈ old₁, n ∉ stackSecond pl.ps) (hold : ∀ n ∈ old₂, n ∈ stackSecond pl.ps ∨ n ∈ new₂)
    (ha : ∀ n ∈ pl.a, n ∈ new₂) :
    st.mgCompose pl Kt (old₁ ++ old₂) (old₁ ++ new₂)
        (fun l₀ => g₁ (l₀.take old₁.length) * g₂ (l₀.drop old₁.length)) l =
      (if (l.take old₁.length).length = old₁.length then g₁ (l.take old₁.length) else 0) *
        st.mgCompose pl Kt old₂ new₂ g₂ (l.drop old₁.length) := by
  simp only [OState.mgCompose_eq]
  exact kernelCompose_mul _ _ pl.a _ pl.O_reads old₁ old₂ new₂ g₁ g₂ l hnd h₁ hold ha

/-- **The composite of a product whose second factor reads no second side of the stack** is the composite of the
first beside the second, on lists of its length. -/
theorem OState.mgCompose_mul' (st : OState D) (pl : MergePlan D) (Kt : OpenKit) (old₁ new₁ old₂ : List ℕ)
    (g₁ g₂ : List ℕ → ℂ) (l : List ℕ) (hnd : (new₁ ++ old₂).Nodup)
    (h₂ : ∀ n ∈ old₂, n ∉ stackSecond pl.ps) (hold : ∀ n ∈ old₁, n ∈ stackSecond pl.ps ∨ n ∈ new₁)
    (ha : ∀ n ∈ pl.a, n ∈ new₁) :
    st.mgCompose pl Kt (old₁ ++ old₂) (new₁ ++ old₂)
        (fun l₀ => g₁ (l₀.take old₁.length) * g₂ (l₀.drop old₁.length)) l =
      st.mgCompose pl Kt old₁ new₁ g₁ (l.take new₁.length) *
        (if (l.drop new₁.length).length = old₂.length then g₂ (l.drop new₁.length) else 0) := by
  simp only [OState.mgCompose_eq]
  exact kernelCompose_mul' _ _ pl.a _ pl.O_reads old₁ new₁ old₂ g₁ g₂ l hnd h₂ hold ha

/-! ### The legs read by the outer region -/

/-- A list ending with a repeated entry has a duplicate. -/
theorem not_nodup_of_pair {α : Type} {l : List α} {a : α} (h : (l ++ [a, a]).Nodup) : False :=
  (List.nodup_cons.mp (h.sublist (List.sublist_append_right _ _))).1 List.mem_cons_self

section OuterLegs

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st)

include inv in
/-- **Two faces reading a common leg are one.** -/
theorem StateInv.readings_apart {L L' : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hL' : L' ∈ st.whites.map (·.ds) ++ facePieces st.pieces) {n : ℕ} (h : n ∈ itemLegs (st.deco.reading L))
    (h' : n ∈ itemLegs (st.deco.reading L')) : L = L' := by
  obtain ⟨cyc, col⟩ := inv.white_face hL
  obtain ⟨cyc', col'⟩ := inv.white_face hL'
  obtain ⟨-, funiq⟩ := inv.fringe_legs_ok
  have all : ∀ {M : List D}, M ∈ st.whites.map (·.ds) ++ facePieces st.pieces →
      M ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces := fun hM => by
    rcases List.mem_append.mp hM with h | h
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_right _ h
  obtain ⟨w, hw, w', hw', hx⟩ := Deco.mem_reading (mem_itemLegs.mp h)
  obtain ⟨u, hu, u', hu', hx'⟩ := Deco.mem_reading (mem_itemLegs.mp h')
  unfold Deco.entry at hx hx'
  rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hx' with hx' | hx'
  · obtain ⟨m, hm, e⟩ := List.mem_map.mp hx
    obtain ⟨m', hm', e'⟩ := List.mem_map.mp hx'
    rw [Sum.inl.inj e] at hm
    rw [Sum.inl.inj e'] at hm'
    have := st.S.right.injective (funiq _ (inv.right_mem_blacks hL hw) _ (inv.right_mem_blacks hL' hu) n hm hm')
    exact inv.face_eq (all hL) (all hL') hw (by rw [this]; exact hu)
  · obtain ⟨m, hm, e⟩ := List.mem_map.mp hx
    rw [Sum.inl.inj e] at hm
    exact (inv.seg_leg_not_fringe (inv.right_white cyc' col' hu').1 hx' (inv.right_mem_blacks hL hw) hm).elim
  · obtain ⟨m', hm', e'⟩ := List.mem_map.mp hx'
    rw [Sum.inl.inj e'] at hm'
    exact (inv.seg_leg_not_fringe (inv.right_white cyc col hw').1 hx (inv.right_mem_blacks hL' hu) hm').elim
  · have := st.S.right.injective (inv.seg_leg_unique (inv.right_white cyc col hw').1 (inv.right_white cyc' col' hu').1
      hx hx')
    exact inv.face_eq (all hL) (all hL') hw' (by rw [this]; exact hu')

include inv in
/-- A leg read by a face is no leg of a detached tree. -/
theorem StateInv.reading_leg_not_piece {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) {n : ℕ}
    (h : n ∈ itemLegs (st.deco.reading L)) {m : ℕ} {t : CTree} (ht : Piece.tree m t ∈ st.pieces) (hn : n ∈ t.legs) :
    False := by
  obtain ⟨cyc, col⟩ := inv.white_face hL
  obtain ⟨w, hw, w', hw', hx⟩ := Deco.mem_reading (mem_itemLegs.mp h)
  unfold Deco.entry at hx
  have nd := inv.objLegs_nodup
  unfold OState.objLegs at nd
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨m', hm', e⟩ := List.mem_map.mp hx
    rw [Sum.inl.inj e] at hm'
    exact (List.nodup_append.mp nd).2.2 n (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_, inv.right_mem_blacks hL hw, hm'⟩)) n (List.mem_flatMap.mpr ⟨t, mem_treePieces ht, hn⟩) rfl
  · obtain ⟨v, hv, -, -, hnv⟩ := inv.seg_leg_tree (inv.right_white cyc col hw').1 hx
    exact inv.tree_leg_not_piece hv hnv ht hn

include inv in
/-- The legs read by a piece are distinct. -/
theorem StateInv.piece_legs_nodup {P : Piece D} (hP : P ∈ st.pieces) : (itemLegs (st.deco.pieceReading P)).Nodup := by
  cases P with
  | face L => exact inv.reading_legs_nodup (List.mem_append_right _ (mem_facePieces hP))
  | tree m t =>
      show (itemLegs (t.items ++ [Sum.inr m])).Nodup
      rw [itemLegs_append, show itemLegs [Sum.inr m] = [] from rfl, List.append_nil,
        show itemLegs t.items = t.legs from (CTree.legs_eq_items t).symm]
      have nd := inv.objLegs_nodup
      unfold OState.objLegs at nd
      exact (List.nodup_flatMap.mp (List.nodup_append.mp nd).2.1).1 t (mem_treePieces hP)

include inv in
/-- **The legs read by two distinct pieces are distinct.** -/
theorem StateInv.pieces_legs_apart {P₁ P₂ : Piece D} (h : st.pieces = [P₁, P₂]) {n : ℕ}
    (h₁ : n ∈ itemLegs (st.deco.pieceReading P₁)) (h₂ : n ∈ itemLegs (st.deco.pieceReading P₂)) : False := by
  have hP₁ : P₁ ∈ st.pieces := by rw [h]; exact List.mem_cons_self
  have hP₂ : P₂ ∈ st.pieces := by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have legsT : ∀ {m : ℕ} {t : CTree}, n ∈ itemLegs (st.deco.pieceReading (Piece.tree m t)) → n ∈ t.legs := by
    intro m t hn
    change n ∈ itemLegs (t.items ++ [Sum.inr m]) at hn
    rw [itemLegs_append, show itemLegs [Sum.inr m] = [] from rfl, List.append_nil,
      show itemLegs t.items = t.legs from (CTree.legs_eq_items t).symm] at hn
    exact hn
  have nfaces := inv.records.faces_nodup
  have ntrees := inv.objLegs_nodup
  unfold OState.objLegs at ntrees
  have ntrees' := (List.nodup_append.mp ntrees).2.1
  cases P₁ with
  | face L₁ =>
      cases P₂ with
      | face L₂ =>
          have e := inv.readings_apart (List.mem_append_right _ (mem_facePieces hP₁))
            (List.mem_append_right _ (mem_facePieces hP₂)) h₁ h₂
          subst e
          rw [h] at nfaces
          exact not_nodup_of_pair nfaces
      | tree m t => exact inv.reading_leg_not_piece (List.mem_append_right _ (mem_facePieces hP₁)) h₁ hP₂ (legsT h₂)
  | tree m t =>
      cases P₂ with
      | face L₂ => exact inv.reading_leg_not_piece (List.mem_append_right _ (mem_facePieces hP₂)) h₂ hP₁ (legsT h₁)
      | tree m' t' =>
          rw [h] at ntrees'
          simp only [treePieces, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ntrees'
          exact (List.nodup_append.mp ntrees').2.2 n (legsT h₁) n (legsT h₂) rfl

/-- The legs after the mark are a permutation of the legs. -/
theorem itemLegs_afterMark_perm (R : List Item) (m : ℕ) : (itemLegs (afterMark R m)).Perm (itemLegs R) :=
  (List.rotate_perm _ _).filterMap _

include inv in
/-- **The legs read by the outer region are distinct.** -/
theorem StateInv.outer_legs_nodup : (itemLegs st.frame.outerReading).Nodup := by
  rcases inv.pieces_one_two with ⟨P, h⟩ | ⟨P₁, P₂, h⟩
  · have hP : P ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    have e : st.frame.outerReading = afterMark (st.deco.pieceReading P) markOne := by
      unfold Frame.outerReading
      rw [show st.frame.pieces = [P] from h]
      rfl
    rw [e]
    exact (itemLegs_afterMark_perm _ _).nodup_iff.mpr (inv.piece_legs_nodup hP)
  · have hP₁ : P₁ ∈ st.pieces := by rw [h]; exact List.mem_cons_self
    have hP₂ : P₂ ∈ st.pieces := by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have e : st.frame.outerReading =
        afterMark (st.deco.pieceReading P₁) markOne ++ afterMark (st.deco.pieceReading P₂) markTwo := by
      unfold Frame.outerReading
      rw [show st.frame.pieces = [P₁, P₂] from h]
      rfl
    rw [e, itemLegs_append]
    refine List.nodup_append.mpr ⟨(itemLegs_afterMark_perm _ _).nodup_iff.mpr (inv.piece_legs_nodup hP₁),
      (itemLegs_afterMark_perm _ _).nodup_iff.mpr (inv.piece_legs_nodup hP₂), fun a ha b hb e' => ?_⟩
    rw [← e'] at hb
    exact inv.pieces_legs_apart h ((itemLegs_afterMark_perm _ _).mem_iff.mp ha)
      ((itemLegs_afterMark_perm _ _).mem_iff.mp hb)

end OuterLegs

/-- The outer reading of a frame with one piece. -/
theorem Frame.outerReading_one {E : Type} {fr : Frame E} {P : Piece E} (h : fr.pieces = [P]) :
    fr.outerReading = afterMark (fr.dc.pieceReading P) markOne := by
  unfold Frame.outerReading
  rw [h]

/-- The outer reading of a frame with two pieces. -/
theorem Frame.outerReading_two {E : Type} {fr : Frame E} {P₁ P₂ : Piece E} (h : fr.pieces = [P₁, P₂]) :
    fr.outerReading = afterMark (fr.dc.pieceReading P₁) markOne ++ afterMark (fr.dc.pieceReading P₂) markTwo := by
  unfold Frame.outerReading
  rw [h]

/-! ### The outer map after the merge -/

section OuterOk

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat in
/-- The outer region reads no leg of the white corner of the disk at `x`. -/
theorem MergeData.outer_off_disk {n : ℕ} (hn : n ∈ itemLegs st.frame.outerReading) : n ∉ pl.a ++ stackFirst pl.ps := by
  intro h
  have acd : n ∈ pl.acd := by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_left _ h)
  obtain ⟨P, hP, hx⟩ := Frame.mem_outerReading (mem_itemLegs.mp hn)
  cases P with
  | face L => exact dat.reading_off_disk inv (List.mem_append_right _ (mem_facePieces hP)) hx h
  | tree m t =>
      have hx' : Sum.inl n ∈ t.items ++ [Sum.inr m] := hx
      rcases List.mem_append.mp hx' with hx' | hx'
      · have hn' : n ∈ t.legs := by
          rw [CTree.legs_eq_items]
          exact mem_itemLegs.mpr hx'
        exact (dat.legs_off_x inv acd).2.2.2 m t hP hn'
      · simp at hx'

include inv dat in
/-- **The outer reading when the face beyond the stem is outer**: it replaces the second sides of the stack by the
first side of the root strip of `x`, away from the marks. -/
theorem MergeData.outer_replace (hz : st.mgKz pl ∈ (facePieces st.pieces).flatten) :
    ∃ X Y, st.frame.outerReading = X ++ (stackSecond pl.ps).map Sum.inl ++ Y ∧
      st.mgOuterReading pl = X ++ pl.a.map Sum.inl ++ Y := by
  obtain ⟨L, hLp, hzL⟩ := List.mem_flatten.mp hz
  have hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_right _ hLp
  obtain ⟨A, B, h₁, h₂⟩ := dat.reading_beyond inv hL hzL
  have hP : Piece.face L ∈ st.pieces := face_mem_of_mem_facePieces hLp
  have all : ∀ {M : List D}, M ∈ facePieces st.pieces →
      M ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces := fun hM => List.mem_append_right _ hM
  have same : ∀ P ∈ st.pieces, P ≠ Piece.face L → (st.mgDeco pl).pieceReading P = st.deco.pieceReading P := by
    intro P hP' hne
    cases P with
    | face L' =>
        have hL' : L' ∈ facePieces st.pieces := mem_facePieces hP'
        exact inv.mgReading_same (List.mem_append_right _ hL')
          fun h => hne (by rw [inv.face_eq (all hL') (all hLp) h hzL])
    | tree m t => rfl
  have markOff : ∀ m, Sum.inr m ∈ st.deco.pieceReading (Piece.face L) → Sum.inr m ∈ A ++ B := fun m hm => by
    change Sum.inr m ∈ st.deco.reading L at hm
    rw [h₁] at hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append_left _ hm
      · exact absurd hm (inr_not_mem_map_inl _ _)
    · exact List.mem_append_right _ hm
  have rd₁ : st.deco.pieceReading (Piece.face L) = A ++ (stackSecond pl.ps).map Sum.inl ++ B := h₁
  have rd₂ : (st.mgDeco pl).pieceReading (Piece.face L) = A ++ pl.a.map Sum.inl ++ B := h₂
  have nmgFrame : ∀ {ps : List (Piece D)}, st.pieces = ps →
      (⟨st.mgDeco pl, [], [], [], st.pieces, fun _ => 0, st.ltr, [], []⟩ : Frame D).pieces = ps := fun h => h
  rcases inv.pieces_shape with ⟨P, h, hm₁, -⟩ | ⟨P₁, P₂, h, hm₁, hm₂⟩
  · have eP : P = Piece.face L := by rw [h] at hP; exact (List.mem_singleton.mp hP).symm
    subst eP
    obtain ⟨A', B', e₁, e₂⟩ := afterMark_replace A B ((stackSecond pl.ps).map Sum.inl) (pl.a.map Sum.inl) markOne
      (markOff _ hm₁) (inr_not_mem_map_inl _ _) (inr_not_mem_map_inl _ _)
    refine ⟨A', B', ?_, ?_⟩
    · rw [Frame.outerReading_one (fr := st.frame) h]
      show afterMark (st.deco.pieceReading (Piece.face L)) markOne = _
      rw [rd₁, e₁]
    · unfold OState.mgOuterReading
      rw [Frame.outerReading_one (nmgFrame h)]
      show afterMark ((st.mgDeco pl).pieceReading (Piece.face L)) markOne = _
      rw [rd₂, e₂]
  · have nfaces := inv.records.faces_nodup
    rw [h] at nfaces
    rcases List.mem_cons.mp (show Piece.face L ∈ [P₁, P₂] from h ▸ hP) with e | e
    · subst e
      have hne : P₂ ≠ Piece.face L := by
        intro e
        subst e
        exact not_nodup_of_pair nfaces
      obtain ⟨A', B', e₁, e₂⟩ := afterMark_replace A B ((stackSecond pl.ps).map Sum.inl) (pl.a.map Sum.inl) markOne
        (markOff _ hm₁) (inr_not_mem_map_inl _ _) (inr_not_mem_map_inl _ _)
      have hP₂ : P₂ ∈ st.pieces := by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
      refine ⟨A', B' ++ afterMark (st.deco.pieceReading P₂) markTwo, ?_, ?_⟩
      · rw [Frame.outerReading_two (fr := st.frame) h]
        show afterMark (st.deco.pieceReading (Piece.face L)) markOne ++ afterMark (st.deco.pieceReading P₂) markTwo = _
        rw [rd₁, e₁]
        simp only [List.append_assoc]
      · unfold OState.mgOuterReading
        rw [Frame.outerReading_two (nmgFrame h)]
        show afterMark ((st.mgDeco pl).pieceReading (Piece.face L)) markOne ++
          afterMark ((st.mgDeco pl).pieceReading P₂) markTwo = _
        rw [rd₂, e₂, same P₂ hP₂ hne]
        simp only [List.append_assoc]
    · rw [List.mem_singleton] at e
      subst e
      have hne : P₁ ≠ Piece.face L := by
        intro e
        subst e
        exact not_nodup_of_pair nfaces
      obtain ⟨A', B', e₁, e₂⟩ := afterMark_replace A B ((stackSecond pl.ps).map Sum.inl) (pl.a.map Sum.inl) markTwo
        (markOff _ hm₂) (inr_not_mem_map_inl _ _) (inr_not_mem_map_inl _ _)
      have hP₁ : P₁ ∈ st.pieces := by rw [h]; exact List.mem_cons_self
      refine ⟨afterMark (st.deco.pieceReading P₁) markOne ++ A', B', ?_, ?_⟩
      · rw [Frame.outerReading_two (fr := st.frame) h]
        show afterMark (st.deco.pieceReading P₁) markOne ++ afterMark (st.deco.pieceReading (Piece.face L)) markTwo = _
        rw [rd₁, e₁]
        simp only [List.append_assoc]
      · unfold OState.mgOuterReading
        rw [Frame.outerReading_two (nmgFrame h)]
        show afterMark ((st.mgDeco pl).pieceReading P₁) markOne ++
          afterMark ((st.mgDeco pl).pieceReading (Piece.face L)) markTwo = _
        rw [rd₂, e₂, same P₁ hP₁ hne]
        simp only [List.append_assoc]

include inv dat in
/-- **The legs read by the outer region after the merge are distinct and apart from the second sides of the
stack.** -/
theorem MergeData.outer_beyond_legs {X Y : List Item}
    (e₁ : st.frame.outerReading = X ++ (stackSecond pl.ps).map Sum.inl ++ Y) :
    (itemLegs X ++ pl.a ++ itemLegs Y).Nodup ∧ (stackSecond pl.ps).Nodup ∧
      ∀ n ∈ stackSecond pl.ps, n ∉ itemLegs X ++ pl.a ++ itemLegs Y := by
  have nd := inv.outer_legs_nodup
  rw [e₁, itemLegs_append, itemLegs_append, itemLegs_map_inl] at nd
  obtain ⟨ndacd, -, -⟩ := dat.acd_ok inv
  have nda : pl.a.Nodup := (List.nodup_append.mp ndacd).1
  have ndd : (stackSecond pl.ps).Nodup := (List.nodup_append.mp (List.nodup_append.mp ndacd).2.1).2.1
  have offA : ∀ n ∈ itemLegs X ++ itemLegs Y, n ∉ pl.a := fun n hn ha => by
    refine dat.outer_off_disk inv ?_ (List.mem_append_left _ ha)
    rw [e₁, itemLegs_append, itemLegs_append]
    rcases List.mem_append.mp hn with hn | hn
    · exact List.mem_append_left _ (List.mem_append_left _ hn)
    · exact List.mem_append_right _ hn
  have ndAB := List.nodup_append.mp nd
  have ndA := List.nodup_append.mp ndAB.1
  refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨ndA.1, nda, fun x hx y hy e => offA x
      (List.mem_append_left _ hx) (by rw [e]; exact hy)⟩, ndAB.2.1, fun x hx y hy e => ?_⟩, ndd, fun n hn h => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact ndAB.2.2 x (List.mem_append_left _ hx) y hy e
    · exact offA y (List.mem_append_right _ hy) (by rw [← e]; exact hx)
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ndA.2.2 n h n hn rfl
      · exact (dat.legs_apart inv).1 n h (List.mem_append_right _ hn)
    · exact ndAB.2.2 n (List.mem_append_right _ hn) n h rfl

include inv dat in
/-- The old map of the disk is plane. -/
theorem MergeData.disk_mem : PM.mem (st.legWord (pl.a ++ stackFirst pl.ps)) pl.disk := by
  have := inv.region_mem _ (show (⟨[pl.d, facePerm st.S pl.d], pl.disk⟩ : WRec D) ∈ st.whites by
    rw [dat.whites]; exact List.mem_cons_self)
  change PM.mem (st.legWord (itemLegs (st.deco.reading [pl.d, facePerm st.S pl.d]))) pl.disk at this
  rwa [dat.disk_reading inv, itemLegs_map_inl] at this

end OuterOk

end SymPlGH.Decision.Even.Open
