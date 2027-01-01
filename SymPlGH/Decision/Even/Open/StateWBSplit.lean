module

public import SymPlGH.Decision.Even.Open.StateWBClear
public import SymPlGH.Decision.Even.Open.StateVisit
public import SymPlGH.Decision.Even.Open.OldCollect
public import SymPlGH.Even.Direct.AssignmentLaws

/-!
# The disk of a white bigon split into the terms of its normal form

Theorem 14.10 and Lemma 14.20
(the normal form `J(ω_B ⊗ ω_A)` of the old content), on the open state. After clearing (`WBAt.clear`) the disk
`[φ d, d]` reads the first sides of the stack of the deleted `P` and then those of the stack of the deleted `Q`
(`WBAt.clear_reading`). Its map is a plane map on that word, so the normal form writes it, on the valid assignments,
as a sum of the states of terms `J(ω_B ⊗ ω_A)`; the value of the state is the sum of the values of the states with the
disk reading one term each (`OState.value_split_disk`). Each of them keeps the invariant (`OpenInv.withDisk`): the
state of a term is plane, being the emitted state with the vacuum `ω_A` fed back (`nfState_mem`).

* `OState.withDisk`: the state with the map of one inner white face replaced.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)
open scoped BigOperators

/-! ### Sums of lists of integrands -/

/-- **A sum of a list of integrands** is the sum of their sums. -/
theorem sumVars_list_sum {ι : Type} (range : ℕ → ℕ) (ns : List ℕ) (base : ℕ → ℕ) (F : ι → (ℕ → ℕ) → ℂ) :
    ∀ l : List ι, sumVars range ns (fun ℓ => (l.map fun i => F i ℓ).sum) base =
      (l.map fun i => sumVars range ns (F i) base).sum
  | [] => by simp only [List.map_nil, List.sum_nil]; exact sumVars_zero range ns base
  | i :: l => by
      simp only [List.map_cons, List.sum_cons]
      rw [sumVars_add, sumVars_list_sum range ns base F l]

/-! ### Corners read off the contour of a root tree -/

/-- Two contours agreeing up to a leaf, before which they hold only legs, agree before it. -/
theorem prefix_eq_of_inr {k : ℕ} : ∀ {A B X Y : List Item}, A ++ Sum.inr k :: X = B ++ Sum.inr k :: Y →
    (∀ i ∈ A, ∃ n, i = Sum.inl n) → (∀ i ∈ B, ∃ n, i = Sum.inl n) → A = B
  | [], [], _, _, _, _, _ => rfl
  | [], b :: B, X, Y, h, _, hB => by
      obtain ⟨n, hn⟩ := hB b List.mem_cons_self
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [hn] at h
      exact absurd h.1 (by simp)
  | a :: A, [], X, Y, h, hA, _ => by
      obtain ⟨n, hn⟩ := hA a List.mem_cons_self
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [hn] at h
      exact absurd h.1 (by simp)
  | a :: A, b :: B, X, Y, h, hA, hB => by
      simp only [List.cons_append, List.cons.injEq] at h
      rw [h.1, prefix_eq_of_inr h.2 (fun i hi => hA i (List.mem_cons_of_mem a hi))
        (fun i hi => hB i (List.mem_cons_of_mem b hi))]

variable {D : Type} [Fintype D] [DecidableEq D]

section Corner

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (inv : StateInv Kt letters decs PM st)

include inv in
/-- **The white corner before a stack**: when the root COPY vertex has first the stack on the leaf of the black
corner `k` after the white corner `w`, and `w` holds only legs, `w` holds the first sides of the stack. -/
theorem StateInv.seg_of_stack {r w k : D} {ds : List D} {ps : StripStack} {rest : List CTree}
    (hv : (⟨r, w :: k :: ds, .copy (CForest.ofList (stackOn ps (.leaf (st.cname k)) :: rest))⟩ : VRec D) ∈ st.verts)
    (hwb : st.black w = false) (hkb : st.black k = true) (hw : ∀ i ∈ st.seg w, ∃ n, i = Sum.inl n) :
    st.seg w = (stackFirst ps).map Sum.inl := by
  have e := inv.items _ hv
  have h₁ : (CTree.copy (CForest.ofList (stackOn ps (.leaf (st.cname k)) :: rest))).items =
      stackA ps ++ Sum.inr (st.cname k) :: (stackB ps ++ (CForest.ofList rest).items) := by
    simp only [CTree.items, CForest.ofList, CForest.items, items_stackOn, List.append_assoc, List.cons_append,
      List.nil_append]
  have h₂ : ((w :: k :: ds).map st.cornerItems).flatten =
      st.seg w ++ Sum.inr (st.cname k) :: (ds.map st.cornerItems).flatten := by
    simp [OState.cornerItems, hwb, hkb]
  change _ = ((w :: k :: ds).map st.cornerItems).flatten at e
  rw [h₁, h₂] at e
  refine (prefix_eq_of_inr e.symm hw ?_).trans (stackA_eq ps)
  intro i hi
  rw [stackA_eq] at hi
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hi
  exact ⟨n, rfl⟩

end Corner

/-! ### The disk after clearing -/

section Reading

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D} {d : D}

/-- **The reading of the disk after clearing**: the first sides of the stack of the deleted `P`, then those of the
stack of the deleted `Q`. -/
theorem WBAt.clear_reading (h : WBAt st d) (inv : StateInv Kt letters decs PM st) {R : List ℕ → ℂ}
    (hw : (⟨[facePerm st.S d, d], R⟩ : WRec D) ∈ st.whites) {dsx dsy : List D} {psx psy : StripStack}
    {restx resty : List CTree}
    (hx : (⟨d, st.S.left⁻¹ d :: st.S.left⁻¹ (st.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
      (stackOn psx (.leaf (st.cname (st.S.left⁻¹ (st.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ st.verts)
    (hy : (⟨facePerm st.S d, st.S.right d :: st.S.left⁻¹ (st.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psy (.leaf (st.cname (st.S.left⁻¹ (st.S.right d)))) :: resty))⟩ : VRec D) ∈ st.verts)
    (fr₁ : st.fringes (st.S.right d) = []) (fr₂ : st.fringes (st.S.left⁻¹ d) = []) :
    st.seg (st.S.left⁻¹ d) = (stackFirst psx).map Sum.inl ∧ st.seg (st.S.right d) = (stackFirst psy).map Sum.inl ∧
      st.deco.reading [facePerm st.S d, d] = (stackFirst psx ++ stackFirst psy).map Sum.inl := by
  have hlegs := h.disk_legs inv hw (by simp)
  have sx := inv.seg_of_stack hx h.white_a h.black_kz hlegs.1
  have sy := inv.seg_of_stack hy h.white_b h.black_kb hlegs.2
  refine ⟨sx, sy, ?_⟩
  rw [Deco.reading_pair]
  have e₁ : st.deco.right (facePerm st.S d) = st.S.left⁻¹ d := h.right_phi
  have e₂ : st.deco.right d = st.S.right d := rfl
  have f₁ : st.deco.fringeLegs (st.S.right d) = [] := by
    show (st.fringes (st.S.right d)).flatMap _ = []
    rw [fr₁]; rfl
  have f₂ : st.deco.fringeLegs (st.S.left⁻¹ d) = [] := by
    show (st.fringes (st.S.left⁻¹ d)).flatMap _ = []
    rw [fr₂]; rfl
  have s₁ : st.deco.seg (st.S.left⁻¹ d) = (stackFirst psx).map Sum.inl := sx
  have s₂ : st.deco.seg (st.S.right d) = (stackFirst psy).map Sum.inl := sy
  rw [e₁, e₂, f₁, f₂, s₁, s₂]
  simp

end Reading

/-! ### The state with another map of an inner white face -/

namespace OState

/-- **The state with the map of the inner white face listed by `ds` replaced by `R'`.** -/
def withDisk (st : OState D) (ds : List D) (R' : List ℕ → ℂ) : OState D :=
  { st with whites := st.whites.map fun w => if w.ds = ds then ⟨ds, R'⟩ else w }

/-- Replacing the disk state keeps the darts of the white faces. -/
theorem withDisk_ds (st : OState D) (ds : List D) (R' : List ℕ → ℂ) :
    (st.withDisk ds R').whites.map (·.ds) = st.whites.map (·.ds) := by
  simp only [withDisk, List.map_map]
  refine List.map_congr_left fun w _ => ?_
  simp only [Function.comp_apply]
  split_ifs with h
  · exact h.symm
  · rfl

end OState

section WithDisk

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (inv : StateInv Kt letters decs PM st) {ds : List D} {R' : List ℕ → ℂ}

include inv in
/-- **Another plane map of an inner white face keeps the invariant.** -/
theorem StateInv.withDisk (hR' : PM.mem (st.legWord (itemLegs (st.deco.reading ds))) R') :
    StateInv Kt letters decs PM (st.withDisk ds R') := by
  have hds := st.withDisk_ds ds R'
  have mem : ∀ w ∈ (st.withDisk ds R').whites, ∃ w₀ ∈ st.whites,
      w = (if w₀.ds = ds then ⟨ds, R'⟩ else w₀) := fun w hw => by
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    exact ⟨w₀, hw₀, rfl⟩
  exact {
    records := by
      have h := inv.records
      rw [← hds] at h
      exact h
    cname_inj := inv.cname_inj
    cname_mark := inv.cname_mark
    corners := inv.corners
    items := inv.items
    seg_items := inv.seg_items
    tree_ok := inv.tree_ok
    leaves_nodup := inv.leaves_nodup
    marks_left := inv.marks_left
    fringe_ok := inv.fringe_ok
    piece_ok := inv.piece_ok
    legs_nodup := inv.legs_nodup
    legs_obj := inv.legs_obj
    region_mem := fun w hw => by
      obtain ⟨w₀, hw₀, rfl⟩ := mem w hw
      split_ifs with h
      · exact hR'
      · exact inv.region_mem w₀ hw₀
    inner_marks := fun w hw => by
      obtain ⟨w₀, hw₀, rfl⟩ := mem w hw
      split_ifs with h
      · rw [← h]
        exact inv.inner_marks w₀ hw₀
      · exact inv.inner_marks w₀ hw₀
    pieces_shape := inv.pieces_shape
    outer_ok := inv.outer_ok
    sel := inv.sel }

/-- **Another plane map of an inner white face keeps the invariant, the marks and the letters.** -/
theorem OpenInv.withDisk (hst : OpenInv Kt letters decs PM st)
    (hR' : PM.mem (st.legWord (itemLegs (st.deco.reading ds))) R') : OpenInv Kt letters decs PM (st.withDisk ds R') :=
  ⟨hst.inv.withDisk hR', hst.marks.of_eq rfl, hst.roots.of_subset fun _ ht => ht, hst.supply⟩

include inv in
/-- The face lists of the inner white faces are distinct. -/
theorem StateInv.whites_ds_nodup : (st.whites.map (·.ds)).Nodup := by
  have nd := inv.records.faceNodup
  rw [List.flatten_append] at nd
  have h := (List.nodup_append.mp nd).1
  rw [List.flatten_append] at h
  have h' := (List.nodup_append.mp h).2.1
  exact nodup_of_flatten_nodup h' fun L hL => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL
    exact (inv.records.whiteCycle w.ds (List.mem_map_of_mem hw)).1.ne_nil

include inv in
/-- **The value is the sum over a split of the map of an inner white face** into maps whose sum it is on the valid
assignments of its reading. -/
theorem OState.value_split_disk {R : List ℕ → ℂ} (hw : (⟨ds, R⟩ : WRec D) ∈ st.whites) (Rs : List (List ℕ → ℂ))
    (hR : ∀ y, Valid Kt.dim (st.legWord (itemLegs (st.deco.reading ds))) y → R y = (Rs.map fun R' => R' y).sum)
    (m₁ m₂ : ℕ) : st.value Kt m₁ m₂ = (Rs.map fun R' => (st.withDisk ds R').value Kt m₁ m₂).sum := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hw
  have nd := inv.whites_ds_nodup
  rw [hAB, List.map_append, List.map_cons] at nd
  have hA : ∀ w ∈ A, w.ds ≠ ds := fun w hw' e => by
    have := (List.nodup_append.mp nd).2.2 w.ds (List.mem_map_of_mem hw') ds List.mem_cons_self
    exact this e
  have hB : ∀ w ∈ B, w.ds ≠ ds := fun w hw' e => by
    have := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    exact this (List.mem_map.mpr ⟨w, hw', e⟩)
  have region : ∀ ℓ : ℕ → ℕ, Valid Kt.dim (st.legWord (itemLegs (st.deco.reading ds)))
      ((itemLegs (st.deco.reading ds)).map ℓ) → st.frame.regionProd ℓ =
      (Rs.map fun R' => (st.withDisk ds R').frame.regionProd ℓ).sum := by
    intro ℓ hv
    have e₀ : st.frame.regionProd ℓ = (A.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod *
        (R ((itemLegs (st.deco.reading ds)).map ℓ) *
          (B.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod) := by
      show (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod = _
      rw [hAB, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    have e₁ : ∀ R' : List ℕ → ℂ, (st.withDisk ds R').frame.regionProd ℓ =
        (A.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod *
          (R' ((itemLegs (st.deco.reading ds)).map ℓ) *
            (B.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod) := by
      intro R'
      show ((st.whites.map fun w => if w.ds = ds then (⟨ds, R'⟩ : WRec D) else w).map
        fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod = _
      rw [hAB, List.map_append, List.map_cons, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
        ite_eq_left (show (⟨ds, R⟩ : WRec D).ds = ds from rfl), List.map_map, List.map_map]
      have hA' : A.map ((fun w : WRec D => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)) ∘
          fun w => if w.ds = ds then (⟨ds, R'⟩ : WRec D) else w) =
          A.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ) :=
        List.map_congr_left fun w hw' => by simp only [Function.comp_apply, ite_eq_right (hA w hw')]
      have hB' : B.map ((fun w : WRec D => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)) ∘
          fun w => if w.ds = ds then (⟨ds, R'⟩ : WRec D) else w) =
          B.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ) :=
        List.map_congr_left fun w hw' => by simp only [Function.comp_apply, ite_eq_right (hB w hw')]
      rw [hA', hB']
    rw [e₀, hR _ hv]
    simp only [e₁]
    rw [List.sum_map_mul_left, List.sum_map_mul_right]
  simp only [OState.value, Frame.value]
  have hc : ∀ R' : List ℕ → ℂ, (st.withDisk ds R').frame.corners = st.frame.corners := fun _ => rfl
  have hl : ∀ R' : List ℕ → ℂ, (st.withDisk ds R').frame.legs = st.frame.legs := fun _ => rfl
  have hd : ∀ R' : List ℕ → ℂ, (st.withDisk ds R').frame.ldim Kt = st.frame.ldim Kt := fun _ => rfl
  simp only [hc, hl, hd]
  rw [← sumVars_list_sum]
  refine sumVars_congr _ _ _ _ _ fun κ => ?_
  rw [← sumVars_list_sum]
  refine sumVars_congr_on _ _ _ _ _ fun ℓ hℓ => ?_
  have hvalid : Valid Kt.dim (st.legWord (itemLegs (st.deco.reading ds))) ((itemLegs (st.deco.reading ds)).map ℓ) :=
    valid_of_dims Kt.dim st.ltr ℓ _ _ (by simp only [OState.legWord, List.map_map]; rfl) fun n hn =>
      hℓ.1 n (inv.reading_legs (List.mem_append_left _ (List.mem_map_of_mem hw)) n hn)
  have hint : ∀ R' : List ℕ → ℂ, (st.withDisk ds R').frame.integrand Kt κ ℓ =
      st.frame.vertexProd Kt κ ℓ * st.frame.hostProd Kt κ ℓ * (st.withDisk ds R').frame.regionProd ℓ *
        st.frame.outerVal Kt κ ℓ := fun _ => rfl
  simp only [hint]
  show st.frame.vertexProd Kt κ ℓ * st.frame.hostProd Kt κ ℓ * st.frame.regionProd ℓ * st.frame.outerVal Kt κ ℓ = _
  rw [region ℓ hvalid, List.sum_map_mul_right, List.sum_map_mul_left]

end WithDisk

/-! ### The state of a term of the normal form is plane -/

section Plane

/-- The dual of the one-letter word of the flipped letter is the letter. -/
theorem dualWord_single (N : Letter) : WordNode.dualWord [(N.1, !N.2)] = [N] := by
  simp [WordNode.dualWord]

/-- A sum over a word of a finite sum is the finite sum of the sums over the word. -/
theorem sumOver_finset_sum {ι : Type} [Fintype ι] (dim : ℕ → ℕ) :
    ∀ (w : Word) (g : ι → List ℕ → ℂ), sumOver dim w (fun l => ∑ i, g i l) = ∑ i, sumOver dim w (g i)
  | [], _ => rfl
  | a :: w, g => by
      calc sumOver dim (a :: w) (fun l => ∑ i, g i l)
          = ∑ j : Fin (dim a.1), ∑ i, sumOver dim w (fun l => g i (j.val :: l)) :=
            Finset.sum_congr rfl fun j _ => sumOver_finset_sum dim w (fun i l => g i (j.val :: l))
        _ = ∑ i, ∑ j : Fin (dim a.1), sumOver dim w (fun l => g i (j.val :: l)) := Finset.sum_comm
        _ = ∑ i, sumOver dim (a :: w) (g i) := rfl

/-- A constant factor on the right moves out of a sum over assignments. -/
theorem sumOver_mul_const (dim : ℕ → ℕ) (w : Word) (f : List ℕ → ℂ) (c : ℂ) :
    sumOver dim w (fun l => f l * c) = sumOver dim w f * c :=
  SymPlGH.Record.Direct.sumOver_mul_right w f c

/-- **The state of a term with an `L` current**: the sum over the index of the current of the map with the vacuum of
`B` fed, times the vacuum of the current. -/
theorem NFTerm.state_some {dim : ℕ → ℕ} {vac : Letter → ℕ → ℂ} (τ : NFTerm) {N : Letter} (hτ : τ.A = some N)
    (l : List ℕ) : τ.state dim vac l = ∑ i : Fin (dim N.1),
      sumOver dim τ.B.toList (fun b => τ.J l (b ++ [i.val]) * vacProd vac τ.B.toList b) * vac N i.val := by
  unfold NFTerm.state NFTerm.word
  rw [hτ, sumOver_append_words]
  have inner : ∀ b, Valid dim τ.B.toList b → sumOver dim (some N).toList
      (fun a => τ.J l (b ++ a) * vacProd vac (τ.B.toList ++ (some N).toList) (b ++ a)) =
      ∑ i : Fin (dim N.1), τ.J l (b ++ [i.val]) * vacProd vac τ.B.toList b * vac N i.val := by
    intro b hb
    show ∑ i : Fin (dim N.1), (τ.J l (b ++ [i.val]) * vacProd vac (τ.B.toList ++ [N]) (b ++ [i.val])) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [NFLaws.vacProd_append vac hb.length]
    simp only [vacProd, mul_one, mul_assoc]
  rw [sumOver_congr' dim _ inner, sumOver_finset_sum]
  exact Finset.sum_congr rfl fun i _ => sumOver_mul_const dim _ _ _

/-- **The state of a term of the normal form is plane** (Lemma 14.20): it is the emitted state with the vacuum
of the `L` current fed back through a cap. -/
theorem nfState_mem {dim : ℕ → ℕ} {bank : Bool → Letter → Prop} {vac : Letter → ℕ → ℂ}
    {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop} {PM : PlaneMaps dim ℂ}
    (emit : EmissionPlane dim bank vac GenMap PM) (hvp : VacPlane bank vac PM) {Y : Word} {τ : NFTerm}
    (hg : GenMap τ.word Y τ.J) (hB : ∀ M ∈ τ.B, bank true M) (hA : ∀ N ∈ τ.A, bank false N) :
    PM.mem Y (τ.state dim vac) := by
  have hE := emit Y τ hg hB hA 1
  rcases hτ : τ.A with _ | N
  · rw [hτ] at hE
    have hE' : PM.mem Y (emittedState dim vac Y τ 1) := PM.cast hE (by simp)
    refine PM.ext hE' fun l hl => ?_
    have hlen : l.length = Y.length := hl.length
    simp only [emittedState, NFTerm.state, NFTerm.word, hτ, Option.toList, List.append_nil, one_mul]
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
    simp only [List.append_nil]
  · rw [hτ] at hE
    have hN := hvp false N (hA N (by rw [hτ]; rfl))
    have hJ := PM.juxt hE hN
    have hJ' : PM.mem (Y ++ [(N.1, !N.2)] ++ WordNode.dualWord [(N.1, !N.2)] ++ [])
        (fun l => emittedState dim vac Y τ 1 (l.take (Y ++ [(N.1, !N.2)]).length) *
          vacState vac N (l.drop (Y ++ [(N.1, !N.2)]).length)) := PM.cast hJ (by rw [dualWord_single]; simp)
    have hC := PM.cap hJ'
    refine PM.ext (PM.cast hC (List.append_nil Y)) fun l hl => ?_
    have hlen : l.length = Y.length := hl.length
    rw [NFTerm.state_some τ hτ]
    show ∑ i : Fin (dim N.1), _ = _
    refine Finset.sum_congr rfl fun i _ => ?_
    have e₀ : l.take Y.length ++ [i.val] ++ [i.val].reverse ++ l.drop Y.length = (l ++ [i.val]) ++ [i.val] := by
      rw [List.take_of_length_le hlen.le, List.drop_of_length_le hlen.le]
      simp
    have e₁ : (l.take Y.length ++ [i.val] ++ [i.val].reverse ++ l.drop Y.length).take (Y ++ [(N.1, !N.2)]).length =
        l ++ [i.val] := by
      rw [e₀]
      exact List.take_left' (by simp [hlen])
    have e₂ : (l.take Y.length ++ [i.val] ++ [i.val].reverse ++ l.drop Y.length).drop (Y ++ [(N.1, !N.2)]).length =
        [i.val] := by
      rw [e₀]
      exact List.drop_left' (by simp [hlen])
    simp only [sumOver]
    rw [e₁, e₂]
    simp only [emittedState, vacState, one_mul, List.headD_cons, List.take_left' hlen, List.drop_left' hlen]

end Plane

end SymPlGH.Decision.Even.Open
