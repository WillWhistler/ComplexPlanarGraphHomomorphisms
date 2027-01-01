module

public import SymPlGH.Decision.Even.Open.StateWBClear
public import SymPlGH.Decision.Even.Open.StateVisit

/-!
# The disk of the cleared state of a white bigon (proof of Theorem 14.10, `Clearing`)

In the cleared state of a white bigon the two edges of the disk carry no fringes, so the disk `[φ d, d]` reads the
white corner `L⁻¹ d` and then the white corner `R d`. Each of these is the first white corner of its vertex, whose root
tree is one COPY vertex with the stack on the leaf of the deleted corner first: the corner reads the first sides of
that stack (`first_corner_stack`). So the disk reads the first sides of `psX` and then those of `psY`
(`wbClear_disk_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **The first white corner of a vertex whose root tree starts with a stack on the leaf of the next corner** reads
the first sides of the stack. -/
theorem first_corner_stack {st : OState D} (inv : StateInv Kt letters decs PM st) {r w k : D} {ds' : List D}
    {ps : StripStack} {rest : List CTree}
    (hv : (⟨r, w :: k :: ds', .copy (CForest.ofList (stackOn ps (.leaf (st.cname k)) :: rest))⟩ : VRec D) ∈ st.verts) :
    st.seg w = (stackFirst ps).map Sum.inl := by
  have halt := inv.alt_darts hv
  obtain ⟨hw, hk, -⟩ : st.black w = false ∧ st.black k = true ∧ _ := by
    cases ds' with
    | nil => exact ⟨halt.1, halt.2.1, trivial⟩
    | cons _ _ => exact ⟨halt.1, halt.2.1, trivial⟩
  have hit := inv.items _ hv
  simp only [List.map_cons, List.flatten_cons, OState.cornerItems, hw, hk, Bool.false_eq_true, ite_false,
    ite_true] at hit
  simp only [CTree.items, CForest.ofList, CForest.items, items_stackOn, stackA_eq] at hit
  have e : (stackFirst ps).map Sum.inl ++ Sum.inr (st.cname k) :: (stackB ps ++ (CForest.ofList rest).items) =
      st.seg w ++ Sum.inr (st.cname k) :: (ds'.map st.cornerItems).flatten := by
    simpa [List.append_assoc] using hit
  have h₁ : Sum.inr (st.cname k) ∉ (stackFirst ps).map (Sum.inl : ℕ → Item) := by simp
  have h₂ : Sum.inr (st.cname k) ∉ st.seg w := by
    intro h
    rcases inv.seg_items w hw _ h with ⟨n, hn⟩ | hn | hn
    · exact absurd hn (by simp)
    · exact (inv.cname_mark k hk).1 (Sum.inr.inj hn)
    · exact (inv.cname_mark k hk).2 (Sum.inr.inj hn)
  exact (split_unique e h₁ h₂).1.symm

/-- **The disk of the cleared state reads the first sides of `psX`, then those of `psY`.** -/
theorem wbClear_disk_reading (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {d : D} (h : WBAt st d) :
    (st.wbClear Kt d).deco.reading [facePerm st.S d, d] =
      (stackFirst (st.wbPsX Kt d) ++ stackFirst (st.wbPsY Kt d)).map Sum.inl := by
  obtain ⟨hoi, -, hbase, -, hcn, hwd, hvx, hvy, hfr₁, hfr₂⟩ := h.wbClear_spec laws hst
  set X := st.wbClear Kt d with hX
  have inv := hoi.inv
  have hS : X.S = st.S := OState.S_of_base hbase
  have hvx' : (⟨d, st.S.left⁻¹ d :: st.S.left⁻¹ (st.S.left⁻¹ d) :: (st.wbRecX d).1, .copy (CForest.ofList
      (stackOn (st.wbPsX Kt d) (.leaf (X.cname (st.S.left⁻¹ (st.S.left⁻¹ d)))) :: (st.wbPartsX d).2.2))⟩ : VRec D) ∈
      X.verts := by rw [hcn]; exact hvx
  have hvy' : (⟨facePerm st.S d, st.S.right d :: st.S.left⁻¹ (st.S.right d) :: (st.wbRecY d).1, .copy (CForest.ofList
      (stackOn (st.wbPsY Kt d) (.leaf (X.cname (st.S.left⁻¹ (st.S.right d)))) :: (st.wbPartsY d).2.2))⟩ : VRec D) ∈
      X.verts := by rw [hcn]; exact hvy
  have hsx := first_corner_stack inv hvx'
  have hsy := first_corner_stack inv hvy'
  -- the disk is a cycle of the face walk
  have hcyc : IsCycleList (facePerm X.S) [facePerm st.S d, d] :=
    (inv.records.whiteCycle _ (List.mem_map_of_mem hwd)).1
  have hφ : facePerm X.S (facePerm st.S d) = d := by
    have := hcyc.2.2 0 (by simp)
    simpa using this
  have hR : X.S.right (facePerm st.S d) = st.S.left⁻¹ d := by
    rw [hS] at hφ ⊢
    have e : st.S.left (st.S.right (facePerm st.S d)) = d := hφ
    exact Equiv.Perm.eq_inv_iff_eq.mpr e
  rw [Deco.reading_pair]
  simp only [Deco.fringeLegs]
  have e₁ : X.deco.right d = st.S.right d := by show X.S.right d = _; rw [hS]
  have e₂ : X.deco.right (facePerm st.S d) = st.S.left⁻¹ d := hR
  rw [e₁, e₂]
  show (List.flatMap (fun f => f.2.legs) (X.fringes (st.S.right d))).map Sum.inl ++ X.seg (st.S.left⁻¹ d) ++
    ((List.flatMap (fun f => f.2.legs) (X.fringes (st.S.left⁻¹ d))).map Sum.inl ++ X.seg (st.S.right d)) = _
  rw [hfr₁, hfr₂, hsx, hsy]
  simp

end SymPlGH.Decision.Even.Open
