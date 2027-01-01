module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafFinalState
public import SymPlGH.Paper.Section14RecordMoveShadedLeafFinalDigonSum

/-!
# The content of the closed record after the final digon (Lemma 14.9(b) with Lemma 14.22, proof of Lemma 14.23)

The box of the closed tree of the hub placed by the pipeline is the box of its normal form or the number `n`; with
its cups both read the same (`SlAt.hub_boxOf_eq`). The content of the one face after the final digon is the sum over
the labels of the contour of the closed tree of the hub of the content of `W` with the closed tree of the leaf retired
times the box of the hub; on the state this is the outer map after the move times the detached tree of the hub summed
over the colours of the marks, summed over its legs: the end strip of the state after the move (`SlAt.final_content`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The box of the hub placed by the pipeline reads as the box of its normal form**, with the cups, at index lists
of the length of the string of the contour of the closed tree of the hub. -/
theorem hub_boxOf_eq (laws : KitLaws Kt letters decs) {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} (hT : DetachedTestSpec K Kt letters decs test scale)
    (hBF : DetachedBoxForm K Kt letters decs test scale) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) {N' : ℕ}
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N') (o : List ℕ)
    (ho : o.length = (itemsString (r.slProgram d) (r.slTh₀ d).contour).length) :
    (slCupVal K.A.dim (r.slProgram d) (slStubCups (r.slProgram d) (r.slTh₀ d) (r.slStubs d))
        (slBoxOfVal K ops scale (r.slHubTree d) (r.slProgram d) N')).f o [] =
      (slCupVal K.A.dim (r.slProgram d) (slStubCups (r.slProgram d) (r.slTh₀ d) (r.slStubs d))
        (slBoxVal K ops scale (r.slHubTree d) (r.slProgram d) N')).f o [] := by
  obtain ⟨-, hbank, hsrc, -, -, -, htgt, -, hDet, hU⟩ := h.hub_box laws hBF hfin hside hN'
  obtain ⟨hfit, hTb⟩ := h.hub_cups hfin hside
  unfold slBoxOfVal
  split
  · rename_i hE
    set ws := r.slProgram d with hws
    have hlt : r.slHubTree d = .equality .nil := by
      revert hE; cases r.slHubTree d with
      | equality cs => cases cs <;> simp [RTree.isEmptyEquality]
      | _ => simp [RTree.isEmptyEquality]
    have hc0 : (r.slHubTree d).contour = [] := by rw [hlt]; rfl
    have hW0 : WordNode.dualWord (itemsString ws (r.slHubTree d).contour) = [] := by rw [hc0]; rfl
    refine slCupVal_congr_len K.A.dim ws _ [] _ _ (by rw [← hW0]; exact hfit) ?_ ?_ ?_ _ ?_
    · rfl
    · show (K.detached (r.slHubTree d) ws N').tgt = []
      rw [htgt, hDet, hU hE]; rfl
    · intro l hl
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero hl
      subst hl0
      rw [slUnitVal_f ops]
      have hN'' := hN'
      rw [hlt] at hN'' hsrc
      rw [hlt]
      exact (slBoxVal_empty hT ops r.graph _ (Record.sl_norm_y h.run d shadedKit₀ false).backward
        (fun p hp => (sl_prog_ne_on h.run d h.on p hp).1) hN'' hbank hsrc nm).symm
    · rw [← hW0, hTb, ho, length_dualWord']
  · rfl

/-- **The content of the closed record after the final digon is the end strip of the state after the move**: the
outer map of the end strip at no legs is the content of the one face of the record after the move. -/
theorem final_content (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hK : K.DetachedLocal) (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) {N N' : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N') :
    (k.finalEnd Kt).outerMap [] = (rfVal K (r.slRf₄F ops scale d N N')).f [] [] := by
  have hdim : K.A.dim = Kt.dim := h.den.1
  obtain ⟨-, hrec⟩ := h.rf₄F_value laws hK PL ops M hbl hBF hfin hside hN hN'
  have hstr := h.hub_string laws hcp hfin hside
  have hbox := fun o ho => h.hub_boxOf_eq laws hT hBF ops hfin hside hN' o ho
  have hp := h.pieces
  have spot := h.spot
  have hu := h.uinv
  have hb := h.black
  have hmv := h.move
  have hcd := h.away
  obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h.valid h.den h.uinv (h.dart ▸ h.applies)
  have hsh := SLCase.Valid.shoreX h.valid
  obtain ⟨pl, move₁, dat, fresh, hk⟩ := h.lyd_case hfin hside
  have hW := fun ℓ hℓ => h.final_W_value laws hcp hK PL ops M hbl hT hBF hfin hside hN dat fresh hk ℓ hℓ
  subst hk
  have inv : StateInv Kt letters decs PM ((st.liftAt c).blNorm y true) :=
    SLCase.Valid.stateInv hu hp spot hb hmv hcd h.valid
  have hm : ¬ ((st.liftAt c).blNorm y true).markedP (((st.liftAt c).blNorm y true).blU pl true) := move₁.2.1
  have hnd := hub_legs_nodup inv dat fresh
  have hd0 := h.dart
  subst hd0
  have hv' : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
      (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
  have hw := (List.cons.inj (hv'.symm.trans dat.verts)).1
  have hNf : test (false, r.slHubTree (e y).val, r.slProgram (e y).val) = some N' := by rw [hside] at hN'; exact hN'
  have hH : ((st.liftAt c).blNorm y true).blH pl true = pl.e₁ := by
    show ((st.liftAt c).blNorm y true).S.left⁻¹ (((st.liftAt c).blNorm y true).S.right
      (((st.liftAt c).blNorm y true).bbE₂ pl)) = _
    exact dat.h₂_eq inv
  have hR₁ : ((st.liftAt c).blNorm y true).S.right (((st.liftAt c).blNorm y true).blR pl true) = pl.e₁ :=
    ((st.liftAt c).blNorm y true).C.pairInvolutive _
  have hTL : pl.Tx.legs = itemLegs (((st.liftAt c).blNorm y true).seg pl.e₁) := by
    rw [← OState.itemLegs_items, dat.itemsX inv]
  rw [hH, hR₁] at hstr
  set L := pl.Tx.stripMarks.legs ++ (((st.liftAt c).blNorm y true).bbXg pl Kt).legs with hL
  have hLeq : L = itemLegs (((st.liftAt c).blNorm y true).seg pl.e₁) ++
      intervalLegs (((st.liftAt c).blNorm y true).bbI pl) ++ pl.zLx ++ pl.zpx.reverse := by
    rw [hL, CTree.legs_stripMarks, fresh.xg_legs, hTL]
    simp only [List.append_assoc]
  have hstr' : itemsString (r.slProgram (e y).val) (r.slTh₀ (e y).val).contour =
      L.map ((st.liftAt c).blNorm y true).ltr := by
    rw [hstr, hLeq]
    simp only [List.append_assoc]
    rfl
  -- the end strip
  show ∑ a : Fin Kt.q, ∑ b : Fin Kt.q,
    (((st.liftAt c).blNorm y true).lydNext Kt move₁).value Kt a.val b.val = _
  rw [lyd_next_sum hu hp spot laws hcp hb hmv hcd dat fresh move₁]
  have hperm : (((st.liftAt c).blNorm y true).bdTree pl Kt).legs.Perm L := by
    rw [hL, CTree.legs_stripMarks]; exact lyd_bdTree_legs inv dat hm
  rw [sumVars_perm _ hperm (hperm.nodup_iff.mpr hnd),
    sumVars_eq_sumOver Kt.dim (((st.liftAt c).blNorm y true).lydNext Kt move₁).ltr L]
  have hX : ∀ (W : Word) (f : List ℕ → ℂ), sumOver Kt.dim W f = sumOver K.A.dim W f := fun W f => by rw [hdim]
  rw [hX, hrec, SymPlGH.Record.Direct.sumOver_dualWord, hstr']
  refine sumOver_congr K.A.dim _ fun l hl => ?_
  have hlen : l.length = L.length := by have := valid_length hl; simpa using this
  set ℓ := assign (fun _ => 0) L l with hℓdef
  have hmap : L.map ℓ = l := map_assign _ L l hnd hlen
  have hℓ : ∀ n ∈ L, ℓ n < Kt.dim (((st.liftAt c).blNorm y true).ltr n).1 := by
    have hl' := hl
    rw [← hmap, hdim] at hl'
    exact forall_of_valid_map_sl hl'
  have hv : Valid Kt.dim (itemsString (r.slProgram (e y).val) (r.slTh₀ (e y).val).contour) (L.map ℓ) := by
    rw [hstr']; exact valid_map_sb hℓ
  obtain ⟨hlg, hbv⟩ := sl_hub_box_lyd laws ops hT hBF h.den hu h.run h.on hp spot h.applies hside hfin
    ((st.liftAt c).blNorm y true) pl _
    rfl rfl rfl he1 hsh hw inv dat fresh hnd hNf ℓ hv
  rw [hlg] at hbv
  have hW' := hW ℓ (by rw [← hLeq]; exact hℓ)
  rw [← hLeq] at hW'
  rw [List.reverse_reverse, hbox _ (by rw [List.length_reverse, hlen, hstr', List.length_map]), ← hmap, hbv, hW',
    mul_comm]

end SlAt

end SymPlGH.Paper.Section14Record
