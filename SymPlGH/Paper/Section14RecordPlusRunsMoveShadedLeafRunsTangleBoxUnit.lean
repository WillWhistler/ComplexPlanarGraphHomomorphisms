module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxRetire

/-!
# The box of a closed tree with no legs, with its cups, is a state (Lemma 14.40, Lemma 14.22)

When the normal form of a closed tree is the equality tensor with no further leg, its box is the number `n`
(`slUnitBox`): a local tensor with no legs, a state with no places. The tree with its crossings on legs that end nowhere
removed reads nothing, so there is no regrouping along it; the cups of these crossings and the regrouping along an
output list make it a state whose places are paired as the map of the tree pairs them (`sspec_unitRetire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Unit

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The box of a closed tree with no legs, with its cups and the regrouping along an output list, is a state**
whose places are paired as the map of the tree pairs them. -/
theorem sspec_unitRetire (ops : KitFormOps K Kt letters bank Gen) (t₀ : RTree)
    (stubs : List (ℕ × ℕ × Bool)) (V C : List (ℕ × Bool)) (r : Record)
    (hcs : t₀.clearStubs.contour = []) (hout : C.map (fun x => (x.1, !x.2)) ++ V.reverse ≠ [])
    (hnodes : ∀ x ∈ t₀.contour, x.1 < r.program.length) (hVC : ∀ x ∈ C ++ V, x.1 < r.program.length)
    (hk : t₀.keys.Nodup) (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross)
    {R : Record}
    (hR : (slRegroupOut V (some C) (slCupChain r.program (slStubCups r.program t₀ stubs)
      (slRegroup t₀.clearStubs.contour.reverse (slUnitBox ops r)))).1.Extends R)
    (hT : R.WellTyped K) (hsome : ∀ j, j < R.exprs.length → ∃ x, Record.plusAt Cat (Cat.legTag R.program) K R j = some x)
    (hw₀ : WidthOK Cat R.program t₀)
    (hword : (C.map (fun x => (x.1, !x.2)) ++ V.reverse).flatMap
      (fun x => WordNode.dualWord (crossWord R.program x.1 x.2)) = mapTreeWord R.program t₀) (o : ℕ) :
    ∃ x t', Record.ExpAt Cat K R (slRegroupOut V (some C) (slCupChain r.program (slStubCups r.program t₀ stubs)
        (slRegroup t₀.clearStubs.contour.reverse (slUnitBox ops r)))).2.node x t' ∧
      SSpec (Cat.plusProgram R.program) x o (lamW Cat (mapTreeWord R.program t₀)) (mapTreePart Cat R.program t₀) ∧
      itemsWord R.program t' = mapTreeWord R.program t₀ ∧ ∀ it ∈ t', it.InProgram R.program := by
  set n := r.exprs.length with hn
  set rb := slUnitBox ops r with hrb
  have hreg : slRegroup t₀.clearStubs.contour.reverse rb = rb := by
    unfold slRegroup; rw [hcs]; simp
  rw [hreg] at hR ⊢
  set rbc := slCupChain r.program (slStubCups r.program t₀ stubs) rb with hrbc
  set cs' := C.map (fun x => (x.1, !x.2)) ++ V.reverse with hcs'
  have hrbo : slRegroupOut V (some C) rbc = slRegroup cs' rbc := rfl
  rw [hrbo] at hR ⊢
  set es : List ENode := [.fixed ops.unitTag [] [], .scalar ops.qConst n, .fixed ops.unitTag [] [],
    .scalar ops.qConst (n + 2)] with hes
  have hrb1 : rb.1 = r.pushExprs es := rfl
  have hrb2 : rb.2.node = n + 3 := rfl
  have hge : ∀ i (e : ENode), es[i]? = some e → rb.1.exprs[n + i]? = some e := fun i e h => by
    rw [hrb1]; exact pushExprs_getElem? r es i e h
  have hrb_lt : rb.2.node < rb.1.exprs.length := by
    have := (List.getElem?_eq_some_iff.mp (hge 3 _ rfl)).1; rw [hrb2]; exact this
  have hpg : r.program.length ≤ rb.1.program.length := by rw [hrb1, Record.pushExprs_program]
  have hcupn : ∀ c ∈ slStubCups r.program t₀ stubs, c.2.2.1 < rb.1.program.length := by
    intro c hc
    obtain ⟨b, hb⟩ := slStubCups_nodes r.program t₀ stubs hk hmine c hc
    exact lt_of_lt_of_le (hnodes (c.2.2.1, b) hb) hpg
  obtain ⟨eC, ltC, expC⟩ := slCupChain_chainE (Cat := Cat) (K := K) r.program (slStubCups r.program t₀ stubs) hrb_lt hcupn
  have hpc : r.program.length ≤ rbc.1.program.length := le_trans hpg eC.programLength_le
  obtain ⟨eO, -, -⟩ := slRegroup_expAt Cat K (cs := cs') hout ltC
  have hRc : rbc.1.Extends R := slExt_trans eO hR
  have hRb : rb.1.Extends R := slExt_trans eC hRc
  -- the unit box
  have hR2 := hRb.getElem?_mg (hge 2 _ rfl)
  have hR3 := hRb.getElem?_mg (hge 3 _ rfl)
  obtain ⟨x0, hx0⟩ := hsome (n + 2) (List.getElem?_eq_some_iff.mp hR2).1
  obtain ⟨k, hkf, rfl⟩ := plusAt_fixed_shape (Cat := Cat) (K := K) hR2 hx0
  obtain ⟨hl3, hp3⟩ := plusAt_scalar_sl Cat K hR3 (by omega)
  have hl2 : R.exprLegs K (n + 2) = some ([], []) := by
    obtain ⟨hj, hej⟩ := exprs_get_of_getElem? hR2
    rw [exprLegs_eq K R (n + 2) hj, hej]; rfl
  have hfw := Cat.fixed_words _ _ _ k hkf
  have hu : ∀ a ∈ Cat.flatW (legWord R.program []), a ∈ Cat.letters := by simp [legWord, PlusCatalogue.flatW]
  obtain ⟨π0, h01, h02, h03, -, -⟩ := wrapOcc_ends (Cat := Cat) R.program (n + 2) 0 k _ _ hu hu
    (by rw [hfw.1]; simp [PlusCatalogue.flatW]) (by rw [hfw.2]; simp [PlusCatalogue.flatW]) o
  have hs0 : SSpec (Cat.plusProgram R.program)
      (Cat.wrapOcc R.program (Cat.legTag R.program (n + 2) 0) k (Cat.flatW (legWord R.program []))
        (Cat.flatW (legWord R.program []))) o (lamW Cat (mapTreeWord R.program t₀.clearStubs))
      (mapTreePart Cat R.program t₀.clearStubs) := by
    have hz : lamW Cat (mapTreeWord R.program t₀.clearStubs) = 0 := by
      rw [mapTreeWord_eq, hcs]; rfl
    rw [hz]
    refine ⟨π0, h01, by rw [h02]; simp [legWord, PlusCatalogue.flatW], by rw [h03]; simp [legWord, PlusCatalogue.flatW],
      fun k hk => absurd hk (by omega)⟩
  have hx0' : Record.ExpAt Cat K R rb.2.node _ [] := ⟨by rw [hrb2, hp3]; exact hx0, by rw [hrb2, hl3, hl2]⟩
  -- the cups
  obtain ⟨l2, x2, t2, hch, hf, hx2⟩ := expC R hRc hT _ _ hx0'
  have hB := slStubCups_build Cat R.program (fun _ _ _ => 0) t₀ stubs hk hmine hw₀
  have hst : slStubCups R.program t₀ stubs = slStubCups r.program t₀ stubs := by
    obtain ⟨more, hm⟩ := hRb.program
    rw [hrb1, Record.pushExprs_program] at hm
    rw [hm, slStubCups_extend _ _ _ _ hnodes]
  rw [hst] at hB
  obtain ⟨hs2, hw2, hin2⟩ := sspec_cupChain hB o hch hf
    (by rw [mapTreeWord_eq, hcs]; rfl) (fun it h => by simp at h) hs0
  -- the regrouping along the output list
  obtain ⟨t3, hx3, hs3, hw3, hin3⟩ := sspec_slRegroup (Cat := Cat) (K := K) hout ltC
    (fun x hx => by
      simp only [hcs', List.mem_append, List.mem_map, List.mem_reverse] at hx
      rcases hx with ⟨y, hy, rfl⟩ | hx
      · exact lt_of_lt_of_le (hVC y (List.mem_append_left _ hy)) hpc
      · exact lt_of_lt_of_le (hVC x (List.mem_append_right _ hx)) hpc)
    hR hT hx2 o hs2 hword
  exact ⟨_, t3, hx3, hs3, hw3, hin3⟩

end Unit

end SymPlGH.Paper.Section14Record
