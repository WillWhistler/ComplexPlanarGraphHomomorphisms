module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksSidesMap
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksTreeUp
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksDetached
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksTreeLift

/-!
# The joins of the expansion of a detached tree carry the occurrences away from the ends (Lemma 14.40, (R3))

At an interface read by ports on both sides whose ports carry the occurrences down, and whose second side's
occurrences come back to the first side away from the places a pairing leaves unpaired (`UpOn`), the joins carry the
occurrences on `S` when the letters of the first side at the unpaired places lie outside `S` (`ifaceS_upOn`).

At an interface read by ports on both sides, the joins carry the occurrences on `S` when every occurrence of either
side stands at a port of the other side at the same places, or has its letters outside `S` (`ifaceS_esc`).

In the shape of the expansion of a detached tree (`detShapeE`), for a set `S` of letters outside every run with an end
which leaves out the letters of the target of the map of the tree at the places where the occurrences of the ports of
the map and of the duals of the items do not cross (`LiftCrossOK`), the joins carry the occurrences on `S`
(`goodOn_detShapeE`). (Lemma 14.22.)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **The joins at an interface whose second side comes back to the first away from the unpaired places.** -/
theorem ifaceS_upOn {c : CExpr P.R.signature} {o Q : ℕ} {S : ℕ × ℕ → Prop} {T₁ T₂ S₁ S₂ TA SB : List (ℕ × ℕ)}
    {WA WB : List (ℕ × Bool)} {part : ℕ → Option ℕ}
    (hc : (T₁ ++ TA ++ T₂, S₁ ++ SB ++ S₂) ∈ compPairs (Cat.plusProgram ws) c o) (hl : T₁.length = S₁.length)
    (hA : SideTied Cat ws c o Q TA WA) (hB : SideTied Cat ws c o Q SB WB) (hM : PortMap Cat ws Q WA WB)
    (hU : UpOn Cat ws Q WA WB part) (hN : ∀ k x, part k = none → TA[k]? = some x → ¬ S x) :
    IfaceS Cat ws c o Q S TA SB :=
  ifaceS_tied hc hl hA hB hM fun L' w' R' kd' hW hk => by
    rcases hU L' w' R' kd' hW hk with h | h
    · exact .inl h
    · exact .inr fun p hp x hx => hN _ x (h p hp) hx

/-- **The joins at an interface read by ports on both sides, away from the occurrences that do not cross**: an
occurrence of either side stands at a port of the other side at the same places, or its letters lie outside `S`. -/
theorem ifaceS_esc {c : CExpr P.R.signature} {o Q : ℕ} {S : ℕ × ℕ → Prop} {T₁ T₂ S₁ S₂ TA SB : List (ℕ × ℕ)}
    {WA WB : List (ℕ × Bool)}
    (hc : (T₁ ++ TA ++ T₂, S₁ ++ SB ++ S₂) ∈ compPairs (Cat.plusProgram ws) c o) (hl : T₁.length = S₁.length)
    (hSA : SideTied Cat ws c o Q TA WA) (hSB : SideTied Cat ws c o Q SB WB)
    (hD : ∀ L w R kd, WA = L ++ w :: R → kd ∈ portOccs (Cat.plusProgram ws) Q w →
      PortsAt Cat ws Q WB (fun p => Cat.pLen ws L + Cat.occPos ws Q kd p) ∨
      ∀ p < Cat.qLen ws Q, ∀ x, TA[Cat.pLen ws L + Cat.occPos ws Q kd p]? = some x → ¬ S x)
    (hU : ∀ L' w' R' kd', WB = L' ++ w' :: R' → kd' ∈ portOccs (Cat.plusProgram ws) Q w' →
      PortsAt Cat ws Q WA (fun p => Cat.pLen ws L' + Cat.occPos ws Q kd' p) ∨
      ∀ p < Cat.qLen ws Q, ∀ x, TA[Cat.pLen ws L' + Cat.occPos ws Q kd' p]? = some x → ¬ S x) :
    IfaceS Cat ws c o Q S TA SB := by
  intro k x y hx hy hS
  refine ⟨fun B p hB hp hBx => ?_, fun B' p hB' hp hBy => ?_⟩
  · subst hBx
    obtain ⟨L, w, R, kd, hW, hkd, rfl, hlet⟩ := hSA.1 B p k hB hp hx
    rcases hD L w R kd hW hkd with ⟨L', w', R', kd', hW', hkd', hpos⟩ | hno
    · obtain ⟨B', hB', hlet'⟩ := hSB.2 L' w' R' kd' hW' hkd'
      refine ⟨B', hB', ?_, Relation.EqvGen.rel _ _ ⟨hB, hB', .inl (stepO_tied hc hl hlet hlet' hpos)⟩⟩
      have := hlet' p hp
      rw [hpos p hp, hy] at this
      exact (Option.some.inj this).symm
    · exact absurd hS (hno p hp _ hx)
  · subst hBy
    obtain ⟨L', w', R', kd', hW', hkd', rfl, hlet'⟩ := hSB.1 B' p k hB' hp hy
    rcases hU L' w' R' kd' hW' hkd' with ⟨L, w, R, kd, hW, hkd, hpos⟩ | hno
    · obtain ⟨B, hB, hlet⟩ := hSA.2 L w R kd hW hkd
      refine ⟨B, hB, ?_, Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
        ⟨hB, hB', .inl (stepO_tied hc hl hlet hlet' fun p hp => (hpos p hp).symm)⟩)⟩
      have := hlet p hp
      rw [hpos p hp, hx] at this
      exact (Option.some.inj this).symm
    · exact absurd hS (hno p hp x hx)

theorem compPairs_head (f g : CExpr P.R.signature) (o : ℕ) :
    ([] ++ tgtL (Cat.plusProgram ws) f o ++ [], [] ++ srcLs (Cat.plusProgram ws) g (o + leafCount f) ++ []) ∈
      compPairs (Cat.plusProgram ws) (.comp f g) o := by
  simp only [List.nil_append, List.append_nil, compPairs, tgtL, srcLs]; exact List.mem_cons_self

/-- The joins at a composite whose two sides carry no occurrence. -/
theorem ifaceOn_dead_sides {f g : CExpr P.R.signature} {o Q : ℕ}
    (hf : ∀ x ∈ tgtL (Cat.plusProgram ws) f o, Blockless Cat ws (.comp f g) o Q x)
    (hg : ∀ y ∈ srcLs (Cat.plusProgram ws) g (o + leafCount f), Blockless Cat ws (.comp f g) o Q y) :
    IfaceOn Cat ws (.comp f g) o Q (tgtL (Cat.plusProgram ws) f o) (srcLs (Cat.plusProgram ws) g (o + leafCount f)) :=
  ifaceOn_dead hf hg

/-- A letter of a leaf of the second arm whose ports have no occurrence carries none in the composite. -/
theorem blockless_right_leaf {f g d : CExpr P.R.signature} {o Q : ℕ} {x : ℕ × ℕ}
    (hd : (x.1, d) ∈ leavesFrom g (o + leafCount f))
    (hp : ∀ bp ∈ leafPorts (Cat.plusProgram ws) d, portOccs (Cat.plusProgram ws) Q bp.2 = []) :
    Blockless Cat ws (.comp f g) o Q x :=
  blockless_of_leaf (by simp only [leavesFrom, List.mem_append]; exact .inr hd) hp

/-- **The letters of the target of the map of a tree at the places its map leaves unpaired lie on runs with ends.** -/
theorem mapSpec_none_linked {e : CExpr P.R.signature} {o len : ℕ} {part : ℕ → Option ℕ}
    (h : MapSpec Cat ws e o len part) {k : ℕ} (hk : k < len) (hn : part k = none) :
    ∃ z ∈ endsAt e o, LinkedAt (Cat.plusProgram ws) e o ((tgtL (Cat.plusProgram ws) e o).getD k (0, 0)) z := by
  obtain ⟨π, hT, -, hlen, -, hp⟩ := h
  have h' := hp k hk
  rw [hn] at h'
  obtain ⟨z, hz⟩ := h'
  have hv : (TPt.t k).Valid (Cat.plusProgram ws) e o := by show k < _; rw [hlen]; exact hk
  have hl := hT.link (.t k) hv
  have hzv := hT.valid (.t k) hv
  rw [hz] at hl hzv
  exact ⟨z, hzv, hl⟩

variable (hFC : Cat.FlatCat) (hB : Backward ws) {q : ℕ} (hq : q < ws.length)
include hFC hB hq

/-- **The joins of the shape of the expansion of a detached tree carry the occurrences on a set of letters outside
every run with an end** (see the head of the file). -/
theorem goodOn_detShapeE {incl one tm two : CExpr P.R.signature} {s : Bool} {t : RTree} {l : List Item} {i j' : ℕ}
    {o : ℕ} {S : ℕ × ℕ → Prop}
    (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters) (hl : t.items = some l)
    (hY : ∀ w ∈ Cat.ports ws (dualItems l), w.1 < Cat.n1 ws)
    (hincl : ∀ o' B, ¬ OccAtO Cat ws incl o' (Cat.flatAddr ws q) B)
    (hone : ∀ o' B, ¬ OccAtO Cat ws one o' (Cat.flatAddr ws q) B)
    (htwo : ∀ o' B, ¬ OccAtO Cat ws two o' (Cat.flatAddr ws q) B)
    (honeS : ∀ o', srcLs (Cat.plusProgram ws) one o' = [])
    (htwoS : ∀ o', (srcLs (Cat.plusProgram ws) two o').length = 2)
    (htm : Cat.treeMap ws (Cat.legTag ws) i s t 2 = some (tm, j')) (hok : TreeOK Cat ws s t)
    (hsh : TreeCatShape ws t)
    (hEsc : ∀ k, k < Cat.pLen ws (Cat.ports ws (dualItems l)) →
      ¬ LiftCrossOK Cat ws (Cat.flatAddr ws q) (mapTreePorts Cat ws s t) (Cat.ports ws (dualItems l)) k →
      ¬ S ((tgtL (Cat.plusProgram ws) (.tensor (.identity (Cat.colourPort ws s true))
        (.tensor (.comp one tm) (.identity (Cat.colourPort ws s false)))) (o + leafCount incl)).getD (1 + k) (0, 0)))
    (hEF : EndFree Cat ws (detShapeE incl one tm two (Cat.crossLeft ws s false (Cat.ports ws (dualItems l)))
      (Cat.idPorts ws (Cat.ports ws (dualItems l))) (Cat.colourPort ws s true) (Cat.colourPort ws s false)) o S) :
    GoodOn Cat ws (detShapeE incl one tm two (Cat.crossLeft ws s false (Cat.ports ws (dualItems l)))
      (Cat.idPorts ws (Cat.ports ws (dualItems l))) (Cat.colourPort ws s true) (Cat.colourPort ws s false)) o
      (Cat.flatAddr ws q) S := by
  have hQ : Cat.flatAddr ws q < Cat.n0 ws := Cat.flatAddr_lt ws q hq
  set Y := Cat.ports ws (dualItems l) with hYdef
  set cT := Cat.colourPort ws s true
  set cF := Cat.colourPort ws s false
  set Q := Cat.flatAddr ws q
  set Wt := mapTreePorts Cat ws s t
  have hcT : Cat.plen ws cT = 1 := colourPort_length (hcol true)
  have hcF : Cat.plen ws cF = 1 := colourPort_length (hcol false)
  have hcTo : portOccs (Cat.plusProgram ws) Q cT = [] := portOccs_leaf_plus (hcol true) hQ false
  have hcFo : portOccs (Cat.plusProgram ws) Q cF = [] := portOccs_leaf_plus (hcol false) hQ false
  have hPL := (portMap_mapTree hFC hB hq s t l hl hok hsh).2
  have hLt : Cat.pLen ws Wt = mapTreeLen Cat ws t := pLen_mapTreePorts s t hok
  have hspec := fun o' => mapSpec_treeMap i s hcol t 2 tm j' htm hok o'
  have html : ∀ o', (tgtL (Cat.plusProgram ws) tm o').length = Cat.pLen ws Wt := fun o' => by
    obtain ⟨π, -, -, hlen, -⟩ := hspec o'; rw [length_tgtL, hlen, hLt]
  have hGtm := fun o' => (blocks_treeMap hQ i s t 2 tm j' htm hok o').1
  have hStm := fun o' => (blocks_treeMap hQ i s t 2 tm j' htm hok o').2
  have hY' : ∀ w ∈ Y.reverse, w.1 < Cat.n1 ws := fun w hw => hY w (List.mem_reverse.mp hw)
  have hCL := fun o' => sideTied_crossLeftRev (Q := Q) hQ s false (hcol false) Y.reverse hY' o'
  rw [List.reverse_reverse] at hCL
  unfold detShapeE at hEF ⊢
  set L2e : CExpr P.R.signature := .tensor (.identity cT) (.tensor (.comp one tm) (.identity cF)) with hL2e
  set L3e : CExpr P.R.signature := .tensor (.identity cT) (Cat.crossLeft ws s false Y) with hL3e
  set L4e : CExpr P.R.signature := .tensor two (Cat.idPorts ws Y) with hL4e
  set oL := o + leafCount incl with hoL
  set oA := oL + leafCount (CExpr.identity (S := P.R.signature) cT) with hoA
  set oT := oA + leafCount one with hoT
  set oM := oL + leafCount L2e with hoM
  set oN := oM + leafCount L3e with hoN
  -- the pieces
  have hEFtm : EndFree Cat ws tm oT S := hEF.comp_right.comp_left.tensor_right.tensor_left.comp_right
  have hOT : GoodE Cat ws (.comp one tm) oA Q :=
    GoodE.comp (goodE_dead (hone _)) (hGtm _) (ifaceOn_dead
      (fun x hx => blockless_dead_left (hone _) (tgtL_lt Cat ws one hx))
      (fun y hy => oneSrcDead_lift (hStm _) (fun e he => by simp only [leavesFrom, List.mem_append]; exact .inr he) hy))
  have hG2 : GoodOn Cat ws L2e oL Q S :=
    GoodOn.of_goodE ((goodE_identity cT oL Q).tensor (hOT.tensor (goodE_identity cF _ Q)))
  have hG3 : GoodE Cat ws L3e oM Q := (goodE_identity cT oM Q).tensor (hCL _).2.2
  have hG4 : GoodE Cat ws L4e oN Q := (goodE_dead (htwo _)).tensor (goodE_idPorts' Y _ Q)
  -- the interface of the third and fourth layers
  have hA34 : SideTied Cat ws (.comp L3e L4e) oM Q (tgtL (Cat.plusProgram ws) L3e oM) ([cT] ++ (cF :: Y)) :=
    (sideTied_tensor_tgt (sideTied_identity_tgt cT oM Q)
      (hCL (oM + leafCount (CExpr.identity (S := P.R.signature) cT))).2.1
      (by rw [length_tgtL_zero_offset]; exact length_tgtL_identity'' cT)).comp_left'
      fun x hx => (tgtL_lt Cat ws L3e hx).2
  have hB34 : SideTied Cat ws (.comp L3e L4e) oM Q (srcLs (Cat.plusProgram ws) L4e oN) ([cT, cF] ++ Y) :=
    (sideTied_tensor_src (W₁ := [cT, cF]) (sideTied_dead (c := two) (o := oN) (Q := Q)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro w (rfl | rfl) <;> assumption)
      (fun x _ B p hB _ _ => htwo _ B hB)) (sideTied_idPorts_src Y (oN + leafCount two) Q)
      (by rw [htwoS]; simp [PlusCatalogue.pLen, hcT, hcF])).comp_right'
      fun x hx => (srcLs_lt Cat ws L4e hx).1
  have hI34 : IfaceOn Cat ws (.comp L3e L4e) oM Q (tgtL (Cat.plusProgram ws) L3e oM)
      (srcLs (Cat.plusProgram ws) L4e oN) :=
    ifaceOn_tied (compPairs_head L3e L4e oM) rfl hA34 hB34 (PortMap.refl Q _) (PortMap.refl Q _)
  have hG34 : GoodOn Cat ws (.comp L3e L4e) oM Q S :=
    GoodOn.comp (GoodOn.of_goodE hG3) (GoodOn.of_goodE hG4) (IfaceS.of_ifaceOn hI34)
  -- the interface of the second and third layers
  have hTT : SideTied Cat ws tm oT Q (tgtL (Cat.plusProgram ws) tm oT) Wt := sideTied_treeMap hQ i s hcol t 2 tm j' htm hok oT
  have hA23 : SideTied Cat ws (.comp L2e (.comp L3e L4e)) oL Q (tgtL (Cat.plusProgram ws) L2e oL)
      ([cT] ++ (Wt ++ [cF])) :=
    (sideTied_tensor_tgt (sideTied_identity_tgt cT oL Q)
      (sideTied_tensor_tgt (sideTied_comp_tgt (f := one) hTT) (sideTied_identity_tgt cF _ Q)
        (by rw [tgtL_comp, length_tgtL_zero_offset]; exact html 0))
      (by rw [length_tgtL_zero_offset]; exact length_tgtL_identity'' cT)).comp_left'
      fun x hx => (tgtL_lt Cat ws L2e hx).2
  have hS3 : SideTied Cat ws L3e oM Q (srcLs (Cat.plusProgram ws) L3e oM) ([cT] ++ (Y ++ [cF])) :=
    sideTied_tensor_src (sideTied_identity_src cT oM Q)
      (hCL (oM + leafCount (CExpr.identity (S := P.R.signature) cT))).1
      (by rw [length_srcLs_zero_offset, srcLs_identity', length_lts]; simp [PlusCatalogue.pLen])
  have hB23 : SideTied Cat ws (.comp L2e (.comp L3e L4e)) oL Q (srcLs (Cat.plusProgram ws) (.comp L3e L4e) oM)
      ([cT] ++ (Y ++ [cF])) :=
    (sideTied_comp_src (g := L4e) hS3).comp_right' fun x hx => (srcLs_lt Cat ws (.comp L3e L4e) hx).1
  have h1 : Cat.pLen ws [cT] = 1 := by simp [PlusCatalogue.pLen, hcT]
  -- the ports at the interface of the second and third layers: those that do not cross have letters outside `S`
  have hside : ∀ {A B : List (ℕ × Bool)}, Cat.pLen ws A = Cat.pLen ws Y →
      (∀ k, LiftCrossOK Cat ws Q Wt Y k →
        ∀ L₂ w R₂ kd, A = L₂ ++ w :: R₂ → kd ∈ portOccs (Cat.plusProgram ws) Q w →
          Covers Cat ws Q L₂ kd k → PortsAt Cat ws Q B (fun p => Cat.pLen ws L₂ + Cat.occPos ws Q kd p)) →
      ∀ L w R kd, [cT] ++ (A ++ [cF]) = L ++ w :: R → kd ∈ portOccs (Cat.plusProgram ws) Q w →
        PortsAt Cat ws Q ([cT] ++ (B ++ [cF])) (fun p => Cat.pLen ws L + Cat.occPos ws Q kd p) ∨
        ∀ p < Cat.qLen ws Q, ∀ x, (tgtL (Cat.plusProgram ws) L2e oL)[Cat.pLen ws L + Cat.occPos ws Q kd p]? = some x →
          ¬ S x := by
    intro A B hAY hcross L w R kd hW hk
    rcases split_ports hW with ⟨R₁, hW₁, -⟩ | ⟨L₂, hW₂, rfl⟩
    · obtain ⟨rfl, rfl⟩ := single_split hW₁
      rw [hcTo] at hk; simp at hk
    · rcases split_ports hW₂ with ⟨R₁, hW₃, -⟩ | ⟨L₃, hW₄, rfl⟩
      · by_cases hcr : PortsAt Cat ws Q B (fun p => Cat.pLen ws L₂ + Cat.occPos ws Q kd p)
        · left
          have := (hcr.append_left [cF]).append_right [cT]
          convert this using 2
          rw [pLen_append, Nat.add_assoc]
        · right
          intro p hp x hx
          have hkp : Cat.pLen ws L₂ + Cat.occPos ws Q kd p < Cat.pLen ws Y := by
            have h' := runOccPos_lt Cat ws Q hk hp
            have e : Cat.pLen ws A = Cat.pLen ws L₂ + Cat.plen ws w + Cat.pLen ws R₁ := by
              rw [hW₃, pLen_append, pLen_cons]; omega
            omega
          intro hSx
          refine hEsc _ hkp (fun hok' => hcr (hcross _ hok' L₂ w R₁ kd hW₃ hk ⟨p, hp, rfl⟩)) ?_
          have e : (tgtL (Cat.plusProgram ws) L2e oL).getD (1 + (Cat.pLen ws L₂ + Cat.occPos ws Q kd p)) (0, 0) = x := by
            rw [List.getD_eq_getElem?_getD]
            rw [pLen_append, h1, Nat.add_assoc] at hx
            rw [hx]; rfl
          rw [hL2e] at e
          rw [e]; exact hSx
      · obtain ⟨rfl, rfl⟩ := single_split hW₄
        rw [hcFo] at hk; simp at hk
  have hI23 : IfaceS Cat ws (.comp L2e (.comp L3e L4e)) oL Q S (tgtL (Cat.plusProgram ws) L2e oL)
      (srcLs (Cat.plusProgram ws) (.comp L3e L4e) oM) :=
    ifaceS_esc (compPairs_head L2e (.comp L3e L4e) oL) rfl hA23 hB23
      (hside hPL fun k h => h.1)
      (hside rfl fun k h => h.2)
  have hGX : GoodOn Cat ws (.comp L2e (.comp L3e L4e)) oL Q S := GoodOn.comp hG2 hG34 hI23
  -- the interface of the inclusion
  refine GoodOn.comp (GoodOn.of_goodE (goodE_dead (hincl _))) hGX (IfaceS.of_ifaceOn (ifaceOn_dead
    (fun x hx => blockless_dead_left (hincl _) (tgtL_lt Cat ws incl hx)) (fun y hy => ?_)))
  have hy' : y ∈ srcLs (Cat.plusProgram ws) L2e oL := by simpa [srcLs, runSrc] using hy
  rw [hL2e, srcLs_tensor, srcLs_tensor, List.mem_append, List.mem_append] at hy'
  have hcomp : srcLs (Cat.plusProgram ws) (.comp one tm) oA = [] := by
    simpa [srcLs, runSrc] using honeS oA
  rw [hcomp] at hy'
  rcases hy' with hy' | hy' | hy'
  · rw [srcLs_identity', show Cat.plen ws cT = 1 from hcT] at hy'
    simp [lts] at hy'
    subst hy'
    exact blockless_right_leaf (d := .identity cT) (by simp only [leavesFrom, List.mem_append, hL2e]; simp [hoL, hoA])
      (fun bp hbp => by simp only [leafPorts, List.mem_singleton] at hbp; subst hbp; exact hcTo)
  · simp at hy'
  · rw [srcLs_identity', show Cat.plen ws cF = 1 from hcF] at hy'
    simp [lts] at hy'
    subst hy'
    exact blockless_right_leaf (d := .identity cF) (by simp only [leavesFrom, List.mem_append, hL2e]; simp [hoL, hoA])
      (fun bp hbp => by simp only [leafPorts, List.mem_singleton] at hbp; subst hbp; exact hcFo)

end SymPlGH.Paper.Section14Record
