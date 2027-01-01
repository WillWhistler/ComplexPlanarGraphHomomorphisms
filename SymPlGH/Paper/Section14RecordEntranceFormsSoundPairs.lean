module

public import SymPlGH.Paper.Section14RecordEntranceFormsSoundFaces

/-!
# The forms of the pairs and the faces of `D₀` (Lemma 14.21, proof of Lemma 14.23, `Boxes`)

A pair of sectors (the box of an edge rotated across the dual of its right wire, beside the right sector, closed,
rotated across the dual of its left wire, beside the left sector, closed) is written with a good form
(`pairStep_good`); so are the contents of the faces, against their walks (`faceStep_good`), and the fixed scalars
of the entrance (`scalarsStep_good`). So every form stored in `entranceWithForms` is good, and the forms of the record
are sound, with their items, bank wires and generated maps (`entranceWithForms_forms`).

Proof of Lemma 14.23, `Boxes`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable {C : EntranceCodes} {x : Input D} {wt : PublicExteriorSite (seedGraph x) → ℕ}
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ops : KitFormOps K Kt letters bank Gen} {B : EntranceBoxData} {banks : List ℕ}

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

variable (hk : EntranceFormsKit C x wt ops B)
include hk

/-- **A pair of sectors** of an unshaded face, the right shore first, is written with a good form. -/
theorem pairStep_good (dR dL : Fin (board D x).dartCount) (hR : icol x dR = false) (hL : icol x dL = false)
    (shR : shoreSide (ihost x dR) = true) (shL : shoreSide (ihost x dL) = false) (r : Record)
    (hr : r.program = (entranceBase C x wt K banks).program) (hw : r.WellTyped K)
    (hcov : ∀ b ∈ (pairBankW C x wt ops B dR dL).1, b ∈ banks) :
    (pairStep C x wt ops B banks dR dL r).1.GoodForm K Kt bank Gen (pairStep C x wt ops B banks dR dL r).2 := by
  have hbw := bankWords (bank := bank) hr
  have hPA : ProgramAgrees C x wt r := fun p hp => by rw [hr]; exact baseWord_lt hp
  have cov := fun b h => hcov b (mem_pairBankW C x wt ops B dR dL b h)
  have hdim := hk.dim
  have PL := hk.pass
  have M := hk.closure
  set cT : Letter := (C.classWire true 1 1, false) with hcT
  set cF : Letter := (C.classWire false 1 1, false) with hcF
  have hTb := keepNode_lt (C := C) (wt := wt) (dartSite x dR) (ef_sectorIndex_lt x dR hR)
  have hFb := keepNode_lt (C := C) (wt := wt) (dartSite x dL) (ef_sectorIndex_lt x dL hL)
  have hdTb := keepDual_lt (C := C) (wt := wt) (dartSite x dR) (ef_sectorIndex_lt x dR hR)
  have hdFb := keepDual_lt (C := C) (wt := wt) (dartSite x dL) (ef_sectorIndex_lt x dL hL)
  have wT : r.program.word (dartKeep x dR) = [cT] := by
    rw [hr, baseWord_lt (i := dartKeep x dR) hTb]
    have := efWord_keepNode C x wt hk.classWires (dartSite x dR) (sectorIndex x dR) (ef_sectorIndex_lt x dR hR)
    rw [show shoreSide (dartSite x dR) = true from shR] at this
    exact this
  have wF : r.program.word (dartKeep x dL) = [cF] := by
    rw [hr, baseWord_lt (i := dartKeep x dL) hFb]
    have := efWord_keepNode C x wt hk.classWires (dartSite x dL) (sectorIndex x dL) (ef_sectorIndex_lt x dL hL)
    rw [show shoreSide (dartSite x dL) = false from shL] at this
    exact this
  have wdT : r.program.word (dartKeepDual x dR) = [(C.classWire true 1 1, true)] := by
    rw [hr, baseWord_lt (i := dartKeepDual x dR) hdTb]
    have := efWord_keepDual C x wt hk.classWires (dartSite x dR) (sectorIndex x dR) (ef_sectorIndex_lt x dR hR)
    rw [show shoreSide (dartSite x dR) = true from shR] at this
    exact this
  have wdF : r.program.word (dartKeepDual x dL) = [(C.classWire false 1 1, true)] := by
    rw [hr, baseWord_lt (i := dartKeepDual x dL) hdFb]
    have := efWord_keepDual C x wt hk.classWires (dartSite x dL) (sectorIndex x dL) (ef_sectorIndex_lt x dL hL)
    rw [show shoreSide (dartSite x dL) = false from shL] at this
    exact this
  -- the box of the edge, rotated across the dual of its right wire
  obtain ⟨eR, eL, ef, eg⟩ := hk.boxes.edge
  have hW : legWord r.program [dartKeep x dR, dartKeep x dL] = edgeWord C := by
    simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [wT, wF]; rfl
  have hb := boxStep_good ops banks (bankBase C x wt) B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r hbw
    eR eL (fun b hb => cov b (Or.inl hb)) (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [wT]; rfl
      · rw [wF]; rfl) (by rw [hW]; exact ef) (by rw [hW]; exact eg) hw
  have hbok := boxStep_ok K banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r
  have he := rotStep_good ops hdim PL M hk.rotInv hk.bankLetters hb (dartKeepDual x dR) (a := cT) (R := [cF])
    (by rw [hbok.1.1.program, wdT]; rfl)
    (by rw [hbok.1.1.program]; exact onWord_base hk hr hdTb)
    (by rw [boxTgt, hW]; rfl)
  set e := rotStep ops (dartKeepDual x dR) 1
    (boxStep banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r) with he_def
  have heok := rotStep_ok K ops (dartKeepDual x dR) 1 hbok.1
  have hep : e.1.program = r.program := heok.1.1.program
  have tE : (nodeValue K e.1 e.2.node).tgt = [cF, cT] := by
    rw [heok.2]
    show (nodeValue K _ _).tgt.drop 1 ++ (nodeValue K _ _).tgt.take 1 = _
    rw [boxTgt, hW]; rfl
  -- the right sector beside it, closed at the right wire
  obtain ⟨hsR, TR, tR, lR⟩ := dartStep_good hk dR hR e.1 (hep.trans hr) he.typed (fun b hb => cov b (Or.inr (Or.inr (Or.inl hb))))
  have keR : (e.2.right, e.2.left) = rotW C x wt ops (dartKeepDual x dR) B.eR B.eL := by
    show (Option.map _ B.eR, Option.map _ B.eL) = _
    rw [hbok.1.1.program, hr, baseWord_lt (i := dartKeepDual x dR) hdTb]; rfl
  replace keR := Prod.ext_iff.mp keR
  dsimp only at keR
  have ksR := Prod.ext_iff.mp (dartStep_sides C x wt ops B banks dR hR e.1 (hPA.ext heok.1.1))
  dsimp only at ksR
  set sR := dartStep C x wt ops B banks dR e.1 with hsR_def
  have hsRok := dartStep_val C x wt K ops B banks dR e.1
  have hsRp : sR.1.program = r.program := hsRok.1.1.program.trans hep
  have hj₁ := juxtStep_good ops banks _ hdim M (f₁ := e.2) (rf := sR) (by rw [hsRp]; exact hbw) (fun b hb => cov b (by
      rw [keR.1, keR.2, ksR.1, ksR.2] at hb
      simp only [List.mem_append] at hb
      rcases hb with ((((h | h) | h) | h) | h) | h
      · exact Or.inr (Or.inl (List.mem_append_left _ h))
      · exact Or.inr (Or.inl (List.mem_append_right _ h))
      · exact Or.inr (Or.inr (Or.inl (dartW_sides_mem C x wt ops B dR b (List.mem_append_left _ h))))
      · exact Or.inr (Or.inr (Or.inl (dartW_sides_mem C x wt ops B dR b (List.mem_append_right _ h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_append_left _ h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_append_right _ h)))))) (he.ext hsRok.1.1 hsR.typed) hsR
  have hj₁ok := juxtStep_ok K banks (bankBase C x wt) ops e.2 (r := sR.1) (rf := sR) ⟨Extends.refl _, hsRok.1.2⟩
    (lt_of_lt_of_le heok.1.2 hsRok.1.1.length_le)
  set J₁ := juxtStep banks (bankBase C x wt) ops e.2 sR with hJ₁_def
  have hJ₁p : J₁.1.program = r.program := hj₁ok.1.1.program.trans hsRp
  have tJ₁ : (nodeValue K J₁.1 J₁.2.node).tgt = [cF, cT] ++ (incLetter C true :: TR) := by
    rw [hj₁ok.2]
    show (nodeValue K sR.1 e.2.node).tgt ++ (nodeValue K sR.1 sR.2.node).tgt = _
    rw [hsRok.1.1.value K heok.1.2, tE, tR, shR]
  have hc₁ := closeStep_good hdim PL M hj₁ (dartKeep x dR) (Y₁ := [cF]) (Y₂ := TR)
    (by rw [hJ₁p]; exact onWord_base hk hr hTb) (by
      rw [tJ₁, hJ₁p, wT]; simp [incLetter, WordNode.dualWord, hcT])
  simp only [List.length_singleton] at hc₁
  have hc₁ok := closeStep_ok K 1 (dartKeep x dR) (r := J₁.1) (rf := J₁) ⟨Extends.refl _, hj₁ok.1.2⟩
  set c₁ := closeStep 1 (dartKeep x dR) J₁ with hc₁_def
  have hc₁p : c₁.1.program = r.program := hc₁ok.1.1.program.trans hJ₁p
  have tC₁ : (nodeValue K c₁.1 c₁.2.node).tgt = [cF] ++ TR := by
    rw [hc₁ok.2]
    show (nodeValue K J₁.1 J₁.2.node).tgt.take 1 ++ (nodeValue K J₁.1 J₁.2.node).tgt.drop (1 + 2 * _) = _
    rw [tJ₁, hJ₁p, wT]; rfl
  -- rotated across the dual of the left wire
  have hr₁ := rotStep_good ops hdim PL M hk.rotInv hk.bankLetters hc₁ (dartKeepDual x dL) (a := cF) (R := TR)
    (by rw [hc₁p, wdF]; rfl) (by rw [hc₁p]; exact onWord_base hk hr hdFb) tC₁
  have hr₁ok := rotStep_ok K ops (dartKeepDual x dL) 1 (r := c₁.1) (rf := c₁) ⟨Extends.refl _, hc₁ok.1.2⟩
  set r₁ := rotStep ops (dartKeepDual x dL) 1 c₁ with hr₁_def
  have hr₁p : r₁.1.program = r.program := hr₁ok.1.1.program.trans hc₁p
  have tR₁ : (nodeValue K r₁.1 r₁.2.node).tgt = TR ++ [cF] := by
    rw [hr₁ok.2]
    show (nodeValue K c₁.1 c₁.2.node).tgt.drop 1 ++ (nodeValue K c₁.1 c₁.2.node).tgt.take 1 = _
    rw [tC₁]; simp
  -- the left sector beside it, closed at the left wire
  obtain ⟨hsL, TL, tL, -⟩ := dartStep_good hk dL hL r₁.1 (hr₁p.trans hr) hr₁.typed
    (fun b hb => cov b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb)))))))
  have kr₁ : (r₁.2.right, r₁.2.left) = rotW C x wt ops (dartKeepDual x dL)
      (ops.gatherR e.2.right e.2.left sR.2.right sR.2.left) (ops.gatherL e.2.right e.2.left sR.2.right sR.2.left) := by
    show (Option.map _ _, Option.map _ _) = _
    rw [hc₁p, hr, baseWord_lt (i := dartKeepDual x dL) hdFb]; rfl
  replace kr₁ := Prod.ext_iff.mp kr₁
  dsimp only at kr₁
  rw [keR.1, keR.2, ksR.1, ksR.2] at kr₁
  have ksL := Prod.ext_iff.mp (dartStep_sides C x wt ops B banks dL hL r₁.1 (fun p hp => by rw [hr₁p]; exact hPA p hp))
  dsimp only at ksL
  set sL := dartStep C x wt ops B banks dL r₁.1 with hsL_def
  have hsLok := dartStep_val C x wt K ops B banks dL r₁.1
  have hsLp : sL.1.program = r.program := hsLok.1.1.program.trans hr₁p
  have hj₂ := juxtStep_good ops banks _ hdim M (f₁ := r₁.2) (rf := sL) (by rw [hsLp]; exact hbw) (fun b hb => cov b (by
      rw [kr₁.1, kr₁.2, ksL.1, ksL.2] at hb
      simp only [List.mem_append] at hb
      rcases hb with ((((h | h) | h) | h) | h) | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_append_left _ h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_append_right _ h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (dartW_sides_mem C x wt ops B dL b (List.mem_append_left _ h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (dartW_sides_mem C x wt ops B dL b (List.mem_append_right _ h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_append_left _ h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_append_right _ h)))))))) (hr₁.ext hsLok.1.1 hsL.typed) hsL
  have hj₂ok := juxtStep_ok K banks (bankBase C x wt) ops r₁.2 (r := sL.1) (rf := sL) ⟨Extends.refl _, hsLok.1.2⟩
    (lt_of_lt_of_le hr₁ok.1.2 hsLok.1.1.length_le)
  set J₂ := juxtStep banks (bankBase C x wt) ops r₁.2 sL with hJ₂_def
  have hJ₂p : J₂.1.program = r.program := hj₂ok.1.1.program.trans hsLp
  have hc₂ := closeStep_good hdim PL M hj₂ (dartKeep x dL) (Y₁ := TR) (Y₂ := TL)
    (by rw [hJ₂p]; exact onWord_base hk hr hFb) (by
      rw [hj₂ok.2]
      show (nodeValue K sL.1 r₁.2.node).tgt ++ (nodeValue K sL.1 sL.2.node).tgt = _
      rw [hsLok.1.1.value K hr₁ok.1.2, tR₁, tL, shL, hJ₂p, wF]
      simp [incLetter, WordNode.dualWord, hcF])
  rw [lR] at hc₂
  exact hc₂

/-- **The further pairs of a face**, each juxtaposed with the content so far, keep a good form. -/
theorem pairsRest_good : ∀ (l : List (Fin (board D x).dartCount)), RLPairs x l → (∀ d ∈ l, icol x d = false) →
    ∀ rf : Record × BVForm, rf.1.program = (entranceBase C x wt K banks).program → rf.1.GoodForm K Kt bank Gen rf.2 →
    (∀ b ∈ (pairsRestW C x wt ops B l (rf.2.right, rf.2.left)).1, b ∈ banks) →
    (∀ b ∈ wiresOf (rf.2.right, rf.2.left), b ∈ banks) →
    (pairsRest C x wt ops B banks l rf).1.GoodForm K Kt bank Gen (pairsRest C x wt ops B banks l rf).2 ∧
      (pairsRest C x wt ops B banks l rf).1.program = (entranceBase C x wt K banks).program
  | [], _, _, _, hp, h, _, _ => ⟨h, hp⟩
  | [_], hl, _, _, _, _, _, _ => by simp [RLPairs] at hl
  | dR :: dL :: l, hl, hc, rf, hp, h, hcov, hrf => by
    obtain ⟨shR, shL, hl'⟩ := hl
    have hcR := hc dR (by simp)
    have hc_l := hc dL (by simp)
    simp only [pairsRestW, List.mem_append] at hcov
    have hP := pairStep_good hk dR dL hcR hc_l shR shL rf.1 hp h.typed (fun b hb => hcov b (Or.inl (Or.inl hb)))
    have hPok := pairStep_val C x wt K ops B banks dR dL rf.1
    have hPp := hPok.1.1.program
    have ksP := pairStep_sides C x wt ops B banks dR dL hcR hc_l rf.1 (fun p hq => by rw [hp]; exact baseWord_lt hq)
    have ksP' := Prod.ext_iff.mp ksP
    dsimp only at ksP'
    have hJ := juxtStep_good ops banks _ hk.dim hk.closure (f₁ := rf.2) (rf := pairStep C x wt ops B banks dR dL rf.1)
      (bankWords (bank := bank) (hPp.trans hp)) (fun b hb => by
        rw [ksP'.1, ksP'.2] at hb
        simp only [List.mem_append] at hb
        rcases hb with ((((h | h) | h) | h) | h) | h
        · exact hrf b (List.mem_append_left _ h)
        · exact hrf b (List.mem_append_right _ h)
        · exact hcov b (Or.inl (Or.inl (pairBankW_sides_mem C x wt ops B dR dL b (List.mem_append_left _ h))))
        · exact hcov b (Or.inl (Or.inl (pairBankW_sides_mem C x wt ops B dR dL b (List.mem_append_right _ h))))
        · exact hcov b (Or.inl (Or.inr (List.mem_append_left _ h)))
        · exact hcov b (Or.inl (Or.inr (List.mem_append_right _ h))))
      (h.ext hPok.1.1 hP.typed) hP
    have hJok := juxtStep_ok K banks (bankBase C x wt) ops rf.2 (r := (pairStep C x wt ops B banks dR dL rf.1).1)
      (rf := pairStep C x wt ops B banks dR dL rf.1) ⟨Extends.refl _, hPok.1.2⟩
      (lt_of_lt_of_le h.1.1 hPok.1.1.length_le)
    have kJ : ((juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1)).2.right,
        (juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1)).2.left) =
        gatherW ops rf.2.right rf.2.left (pairBankW C x wt ops B dR dL).2.1 (pairBankW C x wt ops B dR dL).2.2 := by
      show (ops.gatherR _ _ _ _, ops.gatherL _ _ _ _) = _
      rw [ksP'.1, ksP'.2]; rfl
    rw [pairsRest]
    exact pairsRest_good l hl' (fun d hd => hc d (by simp [hd])) _ (hJok.1.1.program.trans (hPp.trans hp)) hJ
      (fun b hb => hcov b (Or.inr (by rw [kJ] at hb; exact hb)))
      (fun b hb => hcov b (Or.inl (Or.inr (by rw [kJ] at hb; exact hb))))

/-- **The content of a face** is written with a good form. -/
theorem faceStep_good (d : Fin (board D x).dartCount) (hd : d ∈ faceStarts x) (r : Record)
    (hr : r.program = (entranceBase C x wt K banks).program) (hw : r.WellTyped K)
    (hcov : ∀ b ∈ (faceW C x wt ops B d).1, b ∈ banks) :
    (faceStep C x wt ops B banks d r).1.GoodForm K Kt bank Gen (faceStep C x wt ops B banks d r).2 ∧
      (faceStep C x wt ops B banks d r).1.program = (entranceBase C x wt K banks).program := by
  obtain ⟨hc, hs⟩ := start_props hd
  have hrl := rlPairs_reverse x d hs
  have hcol : ∀ e ∈ (faceWalk x d).reverse, icol x e = false :=
    fun e he => icol_faceWalk x d hc e (List.mem_reverse.mp he)
  have hne := faceWalk_ne_nil d
  unfold faceStep
  split
  next dR dL l heq =>
    rw [heq] at hrl hcol
    unfold faceW at hcov
    rw [heq] at hcov
    simp only [List.mem_append] at hcov
    obtain ⟨shR, shL, hl⟩ := hrl
    have hP := pairStep_good hk dR dL (hcol dR (by simp)) (hcol dL (by simp)) shR shL r hr hw
      (fun b hb => hcov b (Or.inl hb))
    have hPp := (pairStep_val C x wt K ops B banks dR dL r).1.1.program
    have ksP := pairStep_sides C x wt ops B banks dR dL (hcol dR (by simp)) (hcol dL (by simp)) r
      (fun p hq => by rw [hr]; exact baseWord_lt hq)
    exact pairsRest_good hk l hl (fun e he => hcol e (by simp [he])) _ (hPp.trans hr) hP
      (fun b hb => hcov b (Or.inr (by rw [ksP] at hb; exact hb)))
      (fun b hb => hcov b (Or.inl (pairBankW_sides_mem C x wt ops B dR dL b (by rw [ksP] at hb; exact hb))))
  next hno =>
    exfalso
    rcases hw : (faceWalk x d).reverse with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact hne (List.reverse_eq_nil_iff.mp hw)
    · rw [hw] at hrl; simp [RLPairs] at hrl
    · exact hno a b l hw

/-- **The fixed scalars of the entrance** times a node with a good form keep a good form. -/
theorem scalarsStep_good : ∀ (cs : List ℕ) (rf : Record × BVForm), rf.1.GoodForm K Kt bank Gen rf.2 →
    rf.1.program = (entranceBase C x wt K banks).program →
    (scalarsStep cs rf).1.GoodForm K Kt bank Gen (scalarsStep cs rf).2 ∧
      (scalarsStep cs rf).1.program = (entranceBase C x wt K banks).program
  | [], _, h, hp => ⟨h, hp⟩
  | c :: cs, rf, h, hp =>
    scalarsStep_good cs (scalarStep c rf) (scalarStep_good hk.closure h c)
      ((scalarStep_ok K c (r := rf.1) (rf := rf) ⟨Extends.refl _, h.1.1⟩).1.1.program.trans hp)

/-- **Every form stored by the faces of the entrance is good**, and every node has its items. -/
theorem facesStep_good : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    r.program = (entranceBase C x wt K banks).program → r.WellTyped K →
    (∀ d ∈ ds, d ∈ faceStarts x) → (∀ b ∈ facesW C x wt ops B ds, b ∈ banks) →
    (∀ f ∈ (facesStep C x wt ops B banks first ds r).2.2,
      (facesStep C x wt ops B banks first ds r).1.GoodForm K Kt bank Gen f) ∧
      (facesStep C x wt ops B banks first ds r).1.WellTyped K
  | _, [], _, _, hw, _, _ => ⟨fun f hf => by simp [facesStep] at hf, hw⟩
  | first, d :: ds, r, hr, hw, hds, hcov => by
    simp only [facesW, List.mem_append] at hcov
    have hface := faceStep_good hk d (hds d (by simp)) r hr hw (fun b hb => hcov b (Or.inl hb))
    simp only [facesStep]
    set rf := if first = true then scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
      else faceStep C x wt ops B banks d r with hrf
    have hrfg : rf.1.GoodForm K Kt bank Gen rf.2 ∧ rf.1.program = (entranceBase C x wt K banks).program := by
      rw [hrf]
      split
      · exact scalarsStep_good hk _ _ hface.1 hface.2
      · exact hface
    have hrest := (facesStep_val C x wt K ops B banks ds rf.1).1
    have ih := facesStep_good false ds rf.1 hrfg.2 hrfg.1.typed (fun d' hd' => hds d' (by simp [hd']))
      (fun b hb => hcov b (Or.inr hb))
    refine ⟨fun f hf => ?_, ih.2⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hrfg.1.ext hrest ih.2
    · exact ih.1 f hf

omit hk in
theorem entranceBase_typed : (entranceBase C x wt K banks).WellTyped K := fun i hi => by
  simp [entranceBase] at hi

/-- **The base-vector forms of the record of `D₀` are sound** (Lemma 14.21, proof of Lemma 14.23, `Boxes`): every
stored form is sound and the content of every face has a form; the node and the map of every form have their
items, with the same target; the wires of the forms are bank wires of the record kit; and their maps are
generated. -/
theorem entranceWithForms_forms (hcov : ∀ b ∈ entranceBanks C x wt ops B, b ∈ banks) :
    (entranceWithForms C x wt ops B banks).FormsSound K Kt ∧
    (∀ fm ∈ (entranceWithForms C x wt ops B banks).forms, ∃ src tgt,
      (entranceWithForms C x wt ops B banks).exprLegs K fm.node = some ([], tgt) ∧
        (entranceWithForms C x wt ops B banks).exprLegs K fm.map = some (src, tgt)) ∧
    (∀ fm ∈ (entranceWithForms C x wt ops B banks).forms, (∀ N, fm.right = some N → K.bank true (K.wire N)) ∧
      ∀ N, fm.left = some N → K.bank false (K.wire N)) ∧
    (∀ fm ∈ (entranceWithForms C x wt ops B banks).forms,
      K.gen (nodeValue K (entranceWithForms C x wt ops B banks) fm.map).src
        (nodeValue K (entranceWithForms C x wt ops B banks) fm.map).tgt
        (nodeValue K (entranceWithForms C x wt ops B banks) fm.map).f) := by
  have hg : ∀ fm ∈ (entranceWithForms C x wt ops B banks).forms,
      (entranceWithForms C x wt ops B banks).GoodForm K Kt bank Gen fm := fun fm hfm =>
    (facesStep_good hk true (faceStarts x) (entranceBase C x wt K banks) rfl entranceBase_typed
      (fun _ hd => hd) hcov).1 fm hfm
  refine ⟨(formsSound_iff K Kt _).mpr ⟨fun f hf => (hg f hf).1, fun face hface => ?_⟩, fun fm hfm => ?_,
    fun fm hfm => ⟨fun N hN => hk.bankKit true N ((hg fm hfm).2.2.1 N hN),
      fun N hN => hk.bankKit false N ((hg fm hfm).2.2.2.1 N hN)⟩,
    fun fm hfm => hk.genKit _ (hg fm hfm).2.2.2.2.1⟩
  · have e := facesStep_forms C x wt K ops B banks true (faceStarts x) (entranceBase C x wt K banks)
    have : face.2.2 ∈ (facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)).2.2.map
        BVForm.node := by
      rw [e]; exact List.mem_map_of_mem hface
    obtain ⟨f, hf, hfe⟩ := List.mem_map.mp this
    exact ⟨f, hf, hfe⟩
  · obtain ⟨S, T, l1, l2, -⟩ := (hg fm hfm).2.2.2.2.2.1
    exact ⟨S, T, l1, l2⟩

/-- **Every node of the record of `D₀` with forms has its items** (`RunInv.typed` at the record of `D₀` with forms). -/
theorem entranceWithForms_typed (hcov : ∀ b ∈ entranceBanks C x wt ops B, b ∈ banks) :
    (entranceWithForms C x wt ops B banks).WellTyped K :=
  (facesStep_good hk true (faceStarts x) (entranceBase C x wt K banks) rfl entranceBase_typed (fun _ hd => hd)
    hcov).2

end Instance

end SymPlGH.Paper.Section14Record
