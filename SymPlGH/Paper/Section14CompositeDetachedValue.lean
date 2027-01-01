module

public import SymPlGH.Paper.Section14CompositeTreeLoops
public import SymPlGH.Paper.Section14CompositeDetachedDisc
public import SymPlGH.Paper.Section14RecordPlusValueTrees

/-!
# The value of the disc of a detached tree (Section 14.10, Lemma 14.43, 'Trees')

For values `vl` of the parts that agree with the values their expressions denote, the term of the disc of a subtree
has the value of the bent loop map of the subtree: the tree from its branch beside the loop, the loop passing the
string of the subtree, the dual colour beside, and the pairing of the colour.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open scoped BigOperators

section PieceValues

open SymPlGH.Decision.Even.Exist

variable {P : PlusData} {pw : WordProgram} {dimE : ℕ → ℕ}

/-- **A compressed expression denotes one value**, at the indices of assignments of its strings. -/
theorem CDen.eqOn_of {c : CExpr P.R.signature} {N N' : NVal} (h : CDen pw c N) (h' : CDen pw c N')
    (hs : N.src = N'.src) (ht : N.tgt = N'.tgt) (fs : DFits dimE P N.src) (ft : DFits dimE P N.tgt) :
    NVal.EqOn dimE N N' := by
  obtain ⟨s, t, f⟩ := N
  obtain ⟨s', t', f'⟩ := N'
  dsimp only at hs ht fs ft
  subst hs ht
  obtain ⟨e, ps, he, hm⟩ := h
  obtain ⟨e', ps', he', hm'⟩ := h'
  rw [he] at he'
  simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at he'
  obtain ⟨rfl, -⟩ := he'
  refine ⟨rfl, rfl, fun o i ho hi => ?_⟩
  obtain ⟨y, rfl⟩ := exists_idxList t ft o ho
  obtain ⟨x, rfl⟩ := exists_idxList s fs i hi
  exact (hm y x).symm.trans (hm' y x)

open Classical in
/-- **The value of a part**: a value on its strings that its expression denotes, if there is one. -/
noncomputable def pieceVal (pw : WordProgram) (a : Piece P) : NVal :=
  if h : ∃ N : NVal, CDen pw a.expr N ∧ N.src = a.src ∧ N.tgt = a.tgt then h.choose else ⟨a.src, a.tgt, fun _ _ => 0⟩

theorem pieceVal_spec (a : Piece P) : (pieceVal pw a).src = a.src ∧ (pieceVal pw a).tgt = a.tgt := by
  unfold pieceVal
  split_ifs with h
  · exact ⟨h.choose_spec.2.1, h.choose_spec.2.2⟩
  · exact ⟨rfl, rfl⟩

theorem kindsVal_pieceVal (Cat : PlusCatalogue P) (ws : WordProgram) :
    KindsVal (plusKinds Cat ws) (pieceVal (P := P) pw) :=
  ⟨fun a => (pieceVal_spec a).1, fun a => (pieceVal_spec a).2⟩

theorem pieceVal_cden {a : Piece P} {N : NVal} (h : CDen pw a.expr N) (hs : N.src = a.src) (ht : N.tgt = a.tgt) :
    CDen pw a.expr (pieceVal pw a) := by
  unfold pieceVal
  rw [dif_pos ⟨N, h, hs, ht⟩]
  exact (Classical.choose_spec (⟨N, h, hs, ht⟩ : ∃ N : NVal, CDen pw a.expr N ∧ N.src = a.src ∧ N.tgt = a.tgt)).1

theorem pieceVal_eqOn {a : Piece P} {N : NVal} (h : CDen pw a.expr N) (hs : N.src = a.src) (ht : N.tgt = a.tgt)
    (fs : DFits dimE P N.src) (ft : DFits dimE P N.tgt) : NVal.EqOn dimE (pieceVal pw a) N := by
  have hp := pieceVal_cden h hs ht
  obtain ⟨s1, t1⟩ := pieceVal_spec (pw := pw) a
  exact (CDen.eqOn_of h hp (hs.trans s1.symm) (ht.trans t1.symm) fs ft).symm

end PieceValues

variable {P : PlusData} (Cat : PlusCatalogue P) (d : ℕ → ℕ)

theorem colourLetter_true_eq (s : Bool) :
    Cat.colourLetter s true = ((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2) := by
  simp [PlusCatalogue.colourLetter]

/-- **The colour passing a string from its left**, at its entries: the colour passing the dual string from its right,
with the indices of the string reversed. -/
theorem crossRightV_one_f (s : Bool) (X : Word) {y z : List ℕ} {v x : ℕ} (vy : Valid d X y) (vz : Valid d X z)
    (hv : v < d (Cat.colourLetter s false).1) (hx : x < d (Cat.colourLetter s false).1) :
    (Cat.crossRightV d s false [X]).f (y ++ [v]) ([x] ++ z) =
      (Cat.crossLeftV d s false [WordNode.dualWord X]).f ([v] ++ z.reverse) (y.reverse ++ [x]) := by
  have ly := valid_length vy
  have lz := valid_length vz
  have e1 : NVal.EqOn d (Cat.crossRightV d s false [X]) (Cat.crossRight1V d s false X) := by
    show NVal.EqOn d (NVal.comp d (NVal.tensor (Cat.crossRight1V d s false X) (idPortsV []))
      (NVal.tensor (NVal.idOn X) (Cat.crossRightV d s false []))) _
    refine (NVal.EqOn.comp (NVal.tensor_unit_eqOn _) (tensor_idOn_eqOn X [Cat.colourLetter s false])
      (by simp [NVal.tensor, NVal.idOn, crossRight1V_tgt])).trans ?_
    exact comp_idOn_right _
  rw [e1.2.2 _ _ (by rw [crossRightV_tgt]; simpa using valid_append_iff.mpr ⟨_, _, rfl, vy, valid_one_of d hv⟩)
    (by rw [crossRightV_src]; simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.singleton_append]
        exact List.Forall₂.cons hx vz)]
  have vyr : Valid d (WordNode.dualWord X) y.reverse := valid_dualWord_reverse vy
  have vzr : Valid d (WordNode.dualWord X) z.reverse := valid_dualWord_reverse vz
  rw [crossLeftV_single_f Cat d s false (WordNode.dualWord X) vzr vyr hv]
  exact bentRight_f d X (Cat.colourLetter s false) (Cat.passV s false (WordNode.dualWord X)) rfl rfl vy vz hv hx

theorem crossLeftV_one_src (s : Bool) (Y : Word) :
    (Cat.crossLeftV d s false [Y]).src = Y ++ [Cat.colourLetter s false] := by
  simp [PlusCatalogue.crossLeftV, crossLeftRevV_src]

theorem crossLeftV_one_tgt (s : Bool) (Y : Word) :
    (Cat.crossLeftV d s false [Y]).tgt = Cat.colourLetter s false :: Y := by
  simp [PlusCatalogue.crossLeftV, crossLeftRevV_tgt]

/-- **The loop passing the string `X F X^∨` of a crossing**: the loop passes `X^∨`, then `F`, then `X`. -/
theorem crossLeftV_three_f {old : Letter → Prop} (hPA : PassAppendLaw Cat d old) (s : Bool) (X F Xd : Word)
    (hold : ∀ a ∈ X ++ (F ++ Xd), old a) {x m x' zx zm zx' : List ℕ} {u c : ℕ} (vx : Valid d X x) (vm : Valid d F m)
    (vx' : Valid d Xd x') (vzx : Valid d X zx) (vzm : Valid d F zm) (vzx' : Valid d Xd zx')
    (hu : u < d (Cat.colourLetter s false).1) (hc : c < d (Cat.colourLetter s false).1) :
    (Cat.crossLeftV d s false [X ++ (F ++ Xd)]).f (u :: (x ++ (m ++ x'))) ((zx ++ (zm ++ zx')) ++ [c]) =
      ∑ k2 : Fin (d (Cat.colourLetter s false).1), ∑ k1 : Fin (d (Cat.colourLetter s false).1),
        (Cat.crossLeftV d s false [X]).f (u :: x) (zx ++ [(k2 : ℕ)]) *
          (Cat.crossLeftV d s false [F]).f ((k2 : ℕ) :: m) (zm ++ [(k1 : ℕ)]) *
          (Cat.crossLeftV d s false [Xd]).f ((k1 : ℕ) :: x') (zx' ++ [c]) := by
  have e := hPA s [X ++ (F ++ Xd)] ([X] ++ ([F] ++ [Xd])) (by simp) (by simpa using hold)
  have vo : Valid d (Cat.crossLeftV d s false [X ++ (F ++ Xd)]).tgt (u :: (x ++ (m ++ x'))) := by
    rw [crossLeftV_one_tgt]
    exact List.Forall₂.cons hu (valid_append_iff.mpr ⟨_, _, rfl, vx, valid_append_iff.mpr ⟨_, _, rfl, vm, vx'⟩⟩)
  have vi : Valid d (Cat.crossLeftV d s false [X ++ (F ++ Xd)]).src ((zx ++ (zm ++ zx')) ++ [c]) := by
    rw [crossLeftV_one_src]
    exact valid_append_iff.mpr ⟨_, _, rfl, valid_append_iff.mpr ⟨_, _, rfl, vzx, valid_append_iff.mpr
      ⟨_, _, rfl, vzm, vzx'⟩⟩, valid_one_of d hc⟩
  rw [e.2.2 _ _ vo vi, show u :: (x ++ (m ++ x')) = [u] ++ (x ++ (m ++ x')) from rfl,
    crossLeftV_append_f Cat d s false [X] ([F] ++ [Xd]) (by simpa using vx) (by simpa using vzx)
      (by simpa using valid_append_iff.mpr ⟨_, _, rfl, vm, vx'⟩)
      (by simpa using valid_append_iff.mpr ⟨_, _, rfl, vzm, vzx'⟩) hc]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  rw [crossLeftV_append_f Cat d s false [F] [Xd] (by simpa using vm) (by simpa using vzm) (by simpa using vx')
    (by simpa using vzx') hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k1 _ => by simp only [List.singleton_append]; ring

variable (ws : WordProgram)

/-- **The value of a crossing wrap** (Section 14.10, Lemma 14.43, 'Trees'): for values of the parts that agree with
those of the cup, the crossings and the bent crossing, the wrap by the string `X` of a port round the disc of a
subtree with the bent loop map of the subtree has the value of the bent loop map of the tree with the crossing. -/
theorem crossWrap_val (vl : Piece P → NVal) (hv : KindsVal (plusKinds Cat ws) vl) {old : Letter → Prop}
    (hPA : PassAppendLaw Cat d old) (s : Bool) (p : ℕ × Bool) (X Xd Fc : Word) (hX : Cat.pws ws [p] = X)
    (hXd : WordNode.dualWord X = Xd) (Dc : Disc Letter (Piece P)) (tmc : NVal) (hDcv : Dc.Valid (plusKinds Cat ws))
    (hDcp : Dc.port = detPort Cat s) (hDcf : Disc.front (plusKinds Cat ws) Dc = Fc)
    (htms : tmc.src = [Cat.colourLetter s false]) (htmt : tmc.tgt = Fc) (hold : ∀ a ∈ X ++ (Fc ++ Xd), old a)
    (hcup : NVal.EqOn d (vl ((plusKinds Cat ws).cup X)) (NVal.cupOf X))
    (hR : NVal.EqOn d (vl (crossPiece Cat ws s [p])) (Cat.crossRightV d s false [X]))
    (hD : NVal.EqOn d (vl (crossDualPiece Cat ws s [p]))
      (bendColV d (Cat.crossLeftV d s false [X]) X (Cat.colourLetter s false)))
    (hval : NVal.EqOn d (Term.val d vl (Disc.term (plusKinds Cat ws) Dc))
      (bentV d ((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2) (Cat.colourLetter s false)
        (NVal.comp d (NVal.tensor tmc (NVal.idOn [Cat.colourLetter s false])) (Cat.crossLeftV d s false [Fc])) Fc)) :
    NVal.EqOn d (Term.val d vl (Disc.term (plusKinds Cat ws) (crossWrap Cat ws s [p] Dc)))
      (bentV d ((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2) (Cat.colourLetter s false)
        (NVal.comp d (NVal.tensor (NVal.comp d (NVal.tensor (NVal.idOn [Cat.colourLetter s false]) (NVal.cupOf X))
          (NVal.comp d (NVal.tensor (Cat.crossRightV d s false [X]) (NVal.idOn Xd))
            (NVal.tensor (NVal.idOn X) (NVal.tensor tmc (NVal.idOn Xd))))) (NVal.idOn [Cat.colourLetter s false]))
          (Cat.crossLeftV d s false [X ++ (Fc ++ Xd)])) (X ++ (Fc ++ Xd))) := by
  subst hXd
  have hDt := Disc.term_typed (plusKinds Cat ws) Dc hDcv
  have hAv := colourLetter_true_eq Cat s
  have pRs : (vl (crossPiece Cat ws s [p])).src = Cat.colourLetter s false :: X := by
    rw [hv.src]; simp [crossPiece, plusKinds, hX]
  have pRt : (vl (crossPiece Cat ws s [p])).tgt = X ++ [Cat.colourLetter s false] := by
    rw [hv.tgt]; simp [crossPiece, plusKinds, hX]
  have pDs : (vl (crossDualPiece Cat ws s [p])).src = ((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2) :: X := by
    rw [hv.src]; simp [crossDualPiece, plusKinds, hX, hAv]
  have pDt : (vl (crossDualPiece Cat ws s [p])).tgt = X ++ [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)] := by
    rw [hv.tgt]; simp [crossDualPiece, plusKinds, hX, hAv]
  have pCt : (vl ((plusKinds Cat ws).cup X)).tgt = X ++ WordNode.dualWord X := by
    rw [hv.tgt]; simp [plusKinds]
  have vDs : (Term.val d vl (Disc.term (plusKinds Cat ws) Dc)).src = detPort Cat s := by
    rw [Term.val_src hv, hDt.2.1, hDcp]
  simp only [crossWrap, Disc.term, chiTerm, Term.val, dualStr_eq, detPort]
  simp only [detPort] at vDs
  rw [hAv] at vDs ⊢
  rw [hX]
  refine NVal.EqOn.trans (NVal.EqOn.comp (NVal.EqOn.tensor (NVal.EqOn.refl _) hcup)
    (NVal.EqOn.comp (NVal.EqOn.tensor (NVal.EqOn.comp (NVal.EqOn.tensor (NVal.EqOn.refl _) hR)
      (NVal.EqOn.comp (NVal.EqOn.tensor (NVal.EqOn.refl _) (NVal.EqOn.tensor hR (NVal.EqOn.refl _)))
        (NVal.EqOn.tensor hD (NVal.EqOn.refl _)) ?t1) ?t2) (NVal.EqOn.refl _))
      (NVal.EqOn.tensor (NVal.EqOn.refl _) (NVal.EqOn.tensor hval (NVal.EqOn.refl _))) ?t3) ?t4) ?_
  case t1 => simp [NVal.tensor, NVal.idOn, NVal.comp, pRs, pRt, pDs, pDt, pCt, vDs]
  case t2 => simp [NVal.tensor, NVal.idOn, NVal.comp, pRs, pRt, pDs, pDt, pCt, vDs]
  case t3 => simp [NVal.tensor, NVal.idOn, NVal.comp, pRs, pRt, pDs, pDt, pCt, vDs]
  case t4 => simp [NVal.tensor, NVal.idOn, NVal.comp, pRs, pRt, pDs, pDt, pCt, vDs]
  exact crossBent_eqOn d (Cat.colourLetter s false) X Fc _ _ tmc (Cat.crossLeftV d s false [Fc])
    (Cat.crossLeftV d s false [X ++ (Fc ++ WordNode.dualWord X)]) (Cat.crossLeftV d s false [WordNode.dualWord X]).f
    (Cat.crossLeftV d s false [X]).f (by rw [crossRightV_src]; simp) (by rw [crossRightV_tgt]; simp)
    (fun y z v x vy vz hv hx => crossRightV_one_f Cat d s X vy vz hv hx)
    (by rw [bendColV_src]; rfl) (by rw [bendColV_tgt])
    (fun y z v x vy vz hv hx => bendColV_f d _ X _ (crossLeftV_one_src Cat d s X) (crossLeftV_one_tgt Cat d s X) hx hv vz vy)
    htms htmt (by rw [crossLeftV_one_src]) (by rw [crossLeftV_one_tgt]) (by rw [crossLeftV_one_src])
    (by rw [crossLeftV_one_tgt])
    (fun x m x' zx zm zx' u c vx vm vx' vzx vzm vzx' hu hc =>
      crossLeftV_three_f Cat d hPA s X Fc _ hold vx vm vx' vzx vzm vzx' hu hc)

theorem bentV_congr {A : Letter} {L L' : NVal} (Ys : Word) (h : NVal.EqOn d L L') (hL : L.tgt = A :: Ys) :
    NVal.EqOn d (bentV d (A.1, !A.2) A L Ys) (bentV d (A.1, !A.2) A L' Ys) :=
  NVal.EqOn.comp (NVal.EqOn.tensor (NVal.EqOn.refl _) h) (NVal.EqOn.refl _)
    (by simp [NVal.tensor, NVal.idOn, NVal.capOf, hL]; rfl)

/-- **The value of a listed readout without absorbed crossings**: its local tensor, the readout with the loop passing
its string followed by the cap of the dual colour with the loop, is the bent loop map of the readout. -/
theorem readDisc0_val (vl : Piece P → NVal) (hv : KindsVal (plusKinds Cat ws) vl) (s : Bool) (k p : ℕ)
    (e : CExpr P.R.signature) (V : NVal)
    (hRC : NVal.EqOn d (vl (readCapPiece Cat ws s k p e))
      (bentV d ((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2) (Cat.colourLetter s false)
        (NVal.comp d (NVal.tensor V (NVal.idOn [Cat.colourLetter s false]))
          (Cat.crossLeftV d s false [Cat.wl (Cat.readoutWire s k)])) (Cat.wl (Cat.readoutWire s k)))) :
    NVal.EqOn d (Term.val d vl (Disc.term (plusKinds Cat ws) (readDisc0 Cat ws s k p e)))
      (bentV d ((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2) (Cat.colourLetter s false)
        (NVal.comp d (NVal.tensor V (NVal.idOn [Cat.colourLetter s false]))
          (Cat.crossLeftV d s false [Cat.wl (Cat.readoutWire s k)])) (Cat.wl (Cat.readoutWire s k))) := by
  have pRt : (vl (readCapPiece Cat ws s k p e)).tgt = Cat.wl (Cat.readoutWire s k) := by
    rw [hv.tgt]; rfl
  simp only [readDisc0, Disc.term, Body.term, Term.val]
  refine (NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.tensor_unit_eqOn _)
    (by simp [NVal.tensor, NVal.idOn, pRt])).trans ?_
  exact (comp_idOn_right' _ (by simp [pRt])).trans hRC

/-- **The value of an equality tensor of the tree**: the equality tensor with the cup between its legs, then the discs
of the further subtrees and of the first, is the bent loop map of the tree. -/
theorem eqDisc_val (vl : Piece P → NVal) (hv : KindsVal (plusKinds Cat ws) vl) {old : Letter → Prop}
    (hPA : PassAppendLaw Cat d old) (s : Bool) (dup : CExpr P.R.signature) (Dr Dt : Disc Letter (Piece P))
    (dupV tr tt : NVal) (Fr Ft : Word) (hds : dupV.src = [Cat.colourLetter s false])
    (hdt : dupV.tgt = [Cat.colourLetter s false, Cat.colourLetter s false])
    (hrs : tr.src = [Cat.colourLetter s false]) (hrt : tr.tgt = Fr) (hts : tt.src = [Cat.colourLetter s false])
    (htt : tt.tgt = Ft) (hold : ∀ a ∈ Fr ++ Ft, old a)
    (hDrv : Dr.Valid (plusKinds Cat ws)) (hDrp : Dr.port = detPort Cat s)
    (hDtv : Dt.Valid (plusKinds Cat ws)) (hDtp : Dt.port = detPort Cat s)
    (hdc : NVal.EqOn d (vl (dupCupPiece Cat ws s dup)) (dupCupV d (Cat.colourLetter s false) dupV))
    (hr : NVal.EqOn d (Term.val d vl (Disc.term (plusKinds Cat ws) Dr))
      (bentV d ((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2) (Cat.colourLetter s false)
        (NVal.comp d (NVal.tensor tr (NVal.idOn [Cat.colourLetter s false])) (Cat.crossLeftV d s false [Fr])) Fr))
    (ht : NVal.EqOn d (Term.val d vl (Disc.term (plusKinds Cat ws) Dt))
      (bentV d ((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2) (Cat.colourLetter s false)
        (NVal.comp d (NVal.tensor tt (NVal.idOn [Cat.colourLetter s false])) (Cat.crossLeftV d s false [Ft])) Ft)) :
    NVal.EqOn d (Term.val d vl (Disc.term (plusKinds Cat ws) (eqDisc Cat ws s dup Dr Dt)))
      (bentV d ((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2) (Cat.colourLetter s false)
        (NVal.comp d (NVal.tensor (NVal.comp d dupV (NVal.tensor tr tt)) (NVal.idOn [Cat.colourLetter s false]))
          (Cat.crossLeftV d s false [Fr ++ Ft])) (Fr ++ Ft)) := by
  have hAv := colourLetter_true_eq Cat s
  have pct : (vl (dupCupPiece Cat ws s dup)).tgt = [(Cat.colourLetter s false), (Cat.colourLetter s false), ((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2), (Cat.colourLetter s false)] := by
    rw [hv.tgt]; simp [dupCupPiece, plusKinds, hAv]
  have vDr : (Term.val d vl (Disc.term (plusKinds Cat ws) Dr)).src = [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2), (Cat.colourLetter s false), (Cat.colourLetter s false)] := by
    rw [Term.val_src hv, (Disc.term_typed _ Dr hDrv).2.1, hDrp]; simp [detPort, hAv]
  have vDt : (Term.val d vl (Disc.term (plusKinds Cat ws) Dt)).src = [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2), (Cat.colourLetter s false), (Cat.colourLetter s false)] := by
    rw [Term.val_src hv, (Disc.term_typed _ Dt hDtv).2.1, hDtp]; simp [detPort, hAv]
  simp only [eqDisc, Disc.term, Body.term, Term.val]
  rw [hAv]
  refine (NVal.EqOn.comp (NVal.EqOn.tensor (NVal.EqOn.refl _) (NVal.EqOn.tensor hdc (NVal.EqOn.refl _)))
    (NVal.EqOn.tensor hr (NVal.EqOn.tensor ht (NVal.EqOn.refl _)))
    (by simp [NVal.tensor, NVal.idOn, pct, vDr, vDt])).trans ?_
  refine (NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.EqOn.tensor (NVal.EqOn.refl _) (NVal.tensor_unit_eqOn _))
    (by simp [NVal.tensor, NVal.idOn, dupCupV, NVal.comp, NVal.cupOf, NVal.capOf, bentV, hdt, hrs, hts, hAv])).trans ?_
  refine (eqBent_eqOn (Cat.colourLetter s false) dupV _ _ Fr Ft hds hdt (by simp [NVal.comp, NVal.tensor, NVal.idOn, hrs])
    (by rw [show (NVal.comp d (NVal.tensor tr (NVal.idOn [(Cat.colourLetter s false)])) (Cat.crossLeftV d s false [Fr])).tgt =
      (Cat.crossLeftV d s false [Fr]).tgt from rfl, crossLeftV_one_tgt])
    (by simp [NVal.comp, NVal.tensor, NVal.idOn, hts])
    (by rw [show (NVal.comp d (NVal.tensor tt (NVal.idOn [(Cat.colourLetter s false)])) (Cat.crossLeftV d s false [Ft])).tgt =
      (Cat.crossLeftV d s false [Ft]).tgt from rfl, crossLeftV_one_tgt])).trans ?_
  refine bentV_congr d (Fr ++ Ft) ?_ (by simp [NVal.comp, NVal.tensor, NVal.idOn, crossLeftV_one_tgt])
  refine eqLoop_eqOn d (Cat.colourLetter s false) dupV tr tt _ _ _ Fr Ft hds hdt hrs hrt hts htt (crossLeftV_one_src Cat d s Fr)
    (crossLeftV_one_tgt Cat d s Fr) (crossLeftV_one_src Cat d s Ft) (crossLeftV_one_tgt Cat d s Ft)
    (crossLeftV_one_src Cat d s _) (crossLeftV_one_tgt Cat d s _) ?_
  intro or ot zr zt u c vor vot vzr vzt hu hc
  have e := hPA s [Fr ++ Ft] ([Fr] ++ [Ft]) (by simp) (by simpa using hold)
  rw [e.2.2 _ _ (by rw [crossLeftV_one_tgt]; exact List.Forall₂.cons hu (valid_append_iff.mpr ⟨_, _, rfl, vor, vot⟩))
    (by rw [crossLeftV_one_src]; exact valid_append_iff.mpr ⟨_, _, rfl, valid_append_iff.mpr ⟨_, _, rfl, vzr, vzt⟩,
      valid_one_of d hc⟩), show u :: (or ++ ot) = [u] ++ (or ++ ot) from rfl,
    crossLeftV_append_f Cat d s false [Fr] [Ft] (by simpa using vor) (by simpa using vzr) (by simpa using vot)
      (by simpa using vzt) hc]
  rfl

/-! ## The parts denote their values -/

section Parts

variable {Cat} {ws} {dimE : ℕ → ℕ}

/-- **A part of the disc denotes a value on its strings, of listed letters.** -/
def PieceDen (a : Piece P) (N : NVal) : Prop :=
  CDen (Cat.plusProgram ws) a.expr N ∧ N.src = a.src ∧ N.tgt = a.tgt ∧ Cat.Listed a.src ∧ Cat.Listed a.tgt

theorem listed_colour (s c : Bool) : Cat.Listed [Cat.colourLetter s c] := fun a ha => by
  simp only [List.mem_singleton] at ha; subst ha; exact Cat.colourLetter_mem s c

theorem listed_cons_mk {a : Letter} {W : Word} (ha : a ∈ Cat.letters) (hW : Cat.Listed W) : Cat.Listed (a :: W) :=
  fun x hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · exact hW x hx

theorem pws_single (p : ℕ × Bool) : Cat.pws ws [p] = portWordAt (Cat.plusProgram ws) p := by
  simp [PlusCatalogue.pws]

theorem pieceDen_crossPiece (h : PieceHyps Cat ws dimE) (s : Bool) {p : ℕ × Bool} (hp : Cat.PortOK ws p) :
    PieceDen (Cat := Cat) (ws := ws) (crossPiece Cat ws s [p])
      (Cat.crossRightV dimE s false [portWordAt (Cat.plusProgram ws) p]) := by
  have hc := cden_crossRight h s [p] (by simpa using hp)
  simp only [List.map_cons, List.map_nil] at hc
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · rw [crossRightV_src]; simp [crossPiece, pws_single]
  · rw [crossRightV_tgt]; simp [crossPiece, pws_single]
  · exact listed_cons_mk (Cat.colourLetter_mem s false) (by rw [pws_single]; exact h.port p)
  · simp only [crossPiece, pws_single, PlusCatalogue.listed_append]
    exact ⟨h.port p, listed_colour s false⟩

theorem pieceDen_crossDual (h : PieceHyps Cat ws dimE) (s : Bool) {p : ℕ × Bool} (hp : Cat.PortOK ws p) :
    PieceDen (Cat := Cat) (ws := ws) (crossDualPiece Cat ws s [p])
      (bendColV dimE (Cat.crossLeftV dimE s false [portWordAt (Cat.plusProgram ws) p])
        (portWordAt (Cat.plusProgram ws) p) (Cat.colourLetter s false)) := by
  set Y := portWordAt (Cat.plusProgram ws) p with hY
  have hAv := colourLetter_true_eq Cat s
  have lY : Cat.Listed Y := h.port p
  have iAv := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.colourPort ws s true)
  rw [word_colourPort, hAv] at iAv
  have iY := cden_idPorts h [p]
  rw [pws_single] at iY
  have uA := cden_cup (pw := Cat.plusProgram ws) h.turns (Cat.colourPort ws s false) (h.dfits (h.port _))
  rw [word_colourPort] at uA
  have kA := cden_cap (pw := Cat.plusProgram ws) h.turns (Cat.colourPort ws s false) (h.dfits (h.port _))
  rw [word_colourPort] at kA
  have cr := cden_crossLeft h s [p] (by simpa using hp)
  simp only [List.map_cons, List.map_nil] at cr
  have lAv : Cat.Listed [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)] := by
    rw [← hAv]; exact listed_colour s true
  have c3 := cden_tensor kA (cden_tensor iY iAv)
  have c2 := cden_tensor iAv (cden_tensor cr iAv)
  have c1 := cden_tensor iAv (cden_tensor iY uA)
  have c23 := cden_comp (dimE := dimE) c2 c3
    (by simp [NVal.tensor, NVal.idOn, NVal.capOf, crossLeftV_one_tgt, hAv])
    (h.dfits (by
      simp only [NVal.tensor, NVal.idOn, crossLeftV_one_tgt, PlusCatalogue.listed_append]
      exact ⟨lAv, listed_cons_mk (Cat.colourLetter_mem s false) lY, lAv⟩))
  refine ⟨cden_comp (dimE := dimE) c1 c23
    (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, crossLeftV_one_src, hAv])
    (h.dfits (by
      simp only [NVal.tensor, NVal.idOn, NVal.cupOf, PlusCatalogue.listed_append]
      refine ⟨lAv, lY, listed_colour s false, ?_⟩
      have : WordNode.dualWord [Cat.colourLetter s false] = [Cat.colourLetter s true] := by rw [hAv]; rfl
      rw [this]; exact listed_colour s true)), ?_, ?_, ?_, ?_⟩
  · rw [bendColV_src]; simp [crossDualPiece, pws_single, hAv, hY]
  · rw [bendColV_tgt]; simp [crossDualPiece, pws_single, hAv, hY]
  · exact listed_cons_mk (Cat.colourLetter_mem s true) (by rw [pws_single]; exact h.port p)
  · simp only [crossDualPiece, pws_single, PlusCatalogue.listed_append]
    exact ⟨h.port p, listed_colour s true⟩

theorem dualWord_colour (s : Bool) : WordNode.dualWord [Cat.colourLetter s false] = [Cat.colourLetter s true] := by
  rw [colourLetter_true_eq Cat s]; rfl

theorem pieceDen_dupCup (h : PieceHyps Cat ws dimE) (s : Bool) {dup : CExpr P.R.signature} {V : NVal}
    (hd : CDen (Cat.plusProgram ws) dup V) (hVs : V.src = [Cat.colourLetter s false])
    (hVt : V.tgt = [Cat.colourLetter s false, Cat.colourLetter s false]) :
    PieceDen (Cat := Cat) (ws := ws) (dupCupPiece Cat ws s dup) (dupCupV dimE (Cat.colourLetter s false) V) := by
  have iA := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.colourPort ws s false)
  rw [word_colourPort] at iA
  have uA := cden_cup (pw := Cat.plusProgram ws) h.turns (Cat.colourPort ws s false) (h.dfits (h.port _))
  rw [word_colourPort] at uA
  have lA := listed_colour (Cat := Cat) s false
  have lAA : Cat.Listed V.tgt := by rw [hVt]; exact listed_cons_mk (Cat.colourLetter_mem s false) lA
  refine ⟨cden_comp (dimE := dimE) hd (cden_tensor iA (cden_tensor uA iA))
    (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, hVt]) (h.dfits lAA), ?_, ?_, lA, ?_⟩
  · simp [dupCupV, NVal.comp, hVs, dupCupPiece]
  · simp [dupCupV, NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, dupCupPiece, dualWord_colour]
  · simp only [dupCupPiece]
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> exact Cat.colourLetter_mem _ _

theorem pieceDen_readPiece (h : PieceHyps Cat ws dimE) (s : Bool) {k p : ℕ} (hp : p < ws.length)
    {e : CExpr P.R.signature} {V : NVal} (he : CDen (Cat.plusProgram ws) e V) (hVs : V.src = [Cat.colourLetter s false])
    (hVt : V.tgt = Cat.wl (Cat.readoutWire s k))
    (hsp : Cat.wl (Cat.readoutWire s k) = WordNode.dualWord (Cat.flatW (ws.word p))) :
    PieceDen (Cat := Cat) (ws := ws) (readPiece Cat ws s k p e)
      (NVal.comp dimE (NVal.tensor V (NVal.idOn [Cat.colourLetter s false]))
        (Cat.crossLeftV dimE s false [Cat.wl (Cat.readoutWire s k)])) := by
  have iA := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.colourPort ws s false)
  rw [word_colourPort] at iA
  have cr := cden_crossLeft h s [(Cat.flatAddr ws p, true)] (by simpa using h.portOK_flat hp true)
  simp only [List.map_cons, List.map_nil, port_flat hp, if_true, ← hsp] at cr
  have lA := listed_colour (Cat := Cat) s false
  have lY : Cat.Listed (Cat.wl (Cat.readoutWire s k)) := h.wlListed _
  refine ⟨cden_comp (dimE := dimE) (cden_tensor he iA) cr
    (by simp [NVal.tensor, NVal.idOn, hVt, crossLeftV_one_src])
    (h.dfits (by simp only [NVal.tensor, NVal.idOn, hVt, PlusCatalogue.listed_append]; exact ⟨lY, lA⟩)),
    ?_, ?_, ?_, listed_cons_mk (Cat.colourLetter_mem s false) lY⟩
  · simp [NVal.comp, NVal.tensor, NVal.idOn, hVs, readPiece]
  · simp [NVal.comp, crossLeftV_one_tgt, readPiece]
  · exact listed_cons_mk (Cat.colourLetter_mem s false) lA

theorem pieceDen_colourCap (h : PieceHyps Cat ws dimE) (s : Bool) :
    PieceDen (Cat := Cat) (ws := ws) (colourCapPiece Cat ws s) (NVal.capOf [Cat.colourLetter s false]) := by
  have kA := cden_cap (pw := Cat.plusProgram ws) h.turns (Cat.colourPort ws s false) (h.dfits (h.port _))
  rw [word_colourPort] at kA
  refine ⟨kA, ?_, rfl, ?_, fun a ha => by simp [colourCapPiece] at ha⟩
  · show WordNode.dualWord [Cat.colourLetter s false] ++ [Cat.colourLetter s false] = _
    rw [dualWord_colour]; rfl
  exact listed_cons_mk (Cat.colourLetter_mem s true) (listed_colour s false)

theorem pieceDen_readCapPiece (h : PieceHyps Cat ws dimE) (s : Bool) {k p : ℕ} (hp : p < ws.length)
    {e : CExpr P.R.signature} {V : NVal} (he : CDen (Cat.plusProgram ws) e V) (hVs : V.src = [Cat.colourLetter s false])
    (hVt : V.tgt = Cat.wl (Cat.readoutWire s k))
    (hsp : Cat.wl (Cat.readoutWire s k) = WordNode.dualWord (Cat.flatW (ws.word p))) :
    PieceDen (Cat := Cat) (ws := ws) (readCapPiece Cat ws s k p e)
      (bentV dimE ((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2) (Cat.colourLetter s false)
        (NVal.comp dimE (NVal.tensor V (NVal.idOn [Cat.colourLetter s false]))
          (Cat.crossLeftV dimE s false [Cat.wl (Cat.readoutWire s k)])) (Cat.wl (Cat.readoutWire s k))) := by
  obtain ⟨cR, sR, tR, lRs, lRt⟩ := pieceDen_readPiece (dimE := dimE) h s hp he hVs hVt hsp
  obtain ⟨cK, sK, tK, lKs, lKt⟩ := pieceDen_colourCap (Cat := Cat) (ws := ws) (dimE := dimE) h s
  have hAv := colourLetter_true_eq Cat s
  have iAv := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.colourPort ws s true)
  rw [word_colourPort, hAv] at iAv
  have iY := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.flatAddr ws p, true)
  simp only [port_flat hp, ite_true, ← hsp] at iY
  have lY : Cat.Listed (Cat.wl (Cat.readoutWire s k)) := h.wlListed _
  have lAv : Cat.Listed [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)] := by
    rw [← hAv]; exact listed_colour s true
  have hRt : (NVal.comp dimE (NVal.tensor V (NVal.idOn [Cat.colourLetter s false]))
      (Cat.crossLeftV dimE s false [Cat.wl (Cat.readoutWire s k)])).tgt =
      Cat.colourLetter s false :: Cat.wl (Cat.readoutWire s k) := by rw [tR]; rfl
  refine ⟨cden_comp (dimE := dimE) (cden_tensor iAv cR) (cden_tensor cK iY) ?_ (h.dfits ?_), ?_, ?_, ?_, lY⟩
  · change [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)] ++
        (NVal.comp dimE (NVal.tensor V (NVal.idOn [Cat.colourLetter s false]))
          (Cat.crossLeftV dimE s false [Cat.wl (Cat.readoutWire s k)])).tgt =
        (NVal.capOf [Cat.colourLetter s false]).src ++ Cat.wl (Cat.readoutWire s k)
    rw [hRt, sK]
    simp [colourCapPiece, hAv]
  · simp only [NVal.tensor, NVal.idOn, PlusCatalogue.listed_append]
    exact ⟨lAv, listed_cons_mk (Cat.colourLetter_mem s false) lY⟩
  · simp [bentV, NVal.comp, NVal.tensor, NVal.idOn, hVs, readCapPiece, detPort, hAv]
  · simp [bentV, NVal.comp, NVal.tensor, NVal.idOn, NVal.capOf, readCapPiece]
  · simp only [readCapPiece, detPort]
    exact listed_cons_mk (Cat.colourLetter_mem s true) (listed_cons_mk (Cat.colourLetter_mem s false)
      (listed_colour s false))

theorem pieceDen_cup (h : PieceHyps Cat ws dimE) {X : Word} (hX : Cat.Listed X) :
    PieceDen (Cat := Cat) (ws := ws) ((plusKinds Cat ws).cup X) (NVal.cupOf X) := by
  have hc := cden_cupPorts h (leafPorts Cat ws X)
  rw [pws_leafPorts _ hX] at hc
  refine ⟨hc, rfl, rfl, fun a ha => by simp [plusKinds] at ha, ?_⟩
  simp only [plusKinds, PlusCatalogue.listed_append]
  refine ⟨hX, fun a ha => ?_⟩
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact Cat.letters_dual b (hX b hb)

theorem pieceDen_top (h : PieceHyps Cat ws dimE) (s : Bool) {U : Word} {incl one two : CExpr P.R.signature}
    {I E1 E2 : NVal} (hI : CDen (Cat.plusProgram ws) incl I) (hE1 : CDen (Cat.plusProgram ws) one E1)
    (hE2 : CDen (Cat.plusProgram ws) two E2) (hIs : I.src = U)
    (hIt : I.tgt = [Cat.colourLetter s true, Cat.colourLetter s false]) (hE1s : E1.src = [])
    (hE1t : E1.tgt = [Cat.colourLetter s false]) (hE2s : E2.src = [Cat.colourLetter s true, Cat.colourLetter s false])
    (hE2t : E2.tgt = []) (lU : Cat.Listed U) :
    PieceDen (Cat := Cat) (ws := ws) (topPiece Cat ws s U incl one two)
      (NVal.comp dimE I (NVal.comp dimE ((NVal.idOn [Cat.colourLetter s true]).tensor
          (E1.tensor (NVal.idOn [Cat.colourLetter s false])))
        ((bentOne dimE (Cat.colourLetter s true) (Cat.colourLetter s false) E2).tensor
          ((NVal.idOn [Cat.colourLetter s false]).tensor (NVal.idOn [Cat.colourLetter s false]))))) := by
  have iA := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.colourPort ws s false)
  rw [word_colourPort] at iA
  have iAv := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.colourPort ws s true)
  rw [word_colourPort] at iAv
  have uA := cden_cup (pw := Cat.plusProgram ws) h.turns (Cat.colourPort ws s false) (h.dfits (h.port _))
  rw [word_colourPort] at uA
  have lA := listed_colour (Cat := Cat) s false
  have lAv := listed_colour (Cat := Cat) s true
  have lProgram : Cat.Listed (detPort Cat s) :=
    listed_cons_mk (Cat.colourLetter_mem s true) (listed_cons_mk (Cat.colourLetter_mem s false) lA)
  have l1 : Cat.Listed ((NVal.idOn [Cat.colourLetter s true]).tensor (NVal.cupOf [Cat.colourLetter s false])).tgt := by
    simp only [NVal.tensor, NVal.idOn, NVal.cupOf, dualWord_colour, PlusCatalogue.listed_append]
    exact ⟨lAv, lA, lAv⟩
  have b1 := cden_comp (dimE := dimE) (cden_tensor iAv uA) (cden_tensor hE2 iAv)
    (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, hE2s, dualWord_colour]) (h.dfits l1)
  have l2 : Cat.Listed ((NVal.idOn [Cat.colourLetter s true]).tensor (E1.tensor (NVal.idOn [Cat.colourLetter s false]))).tgt := by
    simp only [NVal.tensor, NVal.idOn, hE1t, PlusCatalogue.listed_append]
    exact ⟨lAv, lA, lA⟩
  have c2 := cden_comp (dimE := dimE) (cden_tensor iAv (cden_tensor hE1 iA)) (cden_tensor b1 (cden_tensor iA iA))
    (by simp [NVal.tensor, NVal.idOn, NVal.comp, NVal.cupOf, hE1t]) (h.dfits l2)
  have l3 : Cat.Listed I.tgt := by rw [hIt]; exact listed_cons_mk (Cat.colourLetter_mem s true) lA
  refine ⟨cden_comp (dimE := dimE) hI c2 (by simp [NVal.comp, NVal.tensor, NVal.idOn, hIt, hE1s]) (h.dfits l3), ?_, ?_,
    lU, lProgram⟩
  · simp [NVal.comp, hIs, topPiece]
  · simp [NVal.comp, NVal.tensor, NVal.idOn, bentOne, topPiece, detPort, hE2t]

end Parts

/-- The values of the parts agree with those their expressions denote. -/
theorem pieceVal_ok {dimE : ℕ → ℕ} (h : PieceHyps Cat ws dimE) :
    ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (pieceVal (Cat.plusProgram ws) a) N :=
  fun _ _ hN => pieceVal_eqOn hN.1 hN.2.1 hN.2.2.1 (h.dfits (hN.2.1 ▸ hN.2.2.2.1)) (h.dfits (hN.2.2.1 ▸ hN.2.2.2.2))

/-! ## The discs of the subtrees -/

section Subtrees

variable {Cat} {ws} {dimE : ℕ → ℕ}

/-- The parts of a composite denote values, and its identities are on listed letters. -/
def TermDen (t : Term Letter (Piece P)) : Prop :=
  (∀ a ∈ t.parts, ∃ N, PieceDen (Cat := Cat) (ws := ws) a N) ∧ ∀ w ∈ t.idents, Cat.Listed w

theorem termDen_atom {a : Piece P} {N : NVal} (h : PieceDen (Cat := Cat) (ws := ws) a N) :
    TermDen (Cat := Cat) (ws := ws) (.atom a) :=
  ⟨fun a' ha => by simp [Term.parts] at ha; subst ha; exact ⟨N, h⟩, fun w hw => by simp [Term.idents] at hw⟩

theorem termDen_ident {w : Word} (h : Cat.Listed w) : TermDen (Cat := Cat) (ws := ws) (.ident w) :=
  ⟨fun a ha => by simp [Term.parts] at ha, fun w' hw => by simp [Term.idents] at hw; rw [hw]; exact h⟩

theorem termDen_comp {f g : Term Letter (Piece P)} (hf : TermDen (Cat := Cat) (ws := ws) f)
    (hg : TermDen (Cat := Cat) (ws := ws) g) : TermDen (Cat := Cat) (ws := ws) (.comp f g) :=
  ⟨fun a ha => (List.mem_append.mp ha).elim (hf.1 a) (hg.1 a), fun w hw => (List.mem_append.mp hw).elim (hf.2 w) (hg.2 w)⟩

theorem termDen_tensor {f g : Term Letter (Piece P)} (hf : TermDen (Cat := Cat) (ws := ws) f)
    (hg : TermDen (Cat := Cat) (ws := ws) g) : TermDen (Cat := Cat) (ws := ws) (.tensor f g) :=
  ⟨fun a ha => (List.mem_append.mp ha).elim (hf.1 a) (hg.1 a), fun w hw => (List.mem_append.mp hw).elim (hf.2 w) (hg.2 w)⟩

variable (vl : Piece P → NVal)

/-- **The disc of a subtree is right**, for the tree value `tm`: a disc of the family with the port `A^∨ A A`, whose
parts denote values, whose front is of old letters and is the string of the tree, and whose term has the value of
the bent loop map of the subtree. -/
def SubOK (s : Bool) (D : Disc Letter (Piece P)) (tm : NVal) : Prop :=
  D.Valid (plusKinds Cat ws) ∧ D.port = detPort Cat s ∧ tm.src = [Cat.colourLetter s false] ∧
    tm.tgt = Disc.front (plusKinds Cat ws) D ∧ TermDen (Cat := Cat) (ws := ws) (Disc.term (plusKinds Cat ws) D) ∧
    (∀ a ∈ Disc.front (plusKinds Cat ws) D, a.1 ∈ Cat.oldNames ∧ ¬ (plusKinds Cat ws).colour a) ∧
    NVal.EqOn dimE (Term.val dimE vl (Disc.term (plusKinds Cat ws) D))
      (bentV dimE ((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2) (Cat.colourLetter s false)
        (NVal.comp dimE (NVal.tensor tm (NVal.idOn [Cat.colourLetter s false]))
          (Cat.crossLeftV dimE s false [Disc.front (plusKinds Cat ws) D])) (Disc.front (plusKinds Cat ws) D))

variable {vl}

theorem colour_detPort (s : Bool) : ∀ w ∈ detPort Cat s, (plusKinds Cat ws).colour w := by
  intro w hw
  simp only [detPort, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨s, true, rfl⟩
  · exact ⟨s, false, rfl⟩
  · exact ⟨s, false, rfl⟩

theorem listed_detPort (s : Bool) : Cat.Listed (detPort Cat s) :=
  listed_cons_mk (Cat.colourLetter_mem s true) (listed_cons_mk (Cat.colourLetter_mem s false) (listed_colour s false))

theorem listed_dual_of {W : Word} (h : Cat.Listed W) : Cat.Listed (WordNode.dualWord W) := fun a ha => by
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact Cat.letters_dual b (h b hb)

theorem not_colour_flip' {a : Letter} (h : ¬ (plusKinds Cat ws).colour a) :
    ¬ (plusKinds Cat ws).colour (a.1, !a.2) := by
  rintro ⟨s, c, e⟩
  apply h
  refine ⟨s, !c, ?_⟩
  have : a = ((a.1, !a.2).1, !(a.1, !a.2).2) := by simp
  rw [this, e]
  cases c <;> simp [PlusCatalogue.colourLetter]

/-- **A string crossing the branch** keeps the disc of the subtree right. -/
theorem wrap_ok (h : PieceHyps Cat ws dimE) (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) (s : Bool) {p : ℕ × Bool} (hp : Cat.PortOK ws p)
    {X Xd : Word} (hX : portWordAt (Cat.plusProgram ws) p = X) (hXd : WordNode.dualWord X = Xd)
    (hXo : ∀ a ∈ X, a.1 ∈ Cat.oldNames ∧ ¬ (plusKinds Cat ws).colour a) {Dc : Disc Letter (Piece P)} {tmc : NVal}
    (hc : SubOK (Cat := Cat) (ws := ws) (dimE := dimE) vl s Dc tmc) :
    SubOK (Cat := Cat) (ws := ws) (dimE := dimE) vl s (crossWrap Cat ws s [p] Dc)
      (NVal.comp dimE (NVal.tensor (NVal.idOn [Cat.colourLetter s false]) (NVal.cupOf X))
        (NVal.comp dimE (NVal.tensor (Cat.crossRightV dimE s false [X]) (NVal.idOn Xd))
          (NVal.tensor (NVal.idOn X) (NVal.tensor tmc (NVal.idOn Xd))))) := by
  obtain ⟨cv, cp, cs, ct, cd, co, ce⟩ := hc
  have hX' : Cat.pws ws [p] = X := by rw [pws_single, hX]
  have lX : Cat.Listed X := hX ▸ h.port p
  have hfr : Disc.front (plusKinds Cat ws) (crossWrap Cat ws s [p] Dc) = X ++ (Disc.front (plusKinds Cat ws) Dc ++ Xd) := by
    simp [crossWrap, Disc.front, dualStr_eq, hX', hXd]
  have hRD := pieceDen_crossPiece (dimE := dimE) h s hp
  have hDD := pieceDen_crossDual (dimE := dimE) h s hp
  rw [hX] at hRD hDD
  have hCD := pieceDen_cup (Cat := Cat) (ws := ws) (dimE := dimE) h lX
  have hXdo : ∀ a ∈ Xd, a.1 ∈ Cat.oldNames ∧ ¬ (plusKinds Cat ws).colour a := by
    rw [← hXd]; intro a ha
    simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact ⟨(hXo b hb).1, not_colour_flip' (hXo b hb).2⟩
  have lXd : Cat.Listed Xd := hXd ▸ listed_dual_of lX
  refine ⟨?_, rfl, by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf], by simp [NVal.comp, NVal.tensor, NVal.idOn, ct, hfr],
    ?_, ?_, ?_⟩
  · show Disc.Valid (plusKinds Cat ws) (.wrap (detPort Cat s) (Cat.pws ws [p]) (chiTerm Cat ws s [p]) Dc)
    refine ⟨cv, ?_, ?_, ?_, ?_, by rw [cp]; exact colour_detPort s, fun w hw => (hXo w (hX' ▸ hw)).2⟩
    · exact .comp (.tensor (.ident _) (.atom _ rfl)) (.comp (.tensor (.ident _) (.tensor (.atom _ rfl) (.ident _)))
        (.tensor (.atom _ rfl) (.ident _)))
    · simp [chiTerm, Term.Typed, Term.src, Term.tgt, plusKinds, crossPiece, crossDualPiece]
    · simp [chiTerm, Term.src, plusKinds, crossPiece, detPort]
    · simp [chiTerm, Term.tgt, plusKinds, crossDualPiece, cp, detPort]
  · simp only [crossWrap, Disc.term, chiTerm, dualStr_eq]
    rw [hX', hXd]
    exact termDen_comp (termDen_tensor (termDen_ident (listed_detPort s)) (termDen_atom hCD))
      (termDen_comp (termDen_tensor (termDen_comp (termDen_tensor (termDen_ident (by
          simp [detPort])) (termDen_atom (hX' ▸ hRD)))
        (termDen_comp (termDen_tensor (termDen_ident (listed_colour s true)) (termDen_tensor (termDen_atom (hX' ▸ hRD))
          (termDen_ident (listed_colour s false)))) (termDen_tensor (termDen_atom (hX' ▸ hDD))
            (termDen_ident (by simp [detPort])))))
        (termDen_ident lXd)) (termDen_tensor (termDen_ident lX) (termDen_tensor cd (termDen_ident lXd))))
  · rw [hfr]; intro a ha
    simp only [List.mem_append] at ha
    rcases ha with ha | ha | ha
    · exact hXo a ha
    · exact co a ha
    · exact hXdo a ha
  · rw [hfr]
    exact crossWrap_val Cat dimE ws vl hv hPA s p X Xd _ hX' hXd Dc tmc cv cp rfl cs ct
      (fun a ha => by
        simp only [List.mem_append] at ha
        rcases ha with ha | ha | ha
        · exact (hXo a ha).1
        · exact (co a ha).1
        · exact (hXdo a ha).1)
      (hvl _ _ hCD) (hvl _ _ hRD) (hvl _ _ hDD) ce

/-- **An equality tensor of the tree** keeps the discs of the subtrees right. -/
theorem eq_ok (h : PieceHyps Cat ws dimE) (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) (s : Bool) {dup : CExpr P.R.signature} {V : NVal}
    (hd : CDen (Cat.plusProgram ws) dup V) (hVs : V.src = [Cat.colourLetter s false])
    (hVt : V.tgt = [Cat.colourLetter s false, Cat.colourLetter s false]) {Dr Dt : Disc Letter (Piece P)} {tr tt : NVal}
    (hr : SubOK (Cat := Cat) (ws := ws) (dimE := dimE) vl s Dr tr)
    (ht : SubOK (Cat := Cat) (ws := ws) (dimE := dimE) vl s Dt tt) :
    SubOK (Cat := Cat) (ws := ws) (dimE := dimE) vl s (eqDisc Cat ws s dup Dr Dt) (NVal.comp dimE V (NVal.tensor tr tt)) := by
  obtain ⟨rv, rp, rs, rt, rd, ro, re⟩ := hr
  obtain ⟨tv, tp, ts, tt', td, tO, te⟩ := ht
  have hfr : Disc.front (plusKinds Cat ws) (eqDisc Cat ws s dup Dr Dt) =
      Disc.front (plusKinds Cat ws) Dr ++ Disc.front (plusKinds Cat ws) Dt := by
    simp [eqDisc, Disc.front, Body.front]
  have hDC := pieceDen_dupCup (dimE := dimE) h s hd hVs hVt
  have hAv := colourLetter_true_eq Cat s
  refine ⟨?_, rfl, by simp [NVal.comp, hVs], by simp [NVal.comp, NVal.tensor, rt, tt', hfr], ?_, ?_, ?_⟩
  · refine ⟨⟨rv, tv, trivial⟩, .tensor (.ident _) (.tensor (.atom _ rfl) (.ident _)), ⟨trivial, trivial, trivial⟩, ?_,
      ?_, .inl (by simp [Term.atoms])⟩
    · simp [Term.src, plusKinds, dupCupPiece, detPort]
    · simp [Term.tgt, Body.src, plusKinds, dupCupPiece, rp, tp, detPort]
  · simp only [eqDisc, Disc.term, Body.term]
    exact termDen_comp (termDen_tensor (termDen_ident (listed_colour s true)) (termDen_tensor (termDen_atom hDC)
      (termDen_ident (listed_colour s false)))) (termDen_tensor rd (termDen_tensor td (termDen_ident (fun a ha => by
        simp at ha))))
  · rw [hfr]; intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ro a ha
    · exact tO a ha
  · rw [hfr]
    exact eqDisc_val Cat dimE ws vl hv hPA s dup Dr Dt V tr tt _ _ hVs hVt rs rt ts tt'
      (fun a ha => by
        rcases List.mem_append.mp ha with ha | ha
        · exact (ro a ha).1
        · exact (tO a ha).1) rv rp tv tp (hvl _ _ hDC) re te

/-- **A listed readout without absorbed crossings** is a disc of a subtree that is right. -/
theorem read0_ok (h : PieceHyps Cat ws dimE) (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N) (s : Bool) {k p : ℕ}
    (hp : p < ws.length) {e : CExpr P.R.signature} {V : NVal} (he : CDen (Cat.plusProgram ws) e V)
    (hVs : V.src = [Cat.colourLetter s false]) (hVt : V.tgt = Cat.wl (Cat.readoutWire s k))
    (hsp : Cat.wl (Cat.readoutWire s k) = WordNode.dualWord (Cat.flatW (ws.word p)))
    (hY : ∀ a ∈ Cat.wl (Cat.readoutWire s k), a.1 ∈ Cat.oldNames ∧ ¬ (plusKinds Cat ws).colour a) :
    SubOK (Cat := Cat) (ws := ws) (dimE := dimE) vl s (readDisc0 Cat ws s k p e) V := by
  have hRC := pieceDen_readCapPiece (dimE := dimE) h s hp he hVs hVt hsp
  have hfr : Disc.front (plusKinds Cat ws) (readDisc0 Cat ws s k p e) = Cat.wl (Cat.readoutWire s k) := by
    simp [readDisc0, Disc.front, Body.front]
  have lY : Cat.Listed (Cat.wl (Cat.readoutWire s k)) := h.wlListed _
  refine ⟨?_, rfl, hVs, by rw [hVt, hfr], ?_, by rw [hfr]; exact hY, ?_⟩
  · refine ⟨trivial, .atom _ rfl, trivial, ?_, ?_, .inl (by simp [Term.atoms])⟩
    · simp [Term.src, plusKinds, readCapPiece]
    · simp [Term.tgt, Body.src, plusKinds, readCapPiece]
  · simp only [readDisc0, Disc.term, Body.term]
    exact termDen_comp (termDen_atom hRC) (termDen_tensor (termDen_ident lY) (termDen_ident (fun a ha => by simp at ha)))
  · rw [hfr]
    exact readDisc0_val Cat dimE ws vl hv s k p e V (hvl _ _ hRC)

theorem dualWord_dualWord_v (W : Word) : WordNode.dualWord (WordNode.dualWord W) = W := by
  simp [WordNode.dualWord, List.map_reverse, Function.comp_def]

theorem old_flat (h : PieceHyps Cat ws dimE) (W : Word) (hc : ∀ a ∈ Cat.flatW W, ¬ (plusKinds Cat ws).colour a) :
    ∀ a ∈ Cat.flatW W, a.1 ∈ Cat.oldNames ∧ ¬ (plusKinds Cat ws).colour a :=
  fun a ha => ⟨h.flatW_old W a ha, hc a ha⟩

theorem old_dual {X : Word} (hX : ∀ a ∈ X, a.1 ∈ Cat.oldNames ∧ ¬ (plusKinds Cat ws).colour a) :
    ∀ a ∈ WordNode.dualWord X, a.1 ∈ Cat.oldNames ∧ ¬ (plusKinds Cat ws).colour a := by
  intro a ha
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact ⟨(hX b hb).1, not_colour_flip' (hX b hb).2⟩

end Subtrees

end SymPlGH.Paper.Section14Composite
