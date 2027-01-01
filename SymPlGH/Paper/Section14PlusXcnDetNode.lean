module

public import SymPlGH.Paper.Section14PlusXcnPack
public import SymPlGH.Paper.Section14PlusXcnDetAll
public import SymPlGH.Paper.Section14PlusDetachedEqLink
public import SymPlGH.Paper.Section14PlusDetachedReaderInv
public import SymPlGH.Paper.Section14PlusCrossOwnDetNode

/-! # The crossing letters of a detached tree at the position of its node -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- Prefixing the path of a crossing preserves its bound whenever its letter
entries occur at that prefix, even when their paths are split differently. -/
theorem CrossLetterBound.underE {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
    {e : GeomEntry} {E E' : List LetterEntry} {pre : List Step}
    (h : CrossLetterBound Cat K r e E) (hp : ∀ v ∈ E, UnderE pre v E') :
    CrossLetterBound Cat K r (pre ++ e.1, e.2) E' := by
  refine ⟨fun j hj => ?_, h.2⟩
  obtain ⟨v, hv, hpv, hc⟩ := h.1 j hj
  obtain ⟨w,hw,hpw,-,hkw⟩ := hp v hv
  refine ⟨w,hw,by simp only [hpw,hpv,List.append_assoc],?_⟩
  unfold BandCov
  rw [hkw]
  exact hc

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐱" => Record.xAt Cat K r
local notation "𝐭" => Record.plusD Cat K r
local notation "𝐀" => Section14Composite.Piece P
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐠" => Record.wrapEs' Cat K r leg cands
local notation "𝐂" => Record.c1Ext Cat K r leg cands
local notation "𝐋" => Record.letterEs' Cat K r leg cands (𝐂)
local notation "𝐍" => Record.partsAt' Cat leg cands K r

variable {Cat K r} in
/-- An image at a genuine atom survives both the range check of the
letter array and its atom filter. -/
theorem Record.DetCupImg.bound {tm : CExpr P.R.signature} {o : ℕ} {D : Disc Letter 𝐀}
    {im : List Step → ℕ × ℕ → Option DImg} {e : GeomEntry}
    (h : Record.DetCupImg Cat K r tm o D im e) (hs : SitsAt Cat r.program 𝐭 tm o) :
    CrossLetterBound Cat K r e (detSubEntries Cat r tm D o (im [])) := by
  obtain ⟨q, hq, hlt, hat, him⟩ := h
  refine ⟨?_, fun _ => ⟨q.1,q.2,hs.2.1 _ hq,hlt, fun j hj => (him j hj).1⟩⟩
  intro j hj
  let u := bandKeyStart Cat K r e.2.2
  let x := (u.1, u.2+j)
  have hx : x.2 < (portWordAt 𝐖 q).length :=
    (List.getElem?_eq_some_iff.mp ((him j hj).1.trans (List.getElem?_eq_getElem hj))).1
  have hleaf : LeafLet 𝐖 tm o x := by
    refine ⟨(_, .cup q), hq, rfl, Or.inr ?_⟩
    rw [runTgt, List.map_append]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨(x,false),
      List.mem_map.mpr ⟨x.2,List.mem_range.mpr hx,rfl⟩, rfl⟩)
  have hf : ((im [] x).filter fun dI => isAtomB ((D.term 𝐊).sub dI.1)) =
      some (e.1 ++ [Step.compL, Step.tens_r],2*j,0) := by
    exact Option.filter_eq_some_iff.mpr ⟨(him j hj).2 [], hat⟩
  have hm := idxEntries_mem (o := o) (nLeaves := leafCount tm) (bound := letterBound 𝐖 tm)
    (idx := fun a => ((im [] a).filter fun dI => isAtomB ((D.term 𝐊).sub dI.1)).map fun _ => Nat.pair a.1 a.2)
    (tgt := fun i => (((im [] (Nat.unpair i)).filter fun dI => isAtomB ((D.term 𝐊).sub dI.1))).getD ([], 0, 0))
    (x := x) (j := Nat.pair x.1 x.2) (by rw [hf]; rfl)
    (hleaf.range 𝐖).1 (hleaf.range 𝐖).2 (hleaf.bound 𝐖)
  have hunp : Nat.unpair (Nat.pair x.1 x.2) = x := by simp
  simp only [hunp, hf, Option.getD_some] at hm
  exact ⟨_,hm,rfl,Or.inr rfl⟩

set_option maxHeartbeats 1000000 in
theorem Record.xcn_detached_disc_of {i o : ℕ} {t : RTree} {w : ℕ}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.detached t w))
    (htree : ∀ s j oT G, Record.DetTreeCup Cat K r leg i s t j oT G)
    (Δ : Disc Letter 𝐀) (hΔ : (𝐍 i).disc = some Δ) :
    ∀ e ∈ (𝐠 i o).1, CrossLetterBound Cat K r e (𝐋 i o).1 := by
  obtain ⟨m, l, incl, one, tm, two, jt, hsrc, hl, hI, hO, htm, _, hx⟩ := Record.xAt_detached hw he
  obtain ⟨incl', one', two', dt, jd, _, _, hdt, _, rfl⟩ := Record.detached_discEq he hsrc hΔ
  have hoff : o + leafCount incl + 1 + leafCount one = o + (Cat.wl m).length + 10 := by
    obtain ⟨_, rfl⟩ := detWrapOcc_eq hI
    obtain ⟨_, rfl⟩ := detWrapOcc_eq hO
    simp only [PlusCatalogue.wrapOcc, leafCount, leafCount_readsAt_rleg, List.length_cons, List.length_nil]
    omega
  have hs : SitsAt Cat r.program 𝐭 tm (o + (Cat.wl m).length + 10) := by
    have hs : SitsAt Cat r.program 𝐭 (𝐱 i) o := by
      obtain ⟨c, hc, hs⟩ := hw
      simpa only [Record.xAt, hc, Option.getD_some] using hs
    rw [hx] at hs
    unfold detachedE at hs
    rw [← hoff]
    exact hs.comp_right.comp_left.tensor_right.tensor_left.comp_right
  have hLB : letterBound 𝐖 tm ≤ letterBound 𝐖 (𝐱 i) := by
    rw [hx]; unfold detachedE
    simp only [letterBound_comp, letterBound_tensor]; omega
  have hLC : o + (Cat.wl m).length + 10 + leafCount tm ≤ o + leafCount (𝐱 i) := by
    rw [hx]; unfold detachedE; simp only [leafCount]; omega
  let Δ : Disc Letter 𝐀 := .local (Cat.wl m)
    (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl' one' two'))) (.disc dt .nil)
  have hsubdt : ∀ p, (Δ.term 𝐊).sub ([Step.compR, Step.tens_l] ++ p) = (dt.term 𝐊).sub p := by
    intro p
    have : (Δ.term 𝐊).sub [Step.compR, Step.tens_l] = some (dt.term 𝐊) := by
      simp [Δ,Disc.term, Body.term, Term.sub]
    rw [Term.sub_append _ _ _ _ this]
  have him : ∀ x : ℕ × ℕ, o + (Cat.wl m).length + 10 ≤ x.1 →
      x.1 < o + (Cat.wl m).length + 10 + leafCount tm →
      detNodeImg Cat r.program rleg i m t (Record.gapPlan Cat K r) (Cat.ports r.program (dualItems l)) o x =
        (detTreeImg Cat r.program rleg i (Cat.side m) t 2 (o + (Cat.wl m).length + 10)
          (Record.gapPlan Cat K r) [] x).map (dimgPre [Step.compR, Step.tens_l]) := by
    intro x h1 h2
    rw [detNodeImg_tree Cat r.program rleg i m t (Record.gapPlan Cat K r) _ o htm h1 h2]
    rw [← detTreeImg_pre Cat r.program rleg i (Cat.side m) t 2 _ _ [Step.compR, Step.tens_l] [] x, List.append_nil]
  have hE : ∀ o sub, 𝐂 i o sub = Record.detachedLetterEs Cat K r leg cands i o sub := by
    intro o sub
    simp only [Record.c1Ext, Record.rotExtLetterEs, he]
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [(Record.letterEs'_detached (o := o) he hE hsrc hl hΔ).1, Record.wrapEs', dite_eq_left hi, he']
  simp only [hsrc]
  intro e hm
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm
  have hb := (htree (Cat.side m) 2 (o + (Cat.wl m).length + 10) (Record.gapPlan Cat K r)
    tm jt dt jd htm hdt e' he').bound hs
  exact hb.underE (detSubEntries_under (Cat := Cat) (r := r) (tm := 𝐱 i) (oT := o)
    (im := detNodeImg Cat r.program rleg i m t (Record.gapPlan Cat K r) (Cat.ports r.program (dualItems l)) o)
    [Step.compR, Step.tens_l] (by omega) hLC hLB him hsubdt)

theorem Record.xcn_detached_of {i o : ℕ} {t : RTree} {w : ℕ}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.detached t w))
    (htree : ∀ s j oT G, Record.DetTreeCup Cat K r leg i s t j oT G) :
    Record.XcnAt Cat K r leg cands i o := by
  have hd := Record.xcn_detached_disc_of Cat K r leg cands hw he htree
  refine ⟨fun Δ hΔ => CrossLetterPack.all (hd Δ hΔ), ?_⟩
  intro b hb
  obtain ⟨m, _, _, _, _, _, _, hsrc, _⟩ := Record.xAt_detached hw he
  obtain ⟨Δ,hΔ⟩ : ∃ Δ, (𝐍 i).disc = some Δ := by
    rw [Record.partsAt'_detached Cat K r leg cands he, hsrc] at hb ⊢
    dsimp only at hb ⊢
    cases hdx : detachedDisc Cat r.program leg i m t (Record.gapPlan Cat K r) with
    | none => rw [hdx] at hb; cases hb
    | some Δ => exact ⟨Δ, rfl⟩
  have hbE : (𝐠 i o).2 = prefE [Step.tens_l] (𝐠 i o).1 := by
    obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
    rw [Record.wrapEs', dite_eq_left hi, he']
    simp only [hsrc]
  have hE : ∀ o sub, 𝐂 i o sub = Record.detachedLetterEs Cat K r leg cands i o sub := by
    intro o sub
    simp only [Record.c1Ext, Record.rotExtLetterEs, he]
  rw [hbE, Record.letterEs'_detached_body he hE]
  refine CrossLetterPack.all ?_
  intro e hm
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm
  exact (hd Δ hΔ e' he').pref [Step.tens_l]


/-- All crossings of a detached branch give the required letter entries, at
the genuine offsets and with the paths of both node parts. -/
theorem Record.xcn_detached {i o : ℕ} {t : RTree} {w : ℕ}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.detached t w))
    (hb : Backward r.program) (wl : ℕ → Word)
    (hf : Cat.flat r.program = flatD wl r.program)
    (ha : Cat.flatAddr r.program = flatAddrD wl r.program)
    (ht : t.NodesBelow r.program.length) : Record.XcnAt Cat K r leg cands i o :=
  Record.xcn_detached_of Cat K r leg cands hw he
    (fun s => Record.detTreeCup_all Cat K r leg hb wl hf ha i s t ht)


end SymPlGH.Paper.Section14Record
