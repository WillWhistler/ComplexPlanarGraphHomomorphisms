module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesMergedLists
public import SymPlGH.Paper.Section14RecordMoveShadedFacesCornersLegs

/-!
# The entries of the merged face after the shaded bigon, on the state (Lemma 14.9(a), proof of Lemma 14.23)

After the black bigon with the marks stripped, an entry reads the fringe of its edge and the new content of the white
corner before it (`SBCase.Valid.strip_entry_legs`): the old content, except at the white corners `h₁` of `y` and `h₂`
of `x`, which read the old corner of the other end of the bigon, the graft and their own old corner (`bbSeg_h₁`,
`bbSeg_h₂`, `bbSeg_off'`). The cleaning keeps the fringes and drops legs from the corners; when the legs it leaves on a
face are the legs of the face without a set of legs, it leaves on every entry the legs of the entry without them
(`clean_entries_filter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Clean

variable {E : Type} [Fintype E] [DecidableEq E]

/-- **The entries of a face after the cleaning**: when the legs the cleaning leaves on a face are the legs of the face
filtered by `p`, it leaves on every entry the legs of the entry filtered by `p`. -/
theorem clean_entries_filter (Kt : OpenKit) (S : OState E)
    (hfr : ∀ x, (S.clean₃ Kt).fringes x = S.fringes x) {L : List E}
    (hnd : (itemLegs (S.deco.reading L)).Nodup) (p : ℕ → Bool)
    (hCN : itemLegs ((S.clean₃ Kt).deco.reading L) = (itemLegs (S.deco.reading L)).filter p) :
    ∀ pr ∈ L.zip (L.rotate (L.length - 1)),
      itemLegs ((S.clean₃ Kt).deco.entry pr.1 pr.2) = (itemLegs (S.deco.entry pr.1 pr.2)).filter p := by
  obtain ⟨G, hseg, -, -⟩ := clean₃_segLegs Kt S
  have hS : (S.clean₃ Kt).S = S.S := (clean₃_kept Kt S).1
  have hfl : ∀ x, (S.clean₃ Kt).deco.fringeLegs x = S.deco.fringeLegs x := fun x => by
    show ((S.clean₃ Kt).fringes x).flatMap _ = (S.fringes x).flatMap _
    rw [hfr]
  have hentF : ∀ z z', itemLegs ((S.clean₃ Kt).deco.entry z z') =
      S.deco.fringeLegs (S.S.right z) ++ (itemLegs (S.seg (S.S.right z'))).filter fun n => !decide (n ∈ G) := by
    intro z z'
    show itemLegs (((S.clean₃ Kt).deco.fringeLegs ((S.clean₃ Kt).S.right z)).map Sum.inl ++
      (S.clean₃ Kt).seg ((S.clean₃ Kt).S.right z')) = _
    rw [SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl, hS, hfl, hseg, itemLegs_filter_ghostKeep]
  have hentS : ∀ z z', itemLegs (S.deco.entry z z') =
      S.deco.fringeLegs (S.S.right z) ++ itemLegs (S.seg (S.S.right z')) := by
    intro z z'
    show itemLegs ((S.deco.fringeLegs (S.S.right z)).map Sum.inl ++ S.seg (S.S.right z')) = _
    rw [SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl]
  cases hg : L.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp hg]
    intro pr hpr
    simp at hpr
  | some g =>
    have hz : L.zip (L.rotate (L.length - 1)) = SymPlGH.Decision.Even.Open.pairsOf g L := by
      rw [rotate_length_sub_one L g hg, pairsOf_eq_zip_sb]
    set bs := ((SymPlGH.Decision.Even.Open.pairsOf g L).reverse).map fun pr =>
      (S.deco.fringeLegs (S.S.right pr.1), itemLegs (S.seg (S.S.right pr.2))) with hbs
    have hX : itemLegs (S.deco.reading L) = bs.flatMap fun b => b.1 ++ b.2 := by
      unfold Deco.reading
      rw [hg, itemLegs_chain_sb, hbs, List.flatMap_map]
      exact List.flatMap_congr fun pr _ => hentS pr.1 pr.2
    have hY : itemLegs ((S.clean₃ Kt).deco.reading L) =
        bs.flatMap fun b => b.1 ++ b.2.filter fun n => !decide (n ∈ G) := by
      unfold Deco.reading
      rw [hg, itemLegs_chain_sb, hbs, List.flatMap_map]
      exact List.flatMap_congr fun pr _ => hentF pr.1 pr.2
    have hblk := blocks_filter_sb p (fun n => !decide (n ∈ G)) bs (by rw [← hX]; exact hnd)
      (by rw [← hY, hCN, hX])
    intro pr hpr
    rw [hz] at hpr
    have hb := hblk _ (List.mem_map.mpr ⟨pr, List.mem_reverse.mpr hpr, rfl⟩)
    rw [hentF, hentS]
    exact hb

end Clean

section Strip

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]
  {st : OState D} {ds : List D} {c e₀ : D}

/-- **The entries after the black bigon, the marks stripped**: the fringe of the edge, then the new content of the
white corner before the dart. -/
theorem SBCase.Valid.strip_entry_legs (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (move : BigonAt st.S st.OuterP e₀) (hb : st.C.faceColour e₀ = true)
    {k : SBCase D} (hv : SBCase.Valid Kt st c e₀ k) (z z' : k.Dart) :
    itemLegs ((k.next Kt).strip.deco.entry z z') =
      st.deco.fringeLegs (st.S.right ((k.move₁.cut k.S₀.C).flag z)) ++
        itemLegs (k.S₀.bbSeg k.pl Kt (st.S.right ((k.move₁.cut k.S₀.C).flag z'))) := by
  obtain ⟨-, -, -, -, -, hfr⟩ := SBCase.Valid.inv_core hu hp spot move hb hv
  obtain ⟨hS, -⟩ := SBCase.Valid.base hv
  set K' := k.move₁.cut k.S₀.C
  have hent : (k.next Kt).strip.deco.entry z z' = ((k.S₀.bbDeco k.pl Kt).entry (K'.flag z) (K'.flag z')).filter notMark := by
    show ((k.next Kt).deco.stripSeg).entry z z' = _
    rw [stripSeg_entry_sl]
    congr 1
    show ((k.S₀.bbDeco k.pl Kt).comap K'.flag K'.map.right K'.colouring.shore).entry z z' = _
    exact Deco.comap_entry (k.S₀.bbDeco k.pl Kt) K'.flag (fun e => K'.mate e) z z'
  rw [hent, itemLegs_filter_notMark]
  show itemLegs (((k.S₀.fringes (k.S₀.S.right (K'.flag z))).flatMap fun f => f.2.legs).map Sum.inl ++
    k.S₀.bbSeg k.pl Kt (k.S₀.S.right (K'.flag z'))) = _
  have hR' : k.S₀.S.right = st.S.right := by rw [hS]
  rw [SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl, hfr, hR']
  rfl

end Strip

section Corners

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit}

theorem bbSeg_h₂ (S₀ : OState D) (pl : BBPlan D) :
    S₀.bbSeg pl Kt (S₀.bbH₂ pl) = S₀.seg pl.e₁ ++ (S₀.bbXg pl Kt).items ++ S₀.seg (S₀.bbH₂ pl) := by
  unfold OState.bbSeg
  rw [Function.update_self]

theorem bbSeg_h₁ (S₀ : OState D) (pl : BBPlan D) (hne : S₀.bbH₁ pl ≠ S₀.bbH₂ pl) :
    S₀.bbSeg pl Kt (S₀.bbH₁ pl) = S₀.seg (S₀.bbE₂ pl) ++ (S₀.bbYg pl Kt).items ++ S₀.seg (S₀.bbH₁ pl) := by
  unfold OState.bbSeg
  rw [Function.update_of_ne hne, Function.update_self]

theorem bbSeg_off' (S₀ : OState D) (pl : BBPlan D) {x : D} (h₁ : x ≠ S₀.bbH₁ pl) (h₂ : x ≠ S₀.bbH₂ pl) :
    S₀.bbSeg pl Kt x = S₀.seg x := by
  unfold OState.bbSeg
  rw [Function.update_of_ne h₂, Function.update_of_ne h₁]

end Corners

end SymPlGH.Paper.Section14Record
