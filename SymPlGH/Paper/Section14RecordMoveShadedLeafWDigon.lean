module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafWOuter

/-!
# The face of the retired tree in the final digon (proof of Lemma 14.23)

In the final digon of the shaded doubled leaf, the face `W` on the other side of the leaf is the outer face of two
darts `right d`, `L d`. Read by the record listed to end at `L d`, it holds two entries: the items `A` of the stretch
on the edge of `L d` with the white corner `S_u` of the leaf, and the items `B` of the stretch on the edge of `d` with
the white corner `S_h` of the hub; there is no rest (`sl_W_reading_digon`). Against the state, `A` reads the fringe of
the hub's dart of the bigon, `S_u B` the block `blK` and `S_h` the corner `blH`; read from the mark, the outer reading is
the block between two parts that read `blH` and the fringe in turn, and the outer map is the content of the record's
face. The content of `W` on the program of the move reads its parts (`sl_W_tgt_digon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Digon

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D}

/-- **The face `W` of the final digon on the record, with its items**: the parts of the reading against the state, the
rotation of the old reading, the outer reading from the mark and the outer map, the items in the faces, and the split
of the reading at `L d`. -/
theorem sl_W_core_digon (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hs : StageInv K letters r) {ds : List D} (hp : st.pieces = [.face ds]) {c : D} (spot : LiftSpot st ds c) {y : D}
    (hb : st.C.faceColour y = true) (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hcd : ¬ st.S.left.SameCycle c y) {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (dat : BLBase k.S₀ k.pl k.s)
    (hWd : Piece.face [k.S₀.S.right (k.S₀.blU k.pl k.s), k.S₀.blR k.pl k.s] ∈ k.S₀.pieces) :
    readingLegs r.program nm (r.slA (e y).val) =
        intervalLegs (k.S₀.fringes (k.S₀.S.right (k.S₀.blR k.pl k.s))) ∧
      readingLegs r.program nm (r.slSegU (e y).val) ++ readingLegs r.program nm (r.slBs (e y).val) =
        k.S₀.blK k.pl k.s ∧
      readingLegs r.program nm (r.slSegR (e y).val) = itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ∧
      r.slRho (e y).val = [] ∧
      (readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).rotate
          (sbItemsLen r.program (r.slY₀ (e y).val) + sbItemsLen r.program (r.slA (e y).val)) =
        k.S₀.blK k.pl k.s ++ itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ++
          intervalLegs (k.S₀.fringes (k.S₀.S.right (k.S₀.blR k.pl k.s))) ∧
      (∃ A B : List SymPlGH.Decision.Even.Open.Item,
        k.S₀.frame.outerReading = A ++ (k.S₀.blK k.pl k.s).map Sum.inl ++ B ∧
        itemLegs B ++ itemLegs A = itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ++
          intervalLegs (k.S₀.fringes (k.S₀.S.right (k.S₀.blR k.pl k.s)))) ∧
      (∀ ℓ : ℕ → ℕ, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map st.ltr)
          ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map ℓ) →
        k.S₀.outerMap ((itemLegs k.S₀.frame.outerReading).map ℓ) =
          contentMap K r (r.slW (e y).val).2.2
            ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map ℓ)) ∧
      (∀ it ∈ r.slRho (e y).val ++ r.slA (e y).val ++ r.slSegU (e y).val ++ r.slBs (e y).val ++
        r.slSegR (e y).val ++ r.slY₀ (e y).val, it ∈ r.allItems) ∧
      r.slW (e y).val ∈ r.faces ∧
      ∃ T : List RItem, Record.faceReading (r.slW (e y).val) = r.slY₀ (e y).val ++ T ∧
        T ++ r.slY₀ (e y).val = r.slA (e y).val ++ (r.slSegU (e y).val ++ r.slBs (e y).val) ++
          r.slSegR (e y).val ++ r.slRho (e y).val := by
  have hk0 := SLCase.Valid.S₀_eq h
  obtain ⟨hS, -, -, -, hU⟩ := SLCase.Valid.base h
  have inv₁ := SLCase.Valid.stateInv hu hp spot hb move hcd h
  set S₀ := k.S₀ with hS₀
  set rU := S₀.S.right (S₀.blU k.pl k.s) with hrU
  set rR := S₀.blR k.pl k.s with hrR
  have hW : [rU, rR] ∈ S₀.whites.map (·.ds) ++ facePieces S₀.pieces := List.mem_append_right _ (mem_facePieces hWd)
  obtain ⟨cyc, -⟩ := inv₁.white_face hW
  -- the outer face of the record
  obtain ⟨outer, inner, hfaces, ⟨ds₀, hp₀, hmO⟩, -⟩ := hd.2.1.2.2.2.2.2.2.2
  have hds : ds₀ = ds := by
    rw [hp] at hp₀; simp only [List.cons.injEq, Piece.face.injEq, and_true] at hp₀; exact hp₀.symm
  subst hds
  have hfO : outer ∈ r.faces := by rw [hfaces]; exact List.mem_cons_self
  have hpS : S₀.pieces = [Piece.face (ds₀.drop (blTurn (st.S.right y) ds₀) ++ ds₀.take (blTurn (st.S.right y) ds₀))] := by
    rw [hk0, blNorm_pieces_lift, hp, pieces_rotateBy_face]
  have hW₀ : [rU, rR] = ds₀.drop (blTurn (st.S.right y) ds₀) ++ ds₀.take (blTurn (st.S.right y) ds₀) := by
    have h' := hWd; rw [hpS] at h'; simpa using h'
  have hrot : ∃ j, [rU, rR] = ds₀.rotate j := by
    refine ⟨blTurn (st.S.right y) ds₀, ?_⟩
    rw [hW₀, List.rotate_eq_drop_append_take]
    unfold blTurn; split
    · exact (List.idxOf_lt_length_of_mem ‹_›).le
    · omega
  have hfr : ∀ z, S₀.fringes z = st.fringes z := by intro z; rw [hk0]; rfl
  have hsegI : ∀ z, itemLegs (S₀.seg z) = itemLegs (st.seg z) := by
    intro z; rw [hk0]; exact itemLegs_liftSeg st c z
  have hpair : ∀ z, st.S.right (st.S.right z) = z := st.C.pairInvolutive
  have hUy : S₀.blU k.pl k.s = y := hU
  have hrU' : rU = st.S.right y := by rw [hrU, hS, hUy]
  -- the darts of the face
  have hstep : SymPlGH.Decision.Even.Open.facePerm S₀.S rU = rR := by
    have := cyc.2.2 0 (by simp)
    simpa using this
  have hstep₂ : SymPlGH.Decision.Even.Open.facePerm S₀.S rR = rU := by
    have := cyc.2.2 1 (by simp)
    simpa using this
  have hleft : st.S.left y = rR := by
    rw [← hstep, hS, hrU']
    show st.S.left y = st.S.left (st.S.right (st.S.right y))
    rw [hpair]
  have hH : st.S.right rR = S₀.blH k.pl k.s := by
    show _ = S₀.S.left⁻¹ (S₀.S.right (S₀.blU k.pl k.s))
    rw [← hrU, ← hstep₂, hS]
    simp [SymPlGH.Decision.Even.Open.facePerm]
  -- the record's face listed to end at the corner of the leaf
  obtain ⟨eB, eA, hEn, hentB, hentA, hpreB, hpreA, hff, hiW⟩ := face_endAt_pair hd hrun hfO hmO hrot
  have hLd : r.graph.L (e y).val = (e rR).val := by rw [← hleft]; exact (hd.2.1.1 y).symm
  have hslW : r.slW (e y).val = outer := by unfold Record.slW; rw [hLd, hff]
  have hslEn : r.slEn (e y).val = [eB, eA] := by
    unfold Record.slEn; rw [hslW, hLd, ← hff, hEn]
  have hRR : ∀ z, (e (st.S.right z)).val = r.graph.right.getD (e z).val 0 := fun z => hd.2.1.2.1 z
  have hslA : r.slA (e y).val = r.stretchItems (e (st.S.right rR)).val := by
    show stretchItemsOf _ = _
    rw [hRR, ← hLd]; rfl
  have hslBs : r.slBs (e y).val = r.stretchItems (e (st.S.right rU)).val := by
    show stretchItemsOf _ = _
    rw [hrU', hpair]; rfl
  obtain ⟨segU', hA'⟩ := hpreA
  obtain ⟨segR', hB'⟩ := hpreB
  have hsegU : r.slSegU (e y).val = segU' := by
    show ((r.slEn (e y).val).getLastD []).drop (r.slA (e y).val).length = _
    rw [hslEn, hslA]; simp [List.getLastD, ← hA']
  have hsegR : r.slSegR (e y).val = segR' := by
    show ((r.slEn (e y).val).getD ((r.slEn (e y).val).length - 2) []).drop (r.slBs (e y).val).length = _
    rw [hslEn, hslBs]; simp [← hB']
  have hrho : r.slRho (e y).val = [] := by unfold Record.slRho; rw [hslEn]; rfl
  have hfl : ∀ z, st.deco.fringeLegs z = readingLegs r.program nm (r.stretchItems (e z).val) := fun z =>
    fringe_legs hd hs z
  have hU1 : readingLegs r.program nm segU' = itemLegs (st.seg y) := by
    have h₁ := hentA
    rw [← hA', readingLegs_append, List.map_append] at h₁
    have h₂ : st.deco.entry rR rU = (st.deco.fringeLegs (st.S.right rR)).map Sum.inl ++ st.seg y := by
      show _ ++ st.seg (st.S.right rU) = _
      rw [hrU', hpair]; rfl
    rw [h₂, hfl] at h₁
    rw [List.append_cancel_left h₁, itemLegs_map_inl]
  have hB1 : readingLegs r.program nm segR' = itemLegs (st.seg (S₀.blH k.pl k.s)) := by
    have h₁ := hentB
    rw [← hB', readingLegs_append, List.map_append] at h₁
    have h₂ : st.deco.entry rU rR = (st.deco.fringeLegs (st.S.right rU)).map Sum.inl ++
        st.seg (S₀.blH k.pl k.s) := by
      show _ ++ st.seg (st.S.right rR) = _
      rw [hH]; rfl
    rw [h₂, hfl] at h₁
    rw [List.append_cancel_left h₁, itemLegs_map_inl]
  have hAleg : readingLegs r.program nm (r.slA (e y).val) = intervalLegs (S₀.fringes (S₀.S.right rR)) := by
    rw [hslA, hS]
    show _ = (S₀.fringes (st.S.right rR)).flatMap fun f => f.2.legs
    rw [hfr]; exact (fringe_legs hd hs _).symm
  have hBleg : readingLegs r.program nm (r.slBs (e y).val) = intervalLegs (S₀.fringes y) := by
    rw [hslBs, hrU', hpair]
    show _ = (S₀.fringes y).flatMap fun f => f.2.legs
    rw [hfr]; exact (fringe_legs hd hs _).symm
  have p1 : readingLegs r.program nm (r.slA (e y).val) =
      intervalLegs (S₀.fringes (S₀.S.right (S₀.blR k.pl k.s))) := hAleg
  have p2 : readingLegs r.program nm (r.slSegU (e y).val) ++ readingLegs r.program nm (r.slBs (e y).val) =
      S₀.blK k.pl k.s := by
    rw [hsegU, hU1, hBleg]
    show _ = itemLegs (S₀.seg (S₀.blU k.pl k.s)) ++ intervalLegs (S₀.fringes (S₀.blU k.pl k.s))
    rw [hUy, hsegI]
  have p3 : readingLegs r.program nm (r.slSegR (e y).val) = itemLegs (S₀.seg (S₀.blH k.pl k.s)) := by
    rw [hsegR, hB1, hsegI]
  -- the old reading, rotated
  have hfW : r.faces.getD (faceOf r (e rR).val) ([], [], 0) ∈ r.faces := by rw [hff]; exact hfO
  have hiW' : (e rR).val ∈ (r.faces.getD (faceOf r (e rR).val) ([], [], 0)).1 := by rw [hff]; exact hiW
  have hT : readingLegs r.program nm
      (endAt r.program (r.faces.getD (faceOf r (e rR).val) ([], [], 0)) (e rR).val).2.1.reverse.flatten =
      readingLegs r.program nm (r.slA (e y).val) ++ (S₀.blK k.pl k.s ++ itemLegs (S₀.seg (S₀.blH k.pl k.s))) := by
    rw [hEn, ← p2, ← p3, hsegU, hsegR, hslA, hslBs]
    simp [readingLegs_append, ← hA', ← hB', List.append_assoc]
  obtain ⟨eo, en, -⟩ := endAt_legs r.program nm (r.faces.getD (faceOf r (e rR).val) ([], [], 0)) (e rR).val 0
    (hrun.facesNodup.2.2 _ hfW) hiW'
  have hY : sbItemsLen r.program (r.slY₀ (e y).val) =
      (readingLegs r.program nm (((r.faces.getD (faceOf r (e rR).val) ([], [], 0)).2.1.drop
        ((r.faces.getD (faceOf r (e rR).val) ([], [], 0)).1.idxOf (e rR).val + 1)).reverse.flatten)).length := by
    rw [readingLegs_length]; unfold Record.slY₀; rw [hslW, hLd, ← hff]
  have p5 : (readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).rotate
        (sbItemsLen r.program (r.slY₀ (e y).val) + sbItemsLen r.program (r.slA (e y).val)) =
      S₀.blK k.pl k.s ++ itemLegs (S₀.seg (S₀.blH k.pl k.s)) ++
        intervalLegs (S₀.fringes (S₀.S.right (S₀.blR k.pl k.s))) := by
    rw [hY, ← readingLegs_length, hslW, ← hff, eo, ← List.rotate_rotate, List.rotate_append_length_eq]
    have en' : readingLegs r.program nm (Record.faceReading ((endAt r.program
        (r.faces.getD (faceOf r (e rR).val) ([], [], 0)) (e rR).val).1,
        (endAt r.program (r.faces.getD (faceOf r (e rR).val) ([], [], 0)) (e rR).val).2.1, 0)) =
        readingLegs r.program nm
          (endAt r.program (r.faces.getD (faceOf r (e rR).val) ([], [], 0)) (e rR).val).2.1.reverse.flatten := rfl
    rw [← en, en', hT, List.rotate_append_length_eq, ← p1]
  -- the outer reading from the mark
  have p6 : ∃ A B : List SymPlGH.Decision.Even.Open.Item,
      S₀.frame.outerReading = A ++ (S₀.blK k.pl k.s).map Sum.inl ++ B ∧
      itemLegs B ++ itemLegs A = itemLegs (S₀.seg (S₀.blH k.pl k.s)) ++
        intervalLegs (S₀.fringes (S₀.S.right (S₀.blR k.pl k.s))) := by
    set X := (S₀.deco.fringeLegs (S₀.S.right rR)).map Sum.inl with hXdef
    set Y := S₀.seg (S₀.blH k.pl k.s) with hYdef
    have hp2 : S₀.S.right (S₀.S.right (S₀.blU k.pl k.s)) = S₀.blU k.pl k.s := S₀.C.pairInvolutive _
    have hH₀ : S₀.S.right rR = S₀.blH k.pl k.s := by rw [hS]; exact hH
    have h₁ : S₀.deco.pieceReading (Piece.face [rU, rR]) = X ++ (S₀.blK k.pl k.s).map Sum.inl ++ Y := by
      show S₀.deco.chain rU [rR] ++ S₀.deco.entry rU rR = _
      show (S₀.deco.chain rR [] ++ S₀.deco.entry rR rU) ++ S₀.deco.entry rU rR = _
      simp only [Deco.entry, Deco.chain, List.nil_append]
      show (S₀.deco.fringeLegs (S₀.S.right rR)).map Sum.inl ++ S₀.seg (S₀.S.right rU) ++
        ((S₀.deco.fringeLegs (S₀.S.right rU)).map Sum.inl ++ S₀.seg (S₀.S.right rR)) = _
      rw [hrU, hp2, hH₀, dat.seg_u_legs inv₁ k.move₁.2.1, hXdef, hH₀]
      simp only [OState.blK, List.map_append, List.append_assoc]
      rfl
    rcases inv₁.pieces_shape with ⟨P, hP, hm₁, -⟩ | ⟨P₁, P₂, hP, -, -⟩
    · have eP : P = Piece.face [rU, rR] := by
        have h' := hWd; rw [hP] at h'; exact (List.mem_singleton.mp h').symm
      subst eP
      have hmXY : Sum.inr markOne ∈ X ++ Y := by
        rw [h₁] at hm₁
        rcases List.mem_append.mp hm₁ with h' | h'
        · rcases List.mem_append.mp h' with h'' | h''
          · exact List.mem_append_left _ h''
          · exact absurd h'' (inr_not_mem_map_inl _ _)
        · exact List.mem_append_right _ h'
      obtain ⟨A, B, eAB, eBA⟩ := afterMark_block X ((S₀.blK k.pl k.s).map Sum.inl) Y markOne hmXY
        (inr_not_mem_map_inl _ _)
      refine ⟨A, B, ?_, ?_⟩
      · rw [Frame.outerReading_one (fr := S₀.frame) hP, ← eAB, ← h₁]; rfl
      · rw [← Decision.Even.Open.itemLegs_append, eBA, Decision.Even.Open.itemLegs_append, hXdef, itemLegs_map_inl]
        rfl
    · rw [hpS] at hP; simp at hP
  -- the outer map
  have p7 : ∀ ℓ : ℕ → ℕ, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map st.ltr)
      ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map ℓ) →
      S₀.outerMap ((itemLegs S₀.frame.outerReading).map ℓ) =
        contentMap K r (r.slW (e y).val).2.2
          ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map ℓ) := by
    intro ℓ hv
    have hκ := fun (κ : ℕ → ℕ) => outerVal_of_pieces Kt S₀ hpS κ ℓ
    have hst := OState.openInv_liftAt hu hp spot
    have mv := spot.leafAt hu move hcd
    have hb' : (st.liftAt c).C.faceColour (blE (st.liftAt c).S y k.s) = true := by
      rw [mv.colour_blE (st.liftAt c).C k.s]; exact hb
    have hnorm : S₀.frame.outerVal Kt (fun _ => 0) ℓ = st.frame.outerVal Kt (fun _ => 0) ℓ := by
      rw [hk0]
      unfold OState.blNorm
      rw [outerVal_rotatePieces (hst.inv.blMid hb') (blTurn ((st.liftAt c).S.right y)) (fun _ => 0) ℓ]
      exact outerVal_liftAt hu hp spot (fun _ => 0) ℓ
    rw [← hκ (fun _ => 0), hnorm, outerVal_of_pieces Kt st hp (fun _ => 0) ℓ, hslW]
    obtain ⟨-, j', t, -, hrd, hR⟩ := hmO
    have hrd' : st.frame.outerReading = _ := hrd
    rw [hrd', ← List.map_rotate, itemLegs_map_inl, List.map_rotate]
    rw [hslW] at hv
    exact hR _ hv
  -- the items
  have hmemI : ∀ it ∈ r.slRho (e y).val ++ r.slA (e y).val ++ r.slSegU (e y).val ++ r.slBs (e y).val ++
      r.slSegR (e y).val ++ r.slY₀ (e y).val, it ∈ r.allItems := by
    have hEnI : ∀ it ∈ [eB, eA].flatten, it ∈ r.allItems := fun it hit =>
      mem_allItems_of_endAt hfW r.program _ (by rw [hEn]; exact hit)
    intro it hit
    rw [hrho] at hit
    simp only [List.mem_append, List.not_mem_nil, false_or] at hit
    rcases hit with (((h₁ | h₁) | h₁) | h₁) | h₁
    · exact hEnI it (by rw [hslA] at h₁; simp [← hA', h₁])
    · exact hEnI it (by rw [hsegU] at h₁; simp [← hA', h₁])
    · exact hEnI it (by rw [hslBs] at h₁; simp [← hB', h₁])
    · exact hEnI it (by rw [hsegR] at h₁; simp [← hB', h₁])
    · unfold Record.slY₀ at h₁
      rw [hslW, hLd, ← hff] at h₁
      obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp h₁
      exact List.mem_flatMap.mpr ⟨_, hfW, List.mem_flatten.mpr ⟨l, List.mem_of_mem_drop (List.mem_reverse.mp hl), hil⟩⟩
  -- the split of the reading at `L d`
  have hsplit : ∃ T : List RItem, Record.faceReading (r.slW (e y).val) = r.slY₀ (e y).val ++ T ∧
      T ++ r.slY₀ (e y).val = r.slA (e y).val ++ (r.slSegU (e y).val ++ r.slBs (e y).val) ++
        r.slSegR (e y).val ++ r.slRho (e y).val := by
    set f := r.faces.getD (faceOf r (e rR).val) ([], [], 0) with hf
    have hk : f.1.idxOf (e rR).val + 1 ≤ f.2.1.length := by
      have := List.idxOf_lt_length_of_mem hiW'
      rw [hrun.facesNodup.2.2 _ hfW]; omega
    obtain ⟨e₁, e₂⟩ := reverse_rotate_split f.2.1 (f.1.idxOf (e rR).val + 1) hk
    refine ⟨((f.2.1.take (f.1.idxOf (e rR).val + 1)).reverse).flatten, ?_, ?_⟩
    · unfold Record.faceReading Record.slY₀
      rw [hslW, hLd, ← hff, e₂, List.flatten_append]
    · have hY' : r.slY₀ (e y).val = ((f.2.1.drop (f.1.idxOf (e rR).val + 1)).reverse).flatten := by
        unfold Record.slY₀; rw [hslW, hLd, ← hff]
      have hEnr : [eB, eA].reverse.flatten = ((f.2.1.take (f.1.idxOf (e rR).val + 1)).reverse).flatten ++
          ((f.2.1.drop (f.1.idxOf (e rR).val + 1)).reverse).flatten := by
        rw [← hEn]
        show (f.2.1.rotate (f.1.idxOf (e rR).val + 1)).reverse.flatten = _
        rw [e₁, List.flatten_append]
      rw [hY', ← hEnr, hrho, hsegU, hsegR, hslA, hslBs]
      simp [← hA', ← hB', List.append_assoc]
  exact ⟨p1, p2, p3, hrho, p5, p6, p7, hmemI, hslW ▸ hfO, hsplit⟩

/-- **The face `W` of the final digon on the record**: `A` reads the fringe of the hub's dart of the bigon, `S_u B` the
block `blK`, `S_h` the corner `blH`, and there is no rest; the old reading rotated by the letters of the items after
`L d` and of `A` reads `blK`, `blH` and the fringe; read from the mark, the outer reading is the block between two parts
reading `blH` and the fringe in turn; and the outer map is the content of the record's face. -/
theorem sl_W_reading_digon (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hs : StageInv K letters r) {ds : List D} (hp : st.pieces = [.face ds]) {c : D} (spot : LiftSpot st ds c) {y : D}
    (hb : st.C.faceColour y = true) (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hcd : ¬ st.S.left.SameCycle c y) {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (dat : BLBase k.S₀ k.pl k.s)
    (hWd : Piece.face [k.S₀.S.right (k.S₀.blU k.pl k.s), k.S₀.blR k.pl k.s] ∈ k.S₀.pieces) :
    readingLegs r.program nm (r.slA (e y).val) =
        intervalLegs (k.S₀.fringes (k.S₀.S.right (k.S₀.blR k.pl k.s))) ∧
      readingLegs r.program nm (r.slSegU (e y).val) ++ readingLegs r.program nm (r.slBs (e y).val) =
        k.S₀.blK k.pl k.s ∧
      readingLegs r.program nm (r.slSegR (e y).val) = itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ∧
      r.slRho (e y).val = [] ∧
      (readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).rotate
          (sbItemsLen r.program (r.slY₀ (e y).val) + sbItemsLen r.program (r.slA (e y).val)) =
        k.S₀.blK k.pl k.s ++ itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ++
          intervalLegs (k.S₀.fringes (k.S₀.S.right (k.S₀.blR k.pl k.s))) ∧
      (∃ A B : List SymPlGH.Decision.Even.Open.Item,
        k.S₀.frame.outerReading = A ++ (k.S₀.blK k.pl k.s).map Sum.inl ++ B ∧
        itemLegs B ++ itemLegs A = itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ++
          intervalLegs (k.S₀.fringes (k.S₀.S.right (k.S₀.blR k.pl k.s)))) ∧
      ∀ ℓ : ℕ → ℕ, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map st.ltr)
          ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map ℓ) →
        k.S₀.outerMap ((itemLegs k.S₀.frame.outerReading).map ℓ) =
          contentMap K r (r.slW (e y).val).2.2
            ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map ℓ) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, -, -, -⟩ := sl_W_core_digon hd hu hrun hs hp spot hb move hcd h dat hWd
  exact ⟨p1, p2, p3, p4, p5, p6, p7⟩

/-- **The content of `W` in the final digon on the program of the move, by its parts**: as `sl_W_tgt`, with no rest. -/
theorem sl_W_tgt_digon (hK : K.DetachedLocal) (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hrun : RunInv K r)
    (hs : StageInv K letters r) {ds : List D} (hp : st.pieces = [.face ds]) {c : D} (spot : LiftSpot st ds c) {y : D}
    (hb : st.C.faceColour y = true) (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hcd : ¬ st.S.left.SameCycle c y) {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (dat : BLBase k.S₀ k.pl k.s)
    (hWd : Piece.face [k.S₀.S.right (k.S₀.blU k.pl k.s), k.S₀.blR k.pl k.s] ∈ k.S₀.pieces) :
    ∃ Z : Word,
      (nodeValue K { r with program := r.slProgram (e y).val } (r.slFormOf (r.slW (e y).val).2.2).node).tgt =
        itemsString (r.slProgram (e y).val) ((r.slY₀ (e y).val).map r.slItemFlag) ++ Z ∧
      Z ++ itemsString (r.slProgram (e y).val) ((r.slY₀ (e y).val).map r.slItemFlag) =
        itemsString (r.slProgram (e y).val) ((r.slA (e y).val).map r.slItemFlag) ++
          itemsString (r.slProgram (e y).val) ((r.slSegU (e y).val ++ r.slBs (e y).val).map r.slItemFlag) ++
          itemsString (r.slProgram (e y).val) ((r.slSegR (e y).val).map r.slItemFlag) ++
          itemsString (r.slProgram (e y).val) ((r.slRho (e y).val).map r.slItemFlag) ∧
      ∀ x ∈ (r.slY₀ (e y).val).map r.slItemFlag ++ (r.slA (e y).val).map r.slItemFlag ++
          (r.slSegR (e y).val).map r.slItemFlag ++ (r.slRho (e y).val).map r.slItemFlag ++
          (r.slSegU (e y).val ++ r.slBs (e y).val).map r.slItemFlag, x.1 < (r.slProgram (e y).val).length := by
  obtain ⟨-, -, -, -, -, -, -, hmem, hfW, T, hT₁, hT₂⟩ := sl_W_core_digon hd hu hrun hs hp spot hb move hcd h dat hWd
  exact sl_W_tgt_of hK hrun hs hmem hfW hT₁ hT₂

end Digon

end SymPlGH.Paper.Section14Record
