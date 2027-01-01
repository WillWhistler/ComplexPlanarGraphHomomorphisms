module

public import SymPlGH.Paper.Section14RecordMoveM2RunDeadContent

/-!
# The invariants of the run after the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

At a record of the run where the contraction applies, the record after the move keeps the invariants of the run and
its forms are sound (`M2Run.m2Op_runInv_forms`), from the readings of the faces after the move: at a face not
holding `ra` the legs of its view in runs of blocks (`hFA`, `hFA'`); at the face of `ra` without a closing the legs of
its view with `yf` and `ys` reversed inserted at the cut of the cups (`hFB`, `hFB'`); the cut of its view at the
letter of the cups (`hFC`); with a closing, the cut of its view around the old interval, which spells the string of
the pieces (`hFD`), and the legs of the moved interval named `yf` (`hmov`). The rotation, the contraction
with its cups and the closing keep the other invariants; the graph at the contraction and the items of the trees are
those of the state described.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

set_option maxHeartbeats 1600000 in
/-- **The invariants of the run and the sound forms after the contraction.** -/
theorem M2Run.m2Op_runInv_forms
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hc : st.Clean) (hI : RunInv K r)
    (hFS : r.FormsSound K Kt) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (R : M2Run Kt K letters decs PM r nm d st)
    (hFA : ∀ r₂, m2Core (m2RotStage ops r d) d = some r₂ → ∀ f₁ ∈ (m2RotStage ops r d).faces,
      (m2RotStage ops r d).m2Ra d ∉ f₁.1 →
      readingLegs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys)
          (Record.faceReading ((m2RotStage ops r d).m2Face d f₁)) =
        readingLegs (m2RotStage ops r d).program nm (r.m2View d f₁))
    (hFA' : ∀ r₂, m2Core (m2RotStage ops r d) d = some r₂ → ∀ f₁ ∈ (m2RotStage ops r d).faces,
      (m2RotStage ops r d).m2Ra d ∉ f₁.1 → ∃ Ls : List (List (List ℕ)),
      Ls.flatten = (r.m2View d f₁).map (RItem.legs (m2RotStage ops r d).program nm) ∧
      List.Forall₂ (fun it L => it.legs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys) = L.flatten)
        (Record.faceReading ((m2RotStage ops r d).m2Face d f₁)) Ls)
    (hFB : ∀ r₂, m2Core (m2RotStage ops r d) d = some r₂ → (m2RotStage ops r d).m2Dead d = false →
      ∀ f₁ ∈ (m2RotStage ops r d).faces, (m2RotStage ops r d).m2Ra d ∈ f₁.1 → ∃ P S,
      readingLegs (m2RotStage ops r d).program nm (r.m2View d f₁) = P ++ S ∧
      readingLegs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys)
          (Record.faceReading ((m2RotStage ops r d).m2Face d f₁)) = P ++ (R.yf ++ R.ys.reverse) ++ S ∧
      P.length = (m2RotStage ops r d).m2Pos d)
    (hFB' : ∀ r₂, m2Core (m2RotStage ops r d) d = some r₂ → (m2RotStage ops r d).m2Dead d = false →
      ∀ f₁ ∈ (m2RotStage ops r d).faces, (m2RotStage ops r d).m2Ra d ∈ f₁.1 → ∃ A B, r.m2View d f₁ = A ++ B ∧
      (readingLegs (m2RotStage ops r d).program nm A).length = (m2RotStage ops r d).m2Pos d ∧
      ∃ Ls : List (List (List ℕ)),
        Ls.flatten = A.map (RItem.legs (m2RotStage ops r d).program nm) ++
          (intervalItems ((m2RotStage ops r d).m2Fz d)).map
            (RItem.legs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys)) ++
          (if intervalPieces ((m2RotStage ops r d).m2Fz d) = [] then [] else [R.ys.reverse]) ++
          B.map (RItem.legs (m2RotStage ops r d).program nm) ∧
        List.Forall₂ (fun it L => it.legs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys) = L.flatten)
          (Record.faceReading ((m2RotStage ops r d).m2Face d f₁)) Ls)
    (hFC : ∀ f₁ ∈ (m2RotStage ops r d).faces, (m2RotStage ops r d).m2Ra d ∈ f₁.1 → ∃ Pi Si,
      r.m2View d f₁ = Pi ++ Si ∧ itemLetters (m2RotStage ops r d).program Pi = (m2RotStage ops r d).m2Pos d)
    (hFD : ∀ r₂, m2Core (m2RotStage ops r d) d = some r₂ → (m2RotStage ops r d).m2Dead d = true →
      ∀ f₁ ∈ (m2RotStage ops r d).faces, (m2RotStage ops r d).m2Ra d ∈ f₁.1 → ∃ A M B₁,
      r.m2View d f₁ = A ++ M ++ B₁ ∧ itemLetters (m2RotStage ops r d).program A = (m2RotStage ops r d).m2Pos d ∧
      M.flatMap (m2RotStage ops r d).itemWord =
        piecesWord (m2RotStage ops r d).program (intervalPieces ((m2RotStage ops r d).m2Fz d)) ∧
      ∃ Ls : List (List (List ℕ)),
        Ls.flatten = A.map (RItem.legs (m2RotStage ops r d).program nm) ++
          (intervalItems ((m2RotStage ops r d).m2Fz d)).map
            (RItem.legs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys)) ++
          B₁.map (RItem.legs (m2RotStage ops r d).program nm) ∧
        List.Forall₂ (fun it L => it.legs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys) = L.flatten)
          (Record.faceReading ((m2RotStage ops r d).m2Face d f₁)) Ls)
    (hmov : ∀ r₂, m2Core (m2RotStage ops r d) d = some r₂ → (m2RotStage ops r d).m2Dead d = true →
      readingLegs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys)
        (intervalItems ((m2RotStage ops r d).m2Fz d)) = R.yf)
    {r'' : Record} (h : m2Op ops r d = some r'') : RunInv K r'' ∧ r''.FormsSound K Kt := by
  have hon'' := R.m2Op_progOn ops hu hI h hon
  obtain ⟨r₂, h₂, rfl⟩ := m2Op_eq ops h
  have hA := m2RotStage_agree ops r d
  set r₁ := m2RotStage ops r d with hr₁
  set nm' := r₁.m2Naming nm d R.yf R.ys with hnm'
  obtain ⟨m₂, hm₂⟩ := m2Core_program h₂
  obtain ⟨m₃, hm₃⟩ := m2CloseStage_program (r₁.m2Dead d) (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂
  have hon₂ : ∀ p < r₂.program.length, MagicBlocks.OnWord letters (r₂.program.word p) :=
    onWord_of_prefix (more := m₃) (by rw [← hm₃]; exact hon'')
  have hon₁ : ∀ p < r₁.program.length, MagicBlocks.OnWord letters (r₁.program.word p) :=
    onWord_of_prefix (more := m₂) (by rw [← hm₂]; exact hon₂)
  obtain ⟨hI₁, hFS₁⟩ := m2RotStage_runInvCore ops hrot hI hFS hK hdim PL MC hbank hon₁
  obtain ⟨hface, hx, hx', hz, hdist, hxx, hrest, hbc, hRR, hzc, hLz, hra⟩ := R.geometry_of_agree hu hA
  have hform := m2CupFace_form hface hFS₁
  have hcut := m2RotStage_cut ops hI hFS hK hI₁ hface hFC
  have hC₂ := m2Core_runInvCore hI₁ h₂ hFS₁ hK hdim PL MC hon₂ hface hform hcut hx hx' hz hdist hxx hrest hbc hRR
    hzc hLz hra (R.core_itemsKeyed hD hu hI hA hI₁ h₂) (R.core_itemsOfTrees hu hI hA hI₁ h₂)
  have hFS₂ := m2Core_formsSound hI₁ h₂ hface hform hcut hdim PL hK hFS₁
    (fun p hp => hon₂ p (m2Pn_below hI₁ h₂ p hp))
  have hV := m2RotStage_view (d := d) ops hI hFS hK
  have hnew : ∀ f ∈ r₁.faces, ∀ it ∈ Record.faceReading (r₁.m2Face d f),
      (it.legs r₂.program nm').map st.ltr = r₂.itemWord it := by
    intro f hf it hit
    have hf' : r₁.m2Face d f ∈ r₂.faces := by rw [m2Core_faces_eq h₂]; exact List.mem_map_of_mem hf
    exact R.core_items_letters hD hc hu hI laws hA hI₁ h₂ hC₂.keysNodup it
      (hC₂.itemsOfTrees it (mem_allItems_of_reading hf' hit))
  cases hdead : r₁.m2Dead d
  · -- no closing
    obtain ⟨hcI, hc_l, hcW⟩ := R.core_contentFields_of_legs ops hD hc hu hI hFS laws hK hI₁ h₂ hC₂ hface hform hcut
      (hFA r₂ h₂) (hFB r₂ h₂ hdead) (hFA' r₂ h₂) (hFB' r₂ h₂ hdead)
    have e : m2CloseStage false (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂ = r₂ := rfl
    rw [e]
    exact ⟨hC₂.toRunInv hcI hc_l hcW, hFS₂⟩
  · -- the closing
    rw [hdead] at hon''
    have hclose := m2_dead_close hK hI₁ h₂ hC₂ hdead (r.m2View d) hV hface hform hcut
      fun f hf hraf => by
        obtain ⟨A, M, B₁, h1, h2, h3, -⟩ := hFD r₂ h₂ hdead f hf hraf
        exact ⟨A, M, B₁, h1, h2, h3⟩
    have hy : (r₁.m2Wy d).2 < r₂.program.length := by
      have hpn : r₁.m2Pn d ≠ [] := by
        simp only [Record.m2Dead, Bool.and_eq_true, decide_eq_true_eq] at hdead; exact hdead.2
      have hps : intervalPieces (r₁.m2Fz d) ≠ [] := by
        intro e; apply hpn; simp [Record.m2Pn, e, pieceNodes]
      obtain ⟨-, -, h3⟩ := m2Wy_facts (r := r₁) (d := d) hI₁
      have hlt := h3 hps
      obtain ⟨more, hm⟩ := RTree.norm_grow
        (m2Merge (intervalPieces (r₁.m2Fz d)) (2 * r₁.keyBound) (r₁.m2Wy d).2 (r₁.m2Tx d) (r₁.m2Tx' d))
        ((r₁.m2Wy d).1, 2 * r₁.keyBound + 1)
      rw [m2Core_program_eq h₂]
      show _ < (r₁.m2Nf d).2.1.1.length
      unfold Record.m2Nf
      simp only at hm
      rw [hm, List.length_append]; omega
    have htop : ∃ f ∈ r₂.faces, f.2.2 = r₁.m2CupTop d := by
      obtain ⟨hc0, hra0⟩ := m2CupFace_mem hface
      have hmem : cupChainTop (r₁.m2Pn d) (r₁.m2CupFace d).2.2 r₁.exprs.length ∈ r₂.faces.map (fun f => f.2.2) := by
        rw [m2Core_contents h₂, List.mem_map]
        exact ⟨_, hc0, by rw [if_pos hra0]⟩
      obtain ⟨f, hf, e⟩ := List.mem_map.mp hmem
      exact ⟨f, hf, e⟩
    have hyf : R.yf.map st.ltr = piecesWord r₁.program (intervalPieces (r₁.m2Fz d)) := by
      have hf : R.yf.map st.ltr = intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) := R.fresh.letters_f
      rw [hf, R.intervalWord_pieces hD hu hI, hA.m2Fz]
      obtain ⟨more, hm⟩ := hA.program
      unfold piecesWord
      refine List.flatMap_congr fun x hx => ?_
      simp only [pieceWord, crossWord, hm, WordProgram.word_append _ _ (m2Pieces_below (d := d) hI.toCore x hx)]
    obtain ⟨hC'', hFS''⟩ := m2CloseStage_runInvCore true (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2
      hC₂ hFS₂ hK hdim PL MC (fun _ => hy) (fun _ => htop) hon'' (fun _ => hclose)
    obtain ⟨hcI, hcW⟩ := m2_dead_contents hK hI₁ h₂ hC₂ hdead hC'' (r.m2View d)
      (fun f hf => (hV f hf)) hface hform hcut st.ltr nm nm' (m2View_letters hD hu hI hA) hnew
      (hFA r₂ h₂) (hFA' r₂ h₂) (hFD r₂ h₂ hdead) (by rw [hmov r₂ h₂ hdead]; exact hyf)
    exact ⟨hC''.toRunInv hcI (contentLetters_of_contentWord hcW) hcW, hFS''⟩

set_option maxHeartbeats 1600000 in
/-- **The record after the contraction with its cups** keeps the invariants of the run but the contents, its forms
are sound, and with a closing its content of the face of `ra` is cut before `Y^∨ Y` at the letter of the closing. -/
theorem M2Run.m2Core_stage_facts
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hFS : r.FormsSound K Kt) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (R : M2Run Kt K letters decs PM r nm d st)
    (hFC : ∀ f₁ ∈ (m2RotStage ops r d).faces, (m2RotStage ops r d).m2Ra d ∈ f₁.1 → ∃ Pi Si,
      r.m2View d f₁ = Pi ++ Si ∧ itemLetters (m2RotStage ops r d).program Pi = (m2RotStage ops r d).m2Pos d)
    (hFD : ∀ r₂, m2Core (m2RotStage ops r d) d = some r₂ → (m2RotStage ops r d).m2Dead d = true →
      ∀ f₁ ∈ (m2RotStage ops r d).faces, (m2RotStage ops r d).m2Ra d ∈ f₁.1 → ∃ A M B₁,
      r.m2View d f₁ = A ++ M ++ B₁ ∧ itemLetters (m2RotStage ops r d).program A = (m2RotStage ops r d).m2Pos d ∧
      M.flatMap (m2RotStage ops r d).itemWord =
        piecesWord (m2RotStage ops r d).program (intervalPieces ((m2RotStage ops r d).m2Fz d)) ∧
      ∃ Ls : List (List (List ℕ)),
        Ls.flatten = A.map (RItem.legs (m2RotStage ops r d).program nm) ++
          (intervalItems ((m2RotStage ops r d).m2Fz d)).map
            (RItem.legs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys)) ++
          B₁.map (RItem.legs (m2RotStage ops r d).program nm) ∧
        List.Forall₂ (fun it L => it.legs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys) = L.flatten)
          (Record.faceReading ((m2RotStage ops r d).m2Face d f₁)) Ls)
    {r₂ : Record} (h₂ : m2Core (m2RotStage ops r d) d = some r₂) :
    RunInvCore K r₂ ∧ r₂.FormsSound K Kt ∧ ((m2RotStage ops r d).m2Dead d = true →
      ∀ T, r₂.exprLegs K ((m2RotStage ops r d).m2CupTop d) = some ([], T) → ∃ c e,
        splitItems r₂.program ((m2RotStage ops r d).m2CloseAt d) T = some c ∧
        splitItems r₂.program (2 * (r₂.program.word ((m2RotStage ops r d).m2Wy d).2).length) c.2 = some e ∧
        itemsWord r₂.program e.1 = WordNode.dualWord (r₂.program.word ((m2RotStage ops r d).m2Wy d).2) ++
          r₂.program.word ((m2RotStage ops r d).m2Wy d).2) := by
  have h : m2Op ops r d = some (m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
      ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₂) := by
    unfold m2Op; simp only [h₂, Option.map_some]
  have hon'' := R.m2Op_progOn ops hu hI h hon
  have hA := m2RotStage_agree ops r d
  set r₁ := m2RotStage ops r d with hr₁
  obtain ⟨m₂, hm₂⟩ := m2Core_program h₂
  obtain ⟨m₃, hm₃⟩ := m2CloseStage_program (r₁.m2Dead d) (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂
  have hon₂ : ∀ p < r₂.program.length, MagicBlocks.OnWord letters (r₂.program.word p) :=
    onWord_of_prefix (more := m₃) (by rw [← hm₃]; exact hon'')
  have hon₁ : ∀ p < r₁.program.length, MagicBlocks.OnWord letters (r₁.program.word p) :=
    onWord_of_prefix (more := m₂) (by rw [← hm₂]; exact hon₂)
  obtain ⟨hI₁, hFS₁⟩ := m2RotStage_runInvCore ops hrot hI hFS hK hdim PL MC hbank hon₁
  obtain ⟨hface, hx, hx', hz, hdist, hxx, hrest, hbc, hRR, hzc, hLz, hra⟩ := R.geometry_of_agree hu hA
  have hform := m2CupFace_form hface hFS₁
  have hcut := m2RotStage_cut ops hI hFS hK hI₁ hface hFC
  have hC₂ := m2Core_runInvCore hI₁ h₂ hFS₁ hK hdim PL MC hon₂ hface hform hcut hx hx' hz hdist hxx hrest hbc hRR
    hzc hLz hra (R.core_itemsKeyed hD hu hI hA hI₁ h₂) (R.core_itemsOfTrees hu hI hA hI₁ h₂)
  have hFS₂ := m2Core_formsSound hI₁ h₂ hface hform hcut hdim PL hK hFS₁
    (fun p hp => hon₂ p (m2Pn_below hI₁ h₂ p hp))
  refine ⟨hC₂, hFS₂, fun hdead => ?_⟩
  exact m2_dead_close hK hI₁ h₂ hC₂ hdead (r.m2View d) (m2RotStage_view (d := d) ops hI hFS hK) hface hform hcut
    fun f hf hraf => by
      obtain ⟨A, M, B₁, h1, h2, h3, -⟩ := hFD r₂ h₂ hdead f hf hraf
      exact ⟨A, M, B₁, h1, h2, h3⟩

end SymPlGH.Paper.Section14Record
