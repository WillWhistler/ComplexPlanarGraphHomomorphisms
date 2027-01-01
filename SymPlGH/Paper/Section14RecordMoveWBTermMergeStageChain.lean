module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageSteps

/-!
# The unshaded bigon on records: the invariants of the expressions through the merged content (Lemma 14.23)

The five steps of the merged content (`Record.mgContent`) keep the invariants of the expressions and forms through the
contents, once the disk is taken out, and the merged content is read along `U a V`, `a` the near side of the root
crossing (`Record.mgContent_gstate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

theorem Record.FaceAt.extends_of {s s' : Record} (hp : ∃ more, s'.program = s.program ++ more)
    (he : ∃ new, s'.exprs = s.exprs ++ new) : s.Extends s' := ⟨hp, he⟩

theorem prog_trans {a b c : WordProgram} (h₁ : ∃ m, b = a ++ m) (h₂ : ∃ m, c = b ++ m) : ∃ m, c = a ++ m := by
  obtain ⟨m₁, rfl⟩ := h₁; obtain ⟨m₂, rfl⟩ := h₂; exact ⟨m₁ ++ m₂, by simp⟩

theorem closeWord_eq_crossWord (ws : WordProgram) (p : ℕ) (inv : Bool) : closeWord ws p inv = crossWord ws p inv := by
  unfold closeWord crossWord; rfl

/-- **The merged content keeps the invariants of the expressions**, the disk taken out, and is read along `U a V`. -/
theorem Record.mgContent_gstate (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis) :
    ((r.mgContent i vis ops).dropFace (r.faceIdx i)).GState K Kt letters (fun s b => K.bank s (K.wire b))
        (fun v => K.gen v.src v.tgt v.f) ∧
      ((r.mgContent i vis ops).dropFace (r.faceIdx i)).FaceAt K (shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i)))
        (r.mgU i ++ rootItems (r.mgRoot i vis) ++ r.mgV i vis) r.itemWord := by
  set fB := r.faceIdx (r.graph.mgKz i) with hfBd
  set fD := r.faceIdx i with hfDd
  set U := r.mgU i with hU
  set S := r.mgS i vis with hSd
  set V := r.mgV i vis with hV
  set DP := r.mgDiskPre i vis with hDP
  set RD := (Record.faceReading (r.mgFD i)).drop DP.length with hRD
  set jB := shiftIdx fD fB with hjB
  have hBD : fB ≠ fD := hsh.fB_ne
  have hDB : fD ≠ fB := Ne.symm hBD
  have hfB : fB < r.faces.length := hsh.fB_lt
  have hfD : fD < r.faces.length := hsh.fD_lt
  have g0 := gstate_of_stage hS hF hK
  have hnode : ∀ it ∈ r.allItems, it.node < r.program.length := allItems_node_lt_mg hS
  -- the readings of the two faces
  have hrB : Record.faceReading (r.faces[fB]'hfB) = (U ++ S) ++ V := by
    rw [Record.mgFB_eq vis hsh, Record.reading_mgFB r i vis (Record.mgJ_lt hS hsh)]
  have hrD : Record.faceReading (r.faces[fD]'hfD) = DP ++ RD := by
    rw [Record.mgFD_eq vis hsh]; exact Record.reading_mgFD_split r i vis
  have hmB : ∀ it ∈ (U ++ S) ++ V, it.node < r.program.length := fun it h =>
    hnode it (mem_allItems_of_reading_mg (List.getElem_mem hfB) (by rw [hrB]; exact h))
  have hmD : ∀ it ∈ DP ++ RD, it.node < r.program.length := fun it h =>
    hnode it (mem_allItems_of_reading_mg (List.getElem_mem hfD) (by rw [hrD]; exact h))
  have A0 := faceAt_of_stage hS hF hfB
  rw [hrB] at A0
  have D0 := faceAt_of_stage hS hF hfD
  rw [hrD] at D0
  have hstr : ∀ (ws more : WordProgram) (L : List RItem), (∀ it ∈ L, it.node < r.program.length) →
      ws = r.program ++ more → itemsString ws (L.map r.itemPair) = L.flatMap r.itemWord := by
    intro ws more L hL hws
    rw [hws, itemsString_append_prog _ _ _ (fun x hx => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx; exact hL it hit), itemsString_itemPair]
  have hlt : ∀ (ws more : WordProgram) (L : List RItem), (∀ it ∈ L, it.node < r.program.length) →
      ws = r.program ++ more → ∀ x ∈ L.map r.itemPair, x.1 < ws.length := by
    intro ws more L hL hws x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    rw [hws, List.length_append]; have := hL it hit; simp only [Record.itemPair]; omega
  have hC : r.mgContent i vis ops = (match S with
      | [it] => (((r.rotBy ops fB ((U ++ S).map r.itemPair)).rotBy ops fD (DP.map r.itemPair)).mgJuxt ops fB fD).mgClose
          fB (itemsString r.program ((V ++ U).map r.itemPair)).length it.node (r.itemInv it)
      | _ => ((r.rotBy ops fB ((U ++ S).map r.itemPair)).rotBy ops fD (DP.map r.itemPair)).mgJuxt ops fB fD).rotBy ops fB
        (V.map r.itemPair) := rfl
  rw [hC]
  -- 1. the face beyond rotated by `U S`
  obtain ⟨g1, A1, P1, ⟨c1, F1⟩, E1, -, Fo1⟩ := A0.rotBy g0 hdim PL ops hrot M hbl hfB
    (hlt r.program [] _ (fun it h => hmB it (List.mem_append_left _ h)) (by simp))
    (hstr r.program [] _ (fun it h => hmB it (List.mem_append_left _ h)) (by simp))
  have D1 := Record.FaceAt.frame g0 g1 ⟨P1, E1⟩ hfB F1 Fo1 hDB hfD D0
  generalize r.rotBy ops fB ((U ++ S).map r.itemPair) = r₁ at g1 A1 P1 F1 E1 Fo1 D1 ⊢
  have hl1 : r₁.faces.length = r.faces.length := by rw [F1, List.length_modify]
  -- 2. the disk rotated by `DP`
  obtain ⟨m1, hm1⟩ := P1
  obtain ⟨g2, D2, P2, ⟨c2, F2⟩, E2, -, Fo2⟩ := D1.rotBy g1 hdim PL ops hrot M hbl (by rw [hl1]; exact hfD)
    (hlt r₁.program m1 _ (fun it h => hmD it (List.mem_append_left _ h)) hm1)
    (hstr r₁.program m1 _ (fun it h => hmD it (List.mem_append_left _ h)) hm1)
  have A2 := Record.FaceAt.frame g1 g2 ⟨P2, E2⟩ (by rw [hl1]; exact hfD) F2 Fo2 hBD (by rw [hl1]; exact hfB) A1
  have P02 : ∃ m, (r₁.rotBy ops fD (DP.map r.itemPair)).program = r.program ++ m := prog_trans ⟨m1, hm1⟩ P2
  generalize r₁.rotBy ops fD (DP.map r.itemPair) = r₂ at g2 D2 P2 F2 E2 Fo2 A2 P02 ⊢
  have hl2 : r₂.faces.length = r.faces.length := by rw [F2, List.length_modify, hl1]
  -- 3. the juxtaposition, the disk taken out
  obtain ⟨g3, A3, P3, -, ⟨c3, F3⟩, -⟩ := Record.FaceAt.juxt g2 hdim ops M hbl (by rw [hl2]; exact hfB)
    (by rw [hl2]; exact hfD) hBD A2 D2
  have P03 : ∃ m, ((r₂.mgJuxt ops fB fD).dropFace fD).program = r.program ++ m := prog_trans P02 P3
  have hl3 : ((r₂.mgJuxt ops fB fD).dropFace fD).faces.length + 1 = r.faces.length := by
    show (List.eraseIdx _ fD).length + 1 = _
    rw [F3, List.length_eraseIdx_of_lt (by rw [List.length_modify, hl2]; exact hfD), List.length_modify, hl2]
    omega
  have hjB3 : jB < ((r₂.mgJuxt ops fB fD).dropFace fD).faces.length := by
    rw [hjB]; unfold shiftIdx; split <;> omega
  generalize r₂.mgJuxt ops fB fD = r₃ at g3 A3 P3 F3 P03 hl3 hjB3 ⊢
  -- 4. the closing of `S` against the near side of `P`
  have step4 : ((match S with
        | [it] => r₃.mgClose fB (itemsString r.program ((V ++ U).map r.itemPair)).length it.node (r.itemInv it)
        | _ => r₃).dropFace fD).GState K Kt letters (fun s b => K.bank s (K.wire b))
          (fun v => K.gen v.src v.tgt v.f) ∧
      ((match S with
        | [it] => r₃.mgClose fB (itemsString r.program ((V ++ U).map r.itemPair)).length it.node (r.itemInv it)
        | _ => r₃).dropFace fD).FaceAt K jB (V ++ (U ++ rootItems (r.mgRoot i vis))) r.itemWord ∧
      (∃ m, ((match S with
        | [it] => r₃.mgClose fB (itemsString r.program ((V ++ U).map r.itemPair)).length it.node (r.itemInv it)
        | _ => r₃).dropFace fD).program = r.program ++ m) ∧
      jB < ((match S with
        | [it] => r₃.mgClose fB (itemsString r.program ((V ++ U).map r.itemPair)).length it.node (r.itemInv it)
        | _ => r₃).dropFace fD).faces.length := by
    rcases hS' : S with _ | ⟨it, _ | ⟨it', rest⟩⟩
    · -- `P` bare
      have hb := hsh.bare hS'
      have hpk : r.mgPKey i vis = none := by
        have := hsh.s_iff.mp hS'; unfold Record.mgHasP at this; simpa using this
      have hDP0 : DP = [] := by rw [hDP]; unfold Record.mgDiskPre; rw [hpk]
      have hRD0 : RD = rootItems (r.mgRoot i vis) := by rw [hRD, hDP0, hb]; rfl
      rw [hS', hDP0, hRD0] at A3
      have e : ∀ X Y Z : List RItem, (X ++ (Y ++ [])) ++ (Z ++ []) = X ++ (Y ++ Z) := by intros; simp
      rw [e] at A3
      exact ⟨g3, A3, P03, hjB3⟩
    · -- `P` with its crossing
      obtain ⟨κ, p, hPK, rfl, post, hread, hperm⟩ := hsh.far it hS'
      have hRD1 : RD = ⟨κ, some false, p⟩ :: post := by rw [hRD, hread, List.drop_left]
      have hpost : post ++ DP = rootItems (r.mgRoot i vis) := eq_of_perm_length_le_one hperm (rootItems_length _)
      rw [hS', hRD1] at A3
      have e : ∀ (X Y P D : List RItem) (a b : RItem), (X ++ (Y ++ [a])) ++ ((b :: P) ++ D) =
          (X ++ Y) ++ a :: b :: (P ++ D) := by intros; simp
      rw [e] at A3
      have hpS : p < r.program.length := hmB ⟨κ, some true, p⟩ (by rw [hS']; simp)
      obtain ⟨m3, hm3⟩ := P03
      have hp3 : p < (r₃.dropFace fD).program.length := by rw [hm3, List.length_append]; omega
      have hx : r.itemWord ⟨κ, some true, p⟩ =
          closeWord (r₃.dropFace fD).program p (r.itemInv ⟨κ, some true, p⟩) := by
        rw [hm3, closeWord_append _ _ hpS, closeWord_eq_crossWord]; rfl
      have hy : r.itemWord ⟨κ, some false, p⟩ =
          WordNode.dualWord (closeWord (r₃.dropFace fD).program p (r.itemInv ⟨κ, some true, p⟩)) := by
        rw [hm3, closeWord_append _ _ hpS, closeWord_eq_crossWord]; rfl
      obtain ⟨c4g, c4a, c4p, -, c4f, -, -⟩ := Record.FaceAt.close g3 hdim PL M hjB3 A3 hp3 _ hx hy
      have hpos : ((V ++ U).flatMap r.itemWord).length =
          (itemsString r.program ((V ++ U).map r.itemPair)).length := by rw [itemsString_itemPair]
      have e4 : (r₃.mgClose fB (itemsString r.program ((V ++ U).map r.itemPair)).length p
          (r.itemInv ⟨κ, some true, p⟩)).dropFace fD = (r₃.dropFace fD).mgClose jB
            ((V ++ U).flatMap r.itemWord).length p (r.itemInv ⟨κ, some true, p⟩) := by
        rw [hpos]; exact Record.dropFace_mgClose r₃ hBD _ _ _
      show ((r₃.mgClose fB (itemsString r.program ((V ++ U).map r.itemPair)).length p
          (r.itemInv ⟨κ, some true, p⟩)).dropFace fD).GState K Kt letters _ _ ∧ _
      rw [e4]
      rw [hpost, List.append_assoc] at c4a
      refine ⟨c4g, c4a, prog_trans ⟨m3, hm3⟩ c4p, ?_⟩
      rw [c4f, List.length_modify]; exact hjB3
    · exfalso
      have : S.length ≤ 1 := by rw [hSd]; unfold Record.mgS; simp only [List.length_take]; split <;> omega
      rw [hS'] at this; simp at this
  obtain ⟨g4, A4, ⟨m4, hm4⟩, hjB4⟩ := step4
  -- 5. the merged face rotated by `V`
  rw [Record.dropFace_rotBy _ hBD]
  obtain ⟨g5, A5, -⟩ := A4.rotBy g4 hdim PL ops hrot M hbl hjB4
    (hlt _ m4 V (fun it h => hmB it (List.mem_append_right _ h)) hm4)
    (hstr _ m4 V (fun it h => hmB it (List.mem_append_right _ h)) hm4)
  exact ⟨g5, A5⟩

end SymPlGH.Paper.Section14Record
