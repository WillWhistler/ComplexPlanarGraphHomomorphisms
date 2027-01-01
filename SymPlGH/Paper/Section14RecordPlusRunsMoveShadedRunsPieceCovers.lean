module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapLink
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivCovers
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlotLayout

/-!
# The ports of the pieces of a string at the moved items (Lemma 14.40)

The pieces of the string of the moved items are, item by item, the node of the item, for an item that reads its node
along it, or a dual of the node written after it, for an item that reads it against it. The port of a piece read
forwards has the occurrences of every other node in the side port of its item (`piece_port`). So an occurrence of a
node other than a written dual in the ports of the pieces stands, as a block, at the moved side of its item
(`Record.pieces_coverC`), and a side read at the moved letters is read at the port of the piece of its item
(`Record.pieces_movedCup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The piece of an item read along or against its node `x`. -/
def PieceOf (ws : WordProgram) (p x : ℕ) (b : Bool) : Prop :=
  (p = x ∧ b = false) ∨ (x < p ∧ p < ws.length ∧ ws.getD p .empty = .dual x ∧ b = true)

/-- **The port of a piece read forwards** has the occurrences of every node other than the piece in the side port of
its item, and as many letters. -/
theorem piece_port (hF : Cat.FlatCat) {ws : WordProgram} (hB : Backward ws) {p x : ℕ} {b : Bool}
    (hpx : PieceOf ws p x b) (hx : x < ws.length) {q : ℕ} (hq : q < ws.length) (hqp : b = true → q ≠ p) :
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, false) =
        portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws x, b) ∧
      Cat.plen ws (Cat.flatAddr ws p, false) = ((Cat.plusProgram ws).word (Cat.flatAddr ws x)).length := by
  rcases hpx with ⟨rfl, rfl⟩ | ⟨hxp, hp, hd, rfl⟩
  · exact ⟨rfl, by rw [plen_eq]⟩
  · have hdual := (hF ws hB p hp q hq).2.1 x hd
    rw [if_neg (Ne.symm (hqp rfl)), List.nil_append] at hdual
    refine ⟨hdual, ?_⟩
    have hdi : ws[p] = .dual x := by
      rw [List.getD_eq_getElem _ _ hp] at hd; exact hd
    rw [plen_eq, Cat.word_flatAddr ws _ hp, Cat.word_flatAddr ws _ hx, word_dual ws p hp x hxp hdi]
    have := length_flatW_dualWord (Cat := Cat) (ws.word x)
    unfold PlusCatalogue.flatW at this; exact this

section Pieces

variable {r : Record} {fW : ℕ} {Pw Mv Qw : List RItem} {pn : List ℕ}

theorem movedS_mid (hrW : Record.faceReading (r.faces.getD fW ([], [], 0)) = Pw ++ Mv ++ Qw) :
    Record.movedS Cat r fW (Record.itemSlots Cat r Pw).length (Record.itemSlots Cat r Mv).length =
      Mv.flatMap (slotG Cat r) := by
  unfold Record.movedS
  rw [readingSlots_eq_itemSlots, hrW, itemSlots_append, itemSlots_append, List.append_assoc, List.drop_left,
    List.take_left]
  rfl

variable (hF : Cat.FlatCat) (hB : Backward r.program) (hlen : pn.length = Mv.length)
  (hpc : ∀ j (hj : j < Mv.length), PieceOf r.program (pn[j]'(lt_of_lt_of_eq hj hlen.symm)) (Mv[j]).node
    (Record.sideDual r (Mv[j]).key (Mv[j]).sideCode))
  (hnode : ∀ it ∈ Mv, it.node < r.program.length)
include hF hB hlen hpc hnode

theorem pieces_hport {q : ℕ} (hq : q < r.program.length) (hqn : ∀ j (hj : j < Mv.length),
    (pn[j]'(by omega)) ≠ (Mv[j]).node → q ≠ pn[j]'(by omega)) :
    ∀ j (hj : j < Mv.length),
      portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
          (Cat.flatAddr r.program (pn[j]'(by omega)), false) =
        portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
          (Cat.flatAddr r.program (Mv[j]).node, Record.sideDual r (Mv[j]).key (Mv[j]).sideCode) ∧
      Cat.plen r.program (Cat.flatAddr r.program (pn[j]'(by omega)), false) = Record.itemLen Cat r (Mv[j]).node := by
  intro j hj
  have hx := hnode _ (List.getElem_mem hj)
  obtain ⟨h1, h2⟩ := piece_port (Cat := Cat) hF hB (hpc j hj) hx hq (fun hb => by
    rcases hpc j hj with ⟨-, hb'⟩ | ⟨hxp, -⟩
    · rw [hb] at hb'; cases hb'
    · exact hqn j hj (by omega))
  exact ⟨h1, by rw [h2, itemLen_eq_qLen hx]⟩

/-- **An occurrence in the ports of the pieces stands, as a block, at the moved side of its item.** -/
theorem Record.pieces_coverC (hrW : Record.faceReading (r.faces.getD fW ([], [], 0)) = Pw ++ Mv ++ Qw)
    (hitem : ∀ it ∈ Mv, (∀ b, it.side = some b → (it.key, it.node) ∈ Record.crossingItems r) ∧
      (it.side = none → ∃ e, (it.key, it.node, e) ∈ Record.readoutItems r))
    {q : ℕ} (hq : q < r.program.length) (hqn : ∀ j (hj : j < Mv.length),
      (pn[j]'(by omega)) ≠ (Mv[j]).node → q ≠ pn[j]'(by omega)) (T : List WPos) :
    Record.PortCoverB Cat K r r.program q (Cat.ports r.program (fwdItems pn))
      (Record.movedS Cat r fW (Record.itemSlots Cat r Pw).length (Record.itemSlots Cat r Mv).length) T := by
  rw [movedS_mid hrW, ports_fwdItems_piecePorts]
  exact portCoverB_pieces (r := r) hlen (pieces_hport hF hB hlen hpc hnode hq hqn) hq hitem
    (itemLen_eq_qLen hq).symm T


/-- **A side read at the moved letters is read at the port of the piece of its item**, at the same places. -/
theorem Record.pieces_movedCup (hrW : Record.faceReading (r.faces.getD fW ([], [], 0)) = Pw ++ Mv ++ Qw)
    (hnd : ((Pw ++ Mv ++ Qw).map RItem.vacPair).Nodup)
    (hkey : ∀ {κ p p' : ℕ}, ((κ, p) ∈ Record.crossingItems r ∨ ∃ e, (κ, p, e) ∈ Record.readoutItems r) →
      ((κ, p') ∈ Record.crossingItems r ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems r) → p = p')
    (hitem : ∀ it ∈ Mv, (∀ b, it.side = some b → (it.key, it.node) ∈ Record.crossingItems r) ∧
      (it.side = none → ∃ e, (it.key, it.node, e) ∈ Record.readoutItems r))
    (hfresh : ∀ j (hj : j < Mv.length) j' (hj' : j' < Mv.length), (pn[j']'(by omega)) ≠ (Mv[j']).node →
      (Mv[j]).node < pn[j']'(by omega))
    {q : ℕ} (hq : q < r.program.length) (hpos : 0 < Record.itemLen Cat r q) {κ c : ℕ} {sd : ℕ × Bool}
    (m : ℕ → ℕ) (hso : Record.SideOcc Cat r q κ c sd)
    (hm : ∀ p < Record.itemLen Cat r q,
      (Record.movedS Cat r fW (Record.itemSlots Cat r Pw).length (Record.itemSlots Cat r Mv).length)[m p]? =
        some (κ, c, occPos (Record.itemLen Cat r q) sd p)) :
    ∃ L₀ w R₀ kd', Cat.ports r.program (fwdItems pn) = L₀ ++ w :: R₀ ∧
      kd' ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w ∧
      ∀ p < Record.itemLen Cat r q, Cat.pLen r.program L₀ + Cat.occPos r.program (Cat.flatAddr r.program q) kd' p = m p := by
  set M := Mv.flatMap (slotG Cat r) with hM
  set n := Record.itemLen Cat r q with hn
  set u := (Record.itemSlots Cat r Pw).length with hu
  set S := Record.readingSlots Cat r fW with hS
  have hmS := movedS_mid (Cat := Cat) hrW
  have hSeq : S = Record.itemSlots Cat r Pw ++ M ++ Record.itemSlots Cat r Qw := by
    rw [hS, readingSlots_eq_itemSlots, hrW, itemSlots_append, itemSlots_append]; rfl
  have hSm : ∀ p < n, S[u + m p]? = some (κ, c, occPos n sd p) := by
    intro p hp
    have h := hm p hp
    rw [hmS] at h
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h
    rw [hSeq, List.append_assoc, List.getElem?_append_right (by omega), show u + m p - u = m p by omega,
      List.getElem?_append_left hlt]
    exact h
  obtain ⟨b, hb⟩ := itemSlots_keyed_nd r _ hnd κ c
  have hbm : ∀ p < n, u + m p = b + occPos n sd p := fun p hp => hb _ _ (by
    have := hSm p hp; rw [hS, readingSlots_eq_itemSlots, hrW] at this; exact this)
  -- the item of the first place
  have h0 := hm 0 hpos
  rw [hmS] at h0
  obtain ⟨j, hj, k, hk, hsk⟩ := flatMap_slotG_decomp (Cat := Cat) r Mv h0
  have hsk' := hsk
  unfold slotG at hsk'
  rw [List.getElem?_map] at hsk'
  obtain ⟨k', hk', ek⟩ := Option.map_eq_some_iff.mp hsk'
  have hkk : k' = k := by
    have hklt : k < Record.itemLen Cat r (Mv[j]).node := by
      have := (List.getElem?_eq_some_iff.mp hk').1; simpa using this
    rw [List.getElem?_range hklt] at hk'
    exact (Option.some.inj hk').symm
  subst hkk
  simp only [Prod.mk.injEq] at ek
  obtain ⟨hkey', hcode, hk0⟩ := ek
  have hoff : ∀ p < n, m p = ((Mv.take j).flatMap (slotG Cat r)).length + occPos n sd p := by
    intro p hp
    have e1 := hbm p hp
    have e0 := hbm 0 hpos
    omega
  have hjp : j < pn.length := by rw [hlen]; exact hj
  have hit : Mv[j] ∈ Mv := List.getElem_mem hj
  have hCR : (κ, (Mv[j]).node) ∈ Record.crossingItems r ∨
      ∃ e, (κ, (Mv[j]).node, e) ∈ Record.readoutItems r := by
    rw [← hkey']
    cases hside : (Mv[j]).side with
    | some bb => exact .inl ((hitem _ hit).1 bb hside)
    | none => exact .inr ((hitem _ hit).2 hside)
  obtain ⟨-, p', hp', hsd⟩ := hso
  have hp'e : p' = (Mv[j]).node := hkey (by
      rcases hp' with h | ⟨e, h⟩
      · exact .inl h
      · exact .inr ⟨e, h⟩) hCR
  subst hp'e
  -- the node is no written dual
  have hqn : ∀ j' (hj' : j' < Mv.length), (pn[j']'(by omega)) ≠ (Mv[j']).node → q ≠ pn[j']'(by omega) := by
    intro j' hj' hne he
    have hlt := hfresh j hj j' hj' hne
    have hpl : pn[j']'(by omega) < r.program.length := by
      rcases hpc j' hj' with ⟨e, -⟩ | ⟨-, h, -⟩
      · exact absurd e hne
      · exact h
    have hfl := (hF r.program hB _ (hnode _ hit) _ hpl).2.2 hlt
    rw [← he] at hfl
    rw [portOccs_of_lt _ (by simpa using hfl)] at hsd
    exact List.not_mem_nil hsd
  have hport := pieces_hport hF hB hlen hpc hnode hq hqn
  have hW : Cat.ports r.program (fwdItems pn) =
      piecePorts Cat r.program (pn.take j) ++ (Cat.flatAddr r.program (pn[j]), false) ::
        piecePorts Cat r.program (pn.drop (j + 1)) := by
    rw [ports_fwdItems_piecePorts]
    unfold piecePorts
    conv_lhs => rw [← List.take_append_drop j pn, List.drop_eq_getElem_cons hjp]
    rw [List.map_append, List.map_cons]
  refine ⟨_, _, _, sd, hW, ?_, fun p hp => ?_⟩
  · rw [(hport j hj).1]
    have h' := hsd
    rw [← hkey', ← hcode] at h'
    exact h'
  · rw [pLen_piecePorts_take hlen hport j (by omega), hoff p hp]
    congr 1
    have hql : Cat.qLen r.program (Cat.flatAddr r.program q) = n := (itemLen_eq_qLen hq).symm
    unfold PlusCatalogue.occPos occPos
    rw [hql]

end Pieces

end SymPlGH.Paper.Section14Record
