module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesDeadRa

/-!
# The content of the face of `ra` after the closing (Lemma 14.8 on records, proof of Lemma 14.23)

The closing of the cups against the old interval (`m2CloseStage`) gives the face of `ra` the closing of its content
after the cups at the letter `m2CloseAt`, against the dual of the string `U` of the pieces: at every index list it is
the sum over the assignments of the dual of `U` of the content after the cups with the assignment and its reverse
inserted there (`m2Close_value`). The record after the closing reads the legs of the items of the faces after the core
as that record does, and keeps the contents of the other faces (`faceMatch_closeStage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {K : RecordKit} {r₁ r₂ : Record} {d : ℕ}

/-- **The content of the face of `ra` after the closing.** -/
theorem m2Close_value (hK : K.DetachedLocal) (hI₁ : RunInvCore K r₁) (h₂ : m2Core r₁ d = some r₂)
    (hB₂ : Backward r₂.program) (hbel₂ : ∀ e ∈ r₂.exprs, e.NodesBelow r₂.program.length)
    (hface : ∃ f ∈ r₁.faces, r₁.m2Ra d ∈ f.1)
    (hpos : r₁.m2Pos d ≤ (nodeValue K r₁ (r₁.m2CupFace d).2.2).tgt.length) (hpn : r₁.m2Pn d ≠ [])
    (hps : intervalPieces (r₁.m2Fz d) ≠ []) (l : List ℕ) :
    contentMap K (m2CloseStage true (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂) (r₂.exprs.length + 1) l =
      sumOver K.A.dim (SymPlGH.NativeOwner.WordNode.dualWord ((r₁.m2Pn d).flatMap r₂.program.word))
        (fun a => contentMap K r₂ (r₁.m2CupTop d)
          (l.take (r₁.m2CloseAt d) ++ a ++ a.reverse ++ l.drop (r₁.m2CloseAt d))) := by
  set r₃ := m2CloseStage true (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2 r₂ with hr₃
  set U := (r₁.m2Pn d).flatMap r₂.program.word with hU
  have hp₃ : r₃.program = r₂.program ++ [.dual (r₁.m2Wy d).2] := by simp [hr₃, m2CloseStage]
  set fm : BVForm := (r₂.forms.find? fun fm => fm.node == r₁.m2CupTop d).getD
    ⟨r₁.m2CupTop d, none, none, r₁.m2CupTop d⟩ with hfmdef
  have hex : r₃.exprs = r₂.exprs ++ [.close fm.map (r₁.m2CloseAt d) r₂.program.length,
      .close (r₁.m2CupTop d) (r₁.m2CloseAt d) r₂.program.length] := rfl
  have hE : r₂.Extends r₃ := ⟨⟨_, hp₃⟩, ⟨_, hex⟩⟩
  have hlen₂ := length_m2Op_exprs h₂
  have htop : r₁.m2CupTop d < r₂.exprs.length := by
    unfold Record.m2CupTop cupChainTop
    rw [if_neg hpn]
    have : 0 < (r₁.m2Pn d).length := List.length_pos_of_ne_nil hpn
    omega
  have hget : r₃.exprs[r₂.exprs.length + 1]? =
      some (.close (r₁.m2CupTop d) (r₁.m2CloseAt d) r₂.program.length) := by
    rw [hex, List.getElem?_append_right (by omega)]
    simp
  have hval := nodeValue_close_of (K := K) hget (by omega)
  have hword : r₃.program.word r₂.program.length = SymPlGH.NativeOwner.WordNode.dualWord
      (r₂.program.word (r₁.m2Wy d).2) := by
    rw [hp₃, word_snoc_read]; rfl
  have hY : r₂.program.word (r₁.m2Wy d).2 = U := by
    rw [hU, m2Pn_word hI₁ h₂, m2Core_program_eq h₂, m2Nf_word_pieces hI₁ hps]
  have hext := nodeValue_extend hK hE hB₂ hbel₂ _ htop
  have htgt := m2Core_cupTgt hK hI₁ h₂ hface hpos
  have hclose : r₁.m2CloseAt d = r₁.m2Pos d + U.length := by
    unfold Record.m2CloseAt
    rw [← m2Core_program_eq h₂, hY]
  unfold contentMap
  rw [hval, hword, hext, hY]
  show sumOver K.A.dim (((nodeValue K r₂ (r₁.m2CupTop d)).tgt.drop (r₁.m2CloseAt d)).take
      (SymPlGH.NativeOwner.WordNode.dualWord U).length) _ = _
  have hT : ((nodeValue K r₂ (r₁.m2CupTop d)).tgt.drop (r₁.m2CloseAt d)).take
      (SymPlGH.NativeOwner.WordNode.dualWord U).length = SymPlGH.NativeOwner.WordNode.dualWord U := by
    have e : r₁.m2CupTop d = cupChainTop (r₁.m2Pn d) (r₁.m2CupFace d).2.2 r₁.exprs.length := rfl
    rw [e, htgt, hclose]
    have hlt : ((nodeValue K r₁ (r₁.m2CupFace d).2.2).tgt.take (r₁.m2Pos d)).length = r₁.m2Pos d := by
      rw [List.length_take]; omega
    have aux : ∀ (X Y Z W : List Letter), (((X ++ (Y ++ Z ++ W)).drop (X.length + Y.length)).take Z.length) = Z := by
      intro X Y Z W
      rw [show X ++ (Y ++ Z ++ W) = (X ++ Y) ++ (Z ++ W) by simp, List.drop_left' (by simp), List.take_left' rfl]
    have := aux ((nodeValue K r₁ (r₁.m2CupFace d).2.2).tgt.take (r₁.m2Pos d)) U (SymPlGH.NativeOwner.WordNode.dualWord U)
      ((nodeValue K r₁ (r₁.m2CupFace d).2.2).tgt.drop (r₁.m2Pos d))
    rw [hlt] at this
    rw [← hU, List.append_assoc]
    simpa only [List.append_assoc] using this
  rw [hT]

end SymPlGH.Paper.Section14Record
