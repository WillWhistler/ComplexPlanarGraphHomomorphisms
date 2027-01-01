module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripHandleFacts
public import SymPlGH.Even.Direct.RecordWordBridge

/-!
# The right outer word of a word subdivision is the dual of the node of its strip value

See Lemma 14.37 (a word subdivision returns the far word followed by the reversed dual
word), Lemma 14.37 (the strip entry is the read gate of its far word), Lemma 14.36.

At a word subdivision whose source is the enlarged leg and whose target is `Y ++ (leg ++ Yᵛ)`, the outer identities
cut the target into `Y`, the leg and `Yᵛ` (`strip_right_port_dual`). The datum letters of the dual of a word are read
off the datum letters of the word (`map_dualWord_of`). So when the letters of a node of the program read forward are
those of `Y`, the right outer word has the datum letters of the node read as its dual (`strip_right_port_node`, the
premise `hw₂` of `RouteStripRows.routeStripWord_key_relift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Ports

variable {n : ℕ} {S : CouponSignature n}

/-- **The right outer word of a word subdivision on the enlarged leg with target `Y ++ (leg ++ Yᵛ)` is `Yᵛ`.** -/
theorem strip_right_port_dual {ws : WordProgram} {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {Cc : CExpr S}
    (hsw : StripWords ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))) {A₀ : ℕ}
    {Y : Word} (hsa : portWordAt ws a = enlargedLegWord A₀)
    (hsb : portWordAt ws b = Y ++ (enlargedLegWord A₀ ++ WordNode.dualWord Y)) :
    portWordAt ws w₂ = WordNode.dualWord Y := by
  obtain ⟨h1, h2⟩ := hsw
  rw [hsb, hsa] at h1
  have hl : Y.length = (portWordAt ws w₁).length := by
    have := congrArg List.length h1
    simp only [List.length_append, length_dualWord] at this
    omega
  obtain ⟨-, e2⟩ := List.append_inj h1 hl
  exact (List.append_cancel_left e2).symm

/-- **The datum letters of the dual of a word are read off the datum letters of the word**, reversed and dualized. -/
theorem map_dualWord_of {α : Type} (lo : Letter → α) (dl : α → α) (hd : ∀ x, lo (dualLetter x) = dl (lo x))
    (w : Word) : (WordNode.dualWord w).map lo = ((w.map lo).reverse).map dl := by
  simp only [WordNode.dualWord, List.map_map, List.map_reverse]
  congr 1
  apply List.map_congr_left
  intro x _
  exact hd x

/-- **The right outer word of a word subdivision has the datum letters of the node of its strip value read as its
dual** (Lemmas 14.36 and 14.37): on the enlarged leg with target `Y ++ (leg ++ Yᵛ)`, when the letters of the
node `j` of the decorated program read forward are those of `Y`, over the word program of the program. -/
theorem strip_right_port_node {α : Type} (lo : Letter → α) (dl : α → α) (hd : ∀ x, lo (dualLetter x) = dl (lo x))
    (P : DecoProgram) {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {Cc : CExpr S}
    (hsw : StripWords (eraseDecorated P) (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))))
    {A₀ : ℕ} {Y : Word} (hsa : portWordAt (eraseDecorated P) a = enlargedLegWord A₀)
    (hsb : portWordAt (eraseDecorated P) b = Y ++ (enlargedLegWord A₀ ++ WordNode.dualWord Y)) (j : ℕ)
    (hY : ((decoWordAt P j true).map Prod.fst).map lo = Y.map lo) :
    (portWordAt (eraseDecorated P) w₂).map lo = (portWordAt (eraseDecorated P) (j, true)).map lo := by
  rw [strip_right_port_dual hsw hsa hsb]
  have hj : portWordAt (eraseDecorated P) (j, true) = WordNode.dualWord ((eraseDecorated P).word j) := rfl
  have hY' : ((eraseDecorated P).word j).map lo = Y.map lo := by
    rw [← word_eraseDecorated]
    exact hY
  rw [hj, map_dualWord_of lo dl hd, map_dualWord_of lo dl hd, hY']

end Ports

end SymPlGH.Record.Direct
