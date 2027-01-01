module

public import SymPlGH.Even.Direct.CircleCutsSize
public import SymPlGH.Even.Direct.White.WhitePetalUnglue

/-!
# The circle cuts of an ungluing

Lemma 14.11 (a vacuum factor of an owner unglued onto a born wire through the
current cup) and Lemma 14.34.

An owner with a factor unglued is a composite of the factors, the cup of the current in place of the unglued vacuum, and
the map beside the leg through the current cup. A circle of it is a circle of the map, a circle of the leg (at most one,
its cap closing a one-letter word) or a closed class of the middle word, the target of the factors and the cup. So the
ungluing adds at most three circle cuts and the letters of the other factor (`Expr.cutCount_unglueLast_le`,
`Expr.cutCount_unglueFirst_le`), and the ungluing writer adds at most these to the state
(`nodeCutCount_unglueLast_le`, `nodeCutSum_unglueWriteLast_le` and the mirrors for the first factor).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- The leg through the current cup closes one word by its cap. -/
theorem capSize_cupSnake (κ e₀ w z : ℕ) : capSize ws (cupSnake κ e₀ w z) = (ws.word z).length := by
  simp [cupSnake]

/-- **Ungluing the last factor of an owner adds at most three circle cuts and the letters of the first factor**
(Section 14). -/
theorem cutCount_unglueLast_le {κ e₀ w y z ω x : ℕ} {vb J : SymPlGH.Record.Direct.Expr}
    (hw : (unglueLast κ e₀ w vb J y z).Within ws.length) (hty : (unglueLast κ e₀ w vb J y z).Typed ws)
    (hw₀ : (Expr.comp (.tensor vb (.coupon ω x y)) J).Within ws.length) (hcap : capAddrs vb = [])
    (hy : (ws.word y).length = 1) (hz : (ws.word z).length = 1) :
    cutCount ws listOne tsrc rail (unglueLast κ e₀ w vb J y z) ≤
      cutCount ws listOne tsrc rail (.comp (.tensor vb (.coupon ω x y)) J) + tgtLen ws vb + 3 := by
  have hc := cutCount_comp_le ws listOne tsrc rail hw hty
  have h₁ : cutCount ws listOne tsrc rail (.tensor vb (.cup y)) = 0 :=
    cutCount_eq_zero_of_capAddrs_nil ws listOne tsrc rail (by simp [capAddrs, hcap])
  have h₂ := cutCount_tensor_le ws listOne tsrc rail (f := J) (g := cupSnake κ e₀ w z) hw.2
  have h₃ := (cutCount_le_capSize ws listOne tsrc rail hw.2.2).trans_eq (capSize_cupSnake ws κ e₀ w z)
  have h₄ := closedMiddle_le_tgtLen ws listOne tsrc (.tensor vb (.cup y)) (.tensor J (cupSnake κ e₀ w z))
  have h₅ := cutCount_le_comp_right ws listOne tsrc rail (f := .tensor vb (.coupon ω x y)) (g := J) hw₀
  have hlen : tgtLen ws (.tensor vb (.cup y)) = tgtLen ws vb + 2 := by
    simp only [tgtLen, hy]
  rw [hz] at h₃
  rw [hlen] at h₄
  change cutCount ws listOne tsrc rail (.comp (.tensor vb (.cup y)) (.tensor J (cupSnake κ e₀ w z))) ≤ _
  omega

/-- **Ungluing the first factor of an owner adds at most three circle cuts and the letters of the last factor**
(Section 14). -/
theorem cutCount_unglueFirst_le {κ e₀ w z ω x y : ℕ} {va J : SymPlGH.Record.Direct.Expr}
    (hw : (unglueFirst κ e₀ w va J z).Within ws.length) (hty : (unglueFirst κ e₀ w va J z).Typed ws)
    (hw₀ : (Expr.comp (.tensor (.coupon ω x y) va) J).Within ws.length) (hcap : capAddrs va = [])
    (hz : (ws.word z).length = 1) :
    cutCount ws listOne tsrc rail (unglueFirst κ e₀ w va J z) ≤
      cutCount ws listOne tsrc rail (.comp (.tensor (.coupon ω x y) va) J) + tgtLen ws va + 3 := by
  have hc := cutCount_comp_le ws listOne tsrc rail hw hty
  have h₁ : cutCount ws listOne tsrc rail (.tensor (.cup z) va) = 0 :=
    cutCount_eq_zero_of_capAddrs_nil ws listOne tsrc rail (by simp [capAddrs, hcap])
  have h₂ := cutCount_tensor_le ws listOne tsrc rail (f := cupSnake κ e₀ w z) (g := J) hw.2
  have h₃ := (cutCount_le_capSize ws listOne tsrc rail hw.2.1).trans_eq (capSize_cupSnake ws κ e₀ w z)
  have h₄ := closedMiddle_le_tgtLen ws listOne tsrc (.tensor (.cup z) va) (.tensor (cupSnake κ e₀ w z) J)
  have h₅ := cutCount_le_comp_right ws listOne tsrc rail (f := .tensor (.coupon ω x y) va) (g := J) hw₀
  have hlen : tgtLen ws (.tensor (.cup z) va) = 2 + tgtLen ws va := by
    simp only [tgtLen, hz]
  rw [hz] at h₃
  rw [hlen] at h₄
  change cutCount ws listOne tsrc rail (.comp (.tensor (.cup z) va) (.tensor (cupSnake κ e₀ w z) J)) ≤ _
  omega

variable {ws} in
/-- **The owner with its last factor unglued is typed** when the owner's map reads the first factor and the current,
the leg reads the dual current and the cup coupon reads the dual current followed by the current from the empty word. -/
theorem typed_unglueLast {κ e₀ w y z : ℕ} {vb J : SymPlGH.Record.Direct.Expr} (hvb : vb.Typed ws) (hJ : J.Typed ws)
    (hsrc : J.src ws = vb.tgt ws ++ ws.word y) (he₀ : ws.word e₀ = [])
    (hz : ws.word z = WordNode.dualWord (ws.word y))
    (hw : ws.word w = WordNode.dualWord (ws.word y) ++ ws.word y) :
    (unglueLast κ e₀ w vb J y z).Typed ws := by
  refine ⟨⟨hvb, trivial⟩, ⟨hJ, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩⟩, ?_⟩
  · show ws.word w ++ ws.word z = ws.word z ++ (WordNode.dualWord (ws.word z) ++ ws.word z)
    rw [hw, hz, dualWord_dualWord, List.append_assoc]
  · show vb.tgt ws ++ (ws.word y ++ WordNode.dualWord (ws.word y)) = J.src ws ++ (ws.word e₀ ++ ws.word z)
    rw [hsrc, he₀, hz, List.nil_append, List.append_assoc]

variable {ws} in
/-- **The owner with its first factor unglued is typed** when the owner's map reads the current and the last factor,
the leg reads the dual current and the cup coupon reads the dual current followed by the current from the empty word. -/
theorem typed_unglueFirst {κ e₀ w y z : ℕ} {va J : SymPlGH.Record.Direct.Expr} (hva : va.Typed ws) (hJ : J.Typed ws)
    (hsrc : J.src ws = WordNode.dualWord (ws.word z) ++ va.tgt ws) (he₀ : ws.word e₀ = [])
    (hz : ws.word z = WordNode.dualWord (ws.word y))
    (hw : ws.word w = WordNode.dualWord (ws.word y) ++ ws.word y) :
    (unglueFirst κ e₀ w va J z).Typed ws := by
  refine ⟨⟨trivial, hva⟩, ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩, hJ⟩, ?_⟩
  · show ws.word w ++ ws.word z = ws.word z ++ (WordNode.dualWord (ws.word z) ++ ws.word z)
    rw [hw, hz, dualWord_dualWord, List.append_assoc]
  · show (ws.word z ++ WordNode.dualWord (ws.word z)) ++ va.tgt ws = (ws.word e₀ ++ ws.word z) ++ J.src ws
    rw [hsrc, he₀, List.nil_append, List.append_assoc]

end Expr

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- **The owner with its last factor unglued has at most three circle cuts more than the owner and the letters of the
first factor** (Section 14), read in the program with the words of the ungluing. -/
theorem nodeCutCount_unglueLast_le {m : Macro} (wf : m.WellFormed) {v : MacroVertex} (vIn : v ∈ m.2.2)
    {vb J : SymPlGH.Record.Direct.Expr} {κ ω x y r : ℕ} (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J))
    (hcap : Expr.capAddrs vb = []) (hy : (m.1.word y).length = 1)
    (hty : (unglueLast κ x (m.1.length + 1) vb J y m.1.length).Typed (m.1 ++ unglueWords m y)) :
    nodeCutCount listOne tsrc rail (m.1 ++ unglueWords m y)
        (.inr (unglueLast κ x (m.1.length + 1) vb J y m.1.length), v.2 ++ [(r, true)]) ≤
      nodeCutCount listOne tsrc rail m.1 v + Expr.tgtLen m.1 vb + 3 := by
  obtain ⟨⟨ib, ⟨ix, iy⟩⟩, iJ⟩ := wf.recipes v vIn _ hv
  obtain ⟨len₁, oldW, wz₀, -, -⟩ := unglueWords_spec m iy
  have hlen : (m.1 ++ unglueWords m y).length = m.1.length + 3 := len₁
  have hz : ((m.1 ++ unglueWords m y).word m.1.length).length = 1 := by
    rw [wz₀, length_dualWord, hy]
  have hy' : ((m.1 ++ unglueWords m y).word y).length = 1 := by rw [oldW y iy, hy]
  have hwU : (unglueLast κ x (m.1.length + 1) vb J y m.1.length).Within (m.1 ++ unglueWords m y).length := by
    rw [hlen]
    refine ⟨⟨ib.mono (by omega), ?_⟩, ⟨iJ.mono (by omega), ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩⟩⟩ <;> show _ < _ <;> omega
  have hw₀ : (Expr.comp (.tensor vb (.coupon ω x y)) J).Within (m.1 ++ unglueWords m y).length := by
    rw [hlen]
    exact ⟨⟨ib.mono (by omega), by omega, by omega⟩, iJ.mono (by omega)⟩
  have hc := Expr.cutCount_unglueLast_le (m.1 ++ unglueWords m y) listOne tsrc rail hwU hty hw₀ hcap hy' hz
  have hvb : Expr.tgtLen (m.1 ++ unglueWords m y) vb = Expr.tgtLen m.1 vb := by
    rw [Expr.tgtLen_eq_length, Expr.tgtLen_eq_length, (Expr.words_append m.1 (unglueWords m y) vb ib).2]
  have hold : Expr.cutCount (m.1 ++ unglueWords m y) listOne tsrc rail (.comp (.tensor vb (.coupon ω x y)) J) =
      Expr.cutCount m.1 listOne tsrc rail (.comp (.tensor vb (.coupon ω x y)) J) :=
    Expr.cutCount_append m.1 listOne tsrc rail (r := .comp (.tensor vb (.coupon ω x y)) J) ⟨⟨ib, ix, iy⟩, iJ⟩ _
  have hvc : nodeCutCount listOne tsrc rail m.1 v =
      Expr.cutCount m.1 listOne tsrc rail (.comp (.tensor vb (.coupon ω x y)) J) := by
    simp [nodeCutCount, hv]
  show Expr.cutCount (m.1 ++ unglueWords m y) listOne tsrc rail (unglueLast κ x (m.1.length + 1) vb J y m.1.length) ≤
    nodeCutCount listOne tsrc rail m.1 v + Expr.tgtLen m.1 vb + 3
  omega

/-- **The owner with its first factor unglued has at most three circle cuts more than the owner and the letters of the
last factor** (Section 14). -/
theorem nodeCutCount_unglueFirst_le {m : Macro} (wf : m.WellFormed) {v : MacroVertex} (vIn : v ∈ m.2.2)
    {va J : SymPlGH.Record.Direct.Expr} {κ ω x y r : ℕ} (hv : v.1 = .inr (.comp (.tensor (.coupon ω x y) va) J))
    (hcap : Expr.capAddrs va = []) (hy : (m.1.word y).length = 1)
    (hty : (unglueFirst κ x (m.1.length + 1) va J m.1.length).Typed (m.1 ++ unglueWords m y)) :
    nodeCutCount listOne tsrc rail (m.1 ++ unglueWords m y)
        (.inr (unglueFirst κ x (m.1.length + 1) va J m.1.length), (r, true) :: v.2) ≤
      nodeCutCount listOne tsrc rail m.1 v + Expr.tgtLen m.1 va + 3 := by
  obtain ⟨⟨⟨ix, iy⟩, ia⟩, iJ⟩ := wf.recipes v vIn _ hv
  obtain ⟨len₁, oldW, wz₀, -, -⟩ := unglueWords_spec m iy
  have hlen : (m.1 ++ unglueWords m y).length = m.1.length + 3 := len₁
  have hz : ((m.1 ++ unglueWords m y).word m.1.length).length = 1 := by
    rw [wz₀, length_dualWord, hy]
  have hwU : (unglueFirst κ x (m.1.length + 1) va J m.1.length).Within (m.1 ++ unglueWords m y).length := by
    rw [hlen]
    refine ⟨⟨?_, ia.mono (by omega)⟩, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩, iJ.mono (by omega)⟩⟩ <;> show _ < _ <;> omega
  have hw₀ : (Expr.comp (.tensor (.coupon ω x y) va) J).Within (m.1 ++ unglueWords m y).length := by
    rw [hlen]
    exact ⟨⟨⟨by omega, by omega⟩, ia.mono (by omega)⟩, iJ.mono (by omega)⟩
  have hc := Expr.cutCount_unglueFirst_le (m.1 ++ unglueWords m y) listOne tsrc rail hwU hty hw₀ hcap hz
  have hva : Expr.tgtLen (m.1 ++ unglueWords m y) va = Expr.tgtLen m.1 va := by
    rw [Expr.tgtLen_eq_length, Expr.tgtLen_eq_length, (Expr.words_append m.1 (unglueWords m y) va ia).2]
  have hold : Expr.cutCount (m.1 ++ unglueWords m y) listOne tsrc rail (.comp (.tensor (.coupon ω x y) va) J) =
      Expr.cutCount m.1 listOne tsrc rail (.comp (.tensor (.coupon ω x y) va) J) :=
    Expr.cutCount_append m.1 listOne tsrc rail (r := .comp (.tensor (.coupon ω x y) va) J) ⟨⟨⟨ix, iy⟩, ia⟩, iJ⟩ _
  have hvc : nodeCutCount listOne tsrc rail m.1 v =
      Expr.cutCount m.1 listOne tsrc rail (.comp (.tensor (.coupon ω x y) va) J) := by
    simp [nodeCutCount, hv]
  show Expr.cutCount (m.1 ++ unglueWords m y) listOne tsrc rail (unglueFirst κ x (m.1.length + 1) va J m.1.length) ≤
    nodeCutCount listOne tsrc rail m.1 v + Expr.tgtLen m.1 va + 3
  omega

end SymPlGH.Record.Direct
