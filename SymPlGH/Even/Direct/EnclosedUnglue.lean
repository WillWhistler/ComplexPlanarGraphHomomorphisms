module

public import SymPlGH.Even.Direct.EnclosedFuse
public import SymPlGH.Even.Direct.CircleCutsUnglue

/-!
# The enclosed strands of an ungluing

Lemma 14.23 (a vacuum factor of an owner unglued onto a born wire through the
current cup) and Lemma 14.23.

An owner with a factor unglued is a composite of the factors, the cup of the current in place of the unglued vacuum, and
the map beside the leg through the current cup. A strand it encloses is a strand enclosed by the map, one enclosed by
the leg (at most three, the letters of the middle word of the leg) or a closed class of the middle word, the target of
the factors and the cup; and the strands enclosed by the map are enclosed by the owner. So the ungluing adds at most
five enclosed strands and the letters of the other factor (`Expr.enclosedCount_unglueLast_le`,
`Expr.enclosedCount_unglueFirst_le`), and the ungluing writer adds at most these to the state
(`nodeEnclosedCount_unglueLast_le`, `nodeEnclosedSum_unglueWriteLast_le` and the mirrors for the first factor).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The leg through the current cup encloses at most the letters of its middle word**. -/
theorem enclosedCount_cupSnake_le {κ e₀ w z : ℕ} (hw : (cupSnake κ e₀ w z).Within ws.length)
    (hT : (cupSnake κ e₀ w z).Typed ws) :
    enclosedCount ws listOne tsrc (cupSnake κ e₀ w z) ≤ 3 * (ws.word z).length := by
  unfold cupSnake at hw hT ⊢
  have h := enclosedCount_comp_le ws listOne tsrc hw hT
  rw [enclosedCount_eq_zero_of_flat ws listOne tsrc (r := .tensor (.coupon κ e₀ w) (.identity z)) ⟨trivial, trivial⟩,
    enclosedCount_eq_zero_of_flat ws listOne tsrc (r := .tensor (.identity z) (.cap z)) ⟨trivial, trivial⟩] at h
  have hm := closedMiddle_le_tgtLen ws listOne tsrc (.tensor (.coupon κ e₀ w) (.identity z))
    (.tensor (.identity z) (.cap z))
  have hlen := congrArg List.length hT.2.2
  simp only [tgt, src, List.length_append] at hlen
  have hd : (WordNode.dualWord (ws.word z)).length = (ws.word z).length := by simp [WordNode.dualWord]
  simp only [tgtLen] at hm
  omega

/-- **Ungluing the last factor of an owner adds at most five enclosed strands and the letters of the first factor**
(Section 14). -/
theorem enclosedCount_unglueLast_le {κ e₀ w y z ω x : ℕ} {vb J : SymPlGH.Record.Direct.Expr}
    (hw : (unglueLast κ e₀ w vb J y z).Within ws.length) (hty : (unglueLast κ e₀ w vb J y z).Typed ws)
    (hw₀ : (Expr.comp (.tensor vb (.coupon ω x y)) J).Within ws.length) (hvb : Flat vb)
    (hy : (ws.word y).length = 1) (hz : (ws.word z).length = 1) :
    enclosedCount ws listOne tsrc (unglueLast κ e₀ w vb J y z) ≤
      enclosedCount ws listOne tsrc (.comp (.tensor vb (.coupon ω x y)) J) + tgtLen ws vb + 5 := by
  have hc := enclosedCount_comp_le ws listOne tsrc hw hty
  have h₁ : enclosedCount ws listOne tsrc (.tensor vb (.cup y)) = 0 :=
    enclosedCount_eq_zero_of_flat ws listOne tsrc ⟨hvb, trivial⟩
  have h₂ := enclosedCount_tensor_le ws listOne tsrc (f := J) (g := cupSnake κ e₀ w z) hw.2
  have h₃ := enclosedCount_cupSnake_le ws listOne tsrc hw.2.2 hty.2.1.2
  have h₄ := closedMiddle_le_tgtLen ws listOne tsrc (.tensor vb (.cup y)) (.tensor J (cupSnake κ e₀ w z))
  have h₅ := enclosedCount_le_comp_right ws listOne tsrc (f := .tensor vb (.coupon ω x y)) (g := J) hw₀
  have hlen : tgtLen ws (.tensor vb (.cup y)) = tgtLen ws vb + 2 := by
    simp only [tgtLen, hy]
  rw [hz] at h₃
  rw [hlen] at h₄
  change enclosedCount ws listOne tsrc (.comp (.tensor vb (.cup y)) (.tensor J (cupSnake κ e₀ w z))) ≤ _
  omega

/-- **Ungluing the first factor of an owner adds at most five enclosed strands and the letters of the last factor**
(Section 14). -/
theorem enclosedCount_unglueFirst_le {κ e₀ w z ω x y : ℕ} {va J : SymPlGH.Record.Direct.Expr}
    (hw : (unglueFirst κ e₀ w va J z).Within ws.length) (hty : (unglueFirst κ e₀ w va J z).Typed ws)
    (hw₀ : (Expr.comp (.tensor (.coupon ω x y) va) J).Within ws.length) (hva : Flat va)
    (hz : (ws.word z).length = 1) :
    enclosedCount ws listOne tsrc (unglueFirst κ e₀ w va J z) ≤
      enclosedCount ws listOne tsrc (.comp (.tensor (.coupon ω x y) va) J) + tgtLen ws va + 5 := by
  have hc := enclosedCount_comp_le ws listOne tsrc hw hty
  have h₁ : enclosedCount ws listOne tsrc (.tensor (.cup z) va) = 0 :=
    enclosedCount_eq_zero_of_flat ws listOne tsrc ⟨trivial, hva⟩
  have h₂ := enclosedCount_tensor_le ws listOne tsrc (f := cupSnake κ e₀ w z) (g := J) hw.2
  have h₃ := enclosedCount_cupSnake_le ws listOne tsrc hw.2.1 hty.2.1.1
  have h₄ := closedMiddle_le_tgtLen ws listOne tsrc (.tensor (.cup z) va) (.tensor (cupSnake κ e₀ w z) J)
  have h₅ := enclosedCount_le_comp_right ws listOne tsrc (f := .tensor (.coupon ω x y) va) (g := J) hw₀
  have hlen : tgtLen ws (.tensor (.cup z) va) = 2 + tgtLen ws va := by
    simp only [tgtLen, hz]
  rw [hz] at h₃
  rw [hlen] at h₄
  change enclosedCount ws listOne tsrc (.comp (.tensor (.cup z) va) (.tensor (cupSnake κ e₀ w z) J)) ≤ _
  omega

end Expr

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The owner with its last factor unglued has at most five enclosed strands more than the owner and the letters of
the first factor** (Section 14), read in the program with the words of the ungluing. -/
theorem nodeEnclosedCount_unglueLast_le {m : Macro} (wf : m.WellFormed) {v : MacroVertex} (vIn : v ∈ m.2.2)
    {vb J : SymPlGH.Record.Direct.Expr} {κ ω x y r : ℕ} (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J))
    (hvb : Expr.Flat vb) (hy : (m.1.word y).length = 1)
    (hty : (unglueLast κ x (m.1.length + 1) vb J y m.1.length).Typed (m.1 ++ unglueWords m y)) :
    nodeEnclosedCount listOne tsrc (m.1 ++ unglueWords m y)
        (.inr (unglueLast κ x (m.1.length + 1) vb J y m.1.length), v.2 ++ [(r, true)]) ≤
      nodeEnclosedCount listOne tsrc m.1 v + Expr.tgtLen m.1 vb + 5 := by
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
  have hc := Expr.enclosedCount_unglueLast_le (m.1 ++ unglueWords m y) listOne tsrc hwU hty hw₀ hvb hy' hz
  have hvb : Expr.tgtLen (m.1 ++ unglueWords m y) vb = Expr.tgtLen m.1 vb := by
    rw [Expr.tgtLen_eq_length, Expr.tgtLen_eq_length, (Expr.words_append m.1 (unglueWords m y) vb ib).2]
  have hold : Expr.enclosedCount (m.1 ++ unglueWords m y) listOne tsrc (.comp (.tensor vb (.coupon ω x y)) J) =
      Expr.enclosedCount m.1 listOne tsrc (.comp (.tensor vb (.coupon ω x y)) J) :=
    Expr.enclosedCount_append m.1 listOne tsrc (r := .comp (.tensor vb (.coupon ω x y)) J) ⟨⟨ib, ix, iy⟩, iJ⟩ _
  have hvc : nodeEnclosedCount listOne tsrc m.1 v =
      Expr.enclosedCount m.1 listOne tsrc (.comp (.tensor vb (.coupon ω x y)) J) := by
    simp [nodeEnclosedCount, hv]
  show Expr.enclosedCount (m.1 ++ unglueWords m y) listOne tsrc (unglueLast κ x (m.1.length + 1) vb J y m.1.length) ≤
    nodeEnclosedCount listOne tsrc m.1 v + Expr.tgtLen m.1 vb + 5
  omega

/-- **The owner with its first factor unglued has at most five enclosed strands more than the owner and the letters of
the last factor** (Section 14). -/
theorem nodeEnclosedCount_unglueFirst_le {m : Macro} (wf : m.WellFormed) {v : MacroVertex} (vIn : v ∈ m.2.2)
    {va J : SymPlGH.Record.Direct.Expr} {κ ω x y r : ℕ} (hv : v.1 = .inr (.comp (.tensor (.coupon ω x y) va) J))
    (hva : Expr.Flat va) (hy : (m.1.word y).length = 1)
    (hty : (unglueFirst κ x (m.1.length + 1) va J m.1.length).Typed (m.1 ++ unglueWords m y)) :
    nodeEnclosedCount listOne tsrc (m.1 ++ unglueWords m y)
        (.inr (unglueFirst κ x (m.1.length + 1) va J m.1.length), (r, true) :: v.2) ≤
      nodeEnclosedCount listOne tsrc m.1 v + Expr.tgtLen m.1 va + 5 := by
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
  have hc := Expr.enclosedCount_unglueFirst_le (m.1 ++ unglueWords m y) listOne tsrc hwU hty hw₀ hva hz
  have hva : Expr.tgtLen (m.1 ++ unglueWords m y) va = Expr.tgtLen m.1 va := by
    rw [Expr.tgtLen_eq_length, Expr.tgtLen_eq_length, (Expr.words_append m.1 (unglueWords m y) va ia).2]
  have hold : Expr.enclosedCount (m.1 ++ unglueWords m y) listOne tsrc (.comp (.tensor (.coupon ω x y) va) J) =
      Expr.enclosedCount m.1 listOne tsrc (.comp (.tensor (.coupon ω x y) va) J) :=
    Expr.enclosedCount_append m.1 listOne tsrc (r := .comp (.tensor (.coupon ω x y) va) J) ⟨⟨⟨ix, iy⟩, ia⟩, iJ⟩ _
  have hvc : nodeEnclosedCount listOne tsrc m.1 v =
      Expr.enclosedCount m.1 listOne tsrc (.comp (.tensor (.coupon ω x y) va) J) := by
    simp [nodeEnclosedCount, hv]
  show Expr.enclosedCount (m.1 ++ unglueWords m y) listOne tsrc (unglueFirst κ x (m.1.length + 1) va J m.1.length) ≤
    nodeEnclosedCount listOne tsrc m.1 v + Expr.tgtLen m.1 va + 5
  omega

end SymPlGH.Record.Direct
