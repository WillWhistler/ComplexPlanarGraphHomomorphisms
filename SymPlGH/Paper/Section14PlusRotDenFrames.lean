module

public import SymPlGH.Paper.Section14PlusRotDenChain

/-!
# Parts beside arbitrary units (proof of Lemma 14.36, with Lemma 14.43)

Units on the same word agree (`deq_unit`), so a part beside units depends only on the words of the units
(`deq_besideU_units`). The laws of parts beside units, with arbitrary units on the words that arise:

* `deq_tensor_left_frame`, `deq_tensor_right_frame`, `deq_self_frame`: a part beside a unit, or alone, as a part beside
  units;
* `deq_frame_frame`: a part beside units beside units;
* `deq_frame_comp`: a composite beside units;
* `deq_frame_swap`, `deq_frame_swap_free`: parts on disjoint wires with wires between them move past each other.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {Dt : PTData S d} {X : CompressedExpansion S} {ws : WordProgram}

/-- **Units on the same word agree.** -/
theorem deq_unit {I I' : CExpr S} {w : List (Fin n)} (h : UnitOn Dt X ws I w) (h' : UnitOn Dt X ws I' w) :
    DEq Dt X ws I [] I' [] := by
  obtain ⟨e, he, hv⟩ := h
  obtain ⟨e', he', hv'⟩ := h'
  exact deq_free he he' rfl rfl (by rw [hv, hv'])

/-- A unit on an equal word. -/
theorem UnitOn.of_eq {I : CExpr S} {w w' : List (Fin n)} (h : UnitOn Dt X ws I w) (hw : w = w') :
    UnitOn Dt X ws I w' := hw ▸ h

/-- **A part beside units depends only on the words of the units.** -/
theorem deq_besideU_units {Ia Ia' Ib Ib' p : CExpr S} {k : List PlusVarKey} {a b : List (Fin n)}
    (ha : UnitOn Dt X ws Ia a) (ha' : UnitOn Dt X ws Ia' a) (hb : UnitOn Dt X ws Ib b) (hb' : UnitOn Dt X ws Ib' b)
    (hk : KOk X ws p k) : DEq Dt X ws (besideU Ia p Ib) k (besideU Ia' p Ib') k := by
  have h1 : DEq Dt X ws (.tensor p Ib) k (.tensor p Ib') k :=
    (deq_tensor (DEq.refl p k) (deq_unit hb hb') hk hk).keys (List.append_nil k) (List.append_nil k)
  exact (deq_tensor (deq_unit ha ha') h1 ha.kOk ha'.kOk).keys (List.nil_append k) (List.nil_append k)

/-- **A part beside units beside units**, the outer and inner units replaced by any units on their concatenations. -/
theorem deq_frame_frame {Ia Ib Ia' Ib' Ja Jb p : CExpr S} {k : List PlusVarKey} {a b a' b' : List (Fin n)}
    (ha : UnitOn Dt X ws Ia a) (hb : UnitOn Dt X ws Ib b) (ha' : UnitOn Dt X ws Ia' a') (hb' : UnitOn Dt X ws Ib' b')
    (hJa : UnitOn Dt X ws Ja (a ++ a')) (hJb : UnitOn Dt X ws Jb (b' ++ b)) (hk : KOk X ws p k) :
    DEq Dt X ws (besideU Ia (besideU Ia' p Ib') Ib) k (besideU Ja p Jb) k :=
  (deq_wb_wb ha hb ha' hb' hk).trans (deq_besideU_units (ha.tensor ha') hJa (hb'.tensor hb) hJb hk)

/-- **A part beside a unit on its left** as a part beside units. -/
theorem deq_tensor_left_frame {Ia Ja Jb p : CExpr S} {k : List PlusVarKey} {a : List (Fin n)}
    (ha : UnitOn Dt X ws Ia a) (hJa : UnitOn Dt X ws Ja a) (hJb : UnitOn Dt X ws Jb []) (hk : KOk X ws p k) :
    DEq Dt X ws (.tensor Ia p) k (besideU Ja p Jb) k := by
  have h1 : DEq Dt X ws p k (.tensor p Jb) k := (deq_tensor_nil_right (Dt := Dt) p Jb k hk hJb).symm.keys rfl
    (List.append_nil k)
  exact ((deq_tensor (deq_unit ha hJa) h1 ha.kOk hJa.kOk)).keys (List.nil_append k) (List.nil_append k)

/-- **A part beside a unit on its right** as a part beside units. -/
theorem deq_tensor_right_frame {Ib Ja Jb p : CExpr S} {k : List PlusVarKey} {b : List (Fin n)}
    (hb : UnitOn Dt X ws Ib b) (hJa : UnitOn Dt X ws Ja []) (hJb : UnitOn Dt X ws Jb b) (hk : KOk X ws p k) :
    DEq Dt X ws (.tensor p Ib) k (besideU Ja p Jb) k := by
  have h1 : DEq Dt X ws (.tensor p Ib) k (.tensor p Jb) k :=
    (deq_tensor (DEq.refl p k) (deq_unit hb hJb) hk hk).keys (List.append_nil k) (List.append_nil k)
  have h2 : DEq Dt X ws (.tensor p Jb) k (besideU Ja p Jb) k :=
    (deq_tensor_nil_left (Dt := Dt) Ja (.tensor p Jb) k hJa).symm.keys rfl (List.nil_append k)
  exact h1.trans h2

/-- **A part alone** as a part beside units on the empty word. -/
theorem deq_self_frame {Ja Jb p : CExpr S} {k : List PlusVarKey} (hJa : UnitOn Dt X ws Ja [])
    (hJb : UnitOn Dt X ws Jb []) (hk : KOk X ws p k) : DEq Dt X ws p k (besideU Ja p Jb) k := by
  have h1 : DEq Dt X ws p k (.tensor p Jb) k := (deq_tensor_nil_right (Dt := Dt) p Jb k hk hJb).symm.keys rfl
    (List.append_nil k)
  have h2 : DEq Dt X ws (.tensor p Jb) k (besideU Ja p Jb) k :=
    (deq_tensor_nil_left (Dt := Dt) Ja (.tensor p Jb) k hJa).symm.keys rfl (List.nil_append k)
  exact h1.trans h2

/-- **A composite beside units**, the units of the arms any units on the same words. -/
theorem deq_frame_comp {Ia Ib Ia₁ Ib₁ Ia₂ Ib₂ p p' : CExpr S} {kp kp' : List PlusVarKey} {a b : List (Fin n)}
    (ha : UnitOn Dt X ws Ia a) (hb : UnitOn Dt X ws Ib b) (ha₁ : UnitOn Dt X ws Ia₁ a) (hb₁ : UnitOn Dt X ws Ib₁ b)
    (ha₂ : UnitOn Dt X ws Ia₂ a) (hb₂ : UnitOn Dt X ws Ib₂ b) (hkp : KOk X ws p kp) (hkp' : KOk X ws p' kp') :
    DEq Dt X ws (besideU Ia (.comp p p') Ib) (kp ++ kp') (.comp (besideU Ia₁ p Ib₁) (besideU Ia₂ p' Ib₂))
      (kp ++ kp') :=
  (deq_wb_comp ha hb hkp hkp').trans (deq_comp (deq_besideU_units ha ha₁ hb hb₁ hkp)
    (deq_besideU_units ha ha₂ hb hb₂ hkp') (hkp.wb ha hb) (hkp.wb ha₁ hb₁))

/-- **Parts on disjoint wires with the wires `m` between them move past each other**: `x` on the left applied first
agrees with `y` on the right applied first, when `x` is right-linear and `y` commutes with the left action and keeps
the permutation of its words. -/
theorem deq_frame_swap {J₁ J₂ J₃ J₄ J₅ J₆ J₇ J₈ Im x y : CExpr S} {kx ky : List PlusVarKey}
    {a b m ux vx uy vy : List (Fin n)} (hP : ∀ l a, (Dt.P l a).PassLeft (Dt.R.regAlgebra Dt.laws))
    (hm : UnitOn Dt X ws Im m)
    (hux : ∃ I, UnitOn Dt X ws I ux) (hvx : ∃ I, UnitOn Dt X ws I vx) (huy : ∃ I, UnitOn Dt X ws I uy)
    (hvy : ∃ I, UnitOn Dt X ws I vy)
    (h₁ : UnitOn Dt X ws J₁ a) (h₂ : UnitOn Dt X ws J₂ (m ++ uy ++ b)) (h₃ : UnitOn Dt X ws J₃ (a ++ vx ++ m))
    (h₄ : UnitOn Dt X ws J₄ b) (h₅ : UnitOn Dt X ws J₅ (a ++ ux ++ m)) (h₆ : UnitOn Dt X ws J₆ b)
    (h₇ : UnitOn Dt X ws J₇ a) (h₈ : UnitOn Dt X ws J₈ (m ++ vy ++ b))
    (hwx : Words X ws x ux vx) (hwy : Words X ws y uy vy) (hkx : KOk X ws x kx)
    (hky : KOk X ws y ky) (hrx : RLc Dt X ws x kx) (hly : LCc Dt X ws y ky) (huty : UTc Dt X ws y) :
    DEq Dt X ws (.comp (besideU J₁ x J₂) (besideU J₃ y J₄)) (kx ++ ky)
      (.comp (besideU J₅ y J₆) (besideU J₇ x J₈)) (ky ++ kx) := by
  obtain ⟨Iux, hux⟩ := hux
  obtain ⟨Ivx, hvx⟩ := hvx
  obtain ⟨Iuy, huy⟩ := huy
  obtain ⟨Ivy, hvy⟩ := hvy
  -- the right part with the wires between
  have hky' : KOk X ws (.tensor Im y) ky := hky.unit_tensor hm
  have hwy' : Words X ws (.tensor Im y) (m ++ uy) (m ++ vy) := hm.words.tensor hwy
  have hly' : LCc Dt X ws (.tensor Im y) ky := by
    have := LCc.tensor hP hm.lcc hly huty hm.kOk
    rwa [List.nil_append] at this
  have hut' : UTc Dt X ws (.tensor Im y) := hm.utc.tensor huty
  have hs := deq_wb_swap (Dt := Dt) h₁ h₄ hux hvx (hm.tensor huy) (hm.tensor hvy) hwx hwy' hkx hky' hrx hly' hut'
  -- the frames of the left side
  have l1 : DEq Dt X ws (besideU J₁ x J₂) kx (besideU J₁ x (.tensor (.tensor Im Iuy) J₄)) kx :=
    deq_besideU_units h₁ h₁ h₂ ((hm.tensor huy).tensor h₄) hkx
  have l2 : DEq Dt X ws (besideU J₃ y J₄) ky (besideU (.tensor J₁ Ivx) (.tensor Im y) J₄) ky := by
    have e1 : DEq Dt X ws (besideU J₃ y J₄) ky (besideU (.tensor (.tensor J₁ Ivx) Im) y J₄) ky :=
      deq_besideU_units h₃ ((h₁.tensor hvx).tensor hm) h₄ h₄ hky
    have e2 := deq_besideU_left (h₁.tensor hvx) h₄ hm hky
    exact e1.trans e2
  have r1 : DEq Dt X ws (besideU (.tensor J₁ Iux) (.tensor Im y) J₄) ky (besideU J₅ y J₆) ky := by
    have e2 := (deq_besideU_left (h₁.tensor hux) h₄ hm hky).symm
    exact e2.trans (deq_besideU_units ((h₁.tensor hux).tensor hm) h₅ h₄ h₆ hky)
  have r2 : DEq Dt X ws (besideU J₁ x (.tensor (.tensor Im Ivy) J₄)) kx (besideU J₇ x J₈) kx :=
    deq_besideU_units h₁ h₇ ((hm.tensor hvy).tensor h₄) h₈ hkx
  have lhs := deq_comp l1 l2 (hkx.wb h₁ h₂) (hkx.wb h₁ ((hm.tensor huy).tensor h₄))
  have rhs := deq_comp r1 r2 (hky'.wb (h₁.tensor hux) h₄) (hky.wb h₅ h₆)
  exact (lhs.trans hs).trans rhs

/-- **A part with no keys and a part on disjoint wires, with the wires `m` between them, move past each other.** -/
theorem deq_frame_swap_free {J₁ J₂ J₃ J₄ J₅ J₆ J₇ J₈ Im x y : CExpr S} {ky : List PlusVarKey}
    {a b m ux vx uy vy : List (Fin n)} (hm : UnitOn Dt X ws Im m)
    (hux : ∃ I, UnitOn Dt X ws I ux) (hvx : ∃ I, UnitOn Dt X ws I vx) (huy : ∃ I, UnitOn Dt X ws I uy)
    (hvy : ∃ I, UnitOn Dt X ws I vy)
    (h₁ : UnitOn Dt X ws J₁ a) (h₂ : UnitOn Dt X ws J₂ (m ++ uy ++ b)) (h₃ : UnitOn Dt X ws J₃ (a ++ vx ++ m))
    (h₄ : UnitOn Dt X ws J₄ b) (h₅ : UnitOn Dt X ws J₅ (a ++ ux ++ m)) (h₆ : UnitOn Dt X ws J₆ b)
    (h₇ : UnitOn Dt X ws J₇ a) (h₈ : UnitOn Dt X ws J₈ (m ++ vy ++ b))
    (hwx : Words X ws x ux vx) (hwy : Words X ws y uy vy) (hkx : KOk X ws x [])
    (hky : KOk X ws y ky) :
    DEq Dt X ws (.comp (besideU J₁ x J₂) (besideU J₃ y J₄)) ky
      (.comp (besideU J₅ y J₆) (besideU J₇ x J₈)) ky := by
  obtain ⟨Iux, hux⟩ := hux
  obtain ⟨Ivx, hvx⟩ := hvx
  obtain ⟨Iuy, huy⟩ := huy
  obtain ⟨Ivy, hvy⟩ := hvy
  -- the right part with the wires between
  have hky' : KOk X ws (.tensor Im y) ky := hky.unit_tensor hm
  have hwy' : Words X ws (.tensor Im y) (m ++ uy) (m ++ vy) := hm.words.tensor hwy
  have hs := deq_wb_swap_free (Dt := Dt) h₁ h₄ hux hvx (hm.tensor huy) (hm.tensor hvy) hwx hwy' hkx hky'
  -- the frames of the left side
  have l1 : DEq Dt X ws (besideU J₁ x J₂) [] (besideU J₁ x (.tensor (.tensor Im Iuy) J₄)) [] :=
    deq_besideU_units h₁ h₁ h₂ ((hm.tensor huy).tensor h₄) hkx
  have l2 : DEq Dt X ws (besideU J₃ y J₄) ky (besideU (.tensor J₁ Ivx) (.tensor Im y) J₄) ky := by
    have e1 : DEq Dt X ws (besideU J₃ y J₄) ky (besideU (.tensor (.tensor J₁ Ivx) Im) y J₄) ky :=
      deq_besideU_units h₃ ((h₁.tensor hvx).tensor hm) h₄ h₄ hky
    have e2 := deq_besideU_left (h₁.tensor hvx) h₄ hm hky
    exact e1.trans e2
  have r1 : DEq Dt X ws (besideU (.tensor J₁ Iux) (.tensor Im y) J₄) ky (besideU J₅ y J₆) ky := by
    have e2 := (deq_besideU_left (h₁.tensor hux) h₄ hm hky).symm
    exact e2.trans (deq_besideU_units ((h₁.tensor hux).tensor hm) h₅ h₄ h₆ hky)
  have r2 : DEq Dt X ws (besideU J₁ x (.tensor (.tensor Im Ivy) J₄)) [] (besideU J₇ x J₈) [] :=
    deq_besideU_units h₁ h₇ ((hm.tensor hvy).tensor h₄) h₈ hkx
  have lhs := deq_comp l1 l2 (hkx.wb h₁ h₂) (hkx.wb h₁ ((hm.tensor huy).tensor h₄))
  have rhs := deq_comp r1 r2 (hky'.wb (h₁.tensor hux) h₄) (hky.wb h₅ h₆)
  exact ((lhs.trans hs).keys (List.nil_append ky) rfl).trans (rhs.keys (List.append_nil ky)
    (List.append_nil ky))

end SymPlGH.Paper.Section14Record
