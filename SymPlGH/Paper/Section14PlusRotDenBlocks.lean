module

public import SymPlGH.Paper.Section14PlusRotDenCalcClosure

/-!
# Parts beside units, and parts on disjoint wires moving past each other (Lemma 14.36, with Lemma 14.43)

A part `p` beside units `Ia` on its left and `Ib` on its right is `besideU Ia p Ib`. On compressed expressions with keys:

* `deq_wb_comp`: a composite beside units is the composite of its arms beside the units;
* `deq_wb_wb`: a part beside units beside units is the part beside the tensor products of the units;
* `deq_wb_swap`, `deq_wb_swap_free`: a part `x` on the left of a part `y` on disjoint wires, applied first, agrees
  with `y` applied first, when `x` is right-linear and `y` commutes with the left action and keeps the permutation of
  its words (Lemma 13.25), or when `x` has no keys.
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

variable (X ws) in
/-- **The words of an expression**: where it expands, from `U` to `V`. -/
def Words (c : CExpr S) (U V : List (Fin n)) : Prop :=
  ∀ (u v : List (Fin n)) (x : Expr S u v) (p : List ℕ), CExpr.expandVars X ws c = some (⟨u, v, x⟩, p) → u = U ∧ v = V

theorem Words.comp {c₁ c₂ : CExpr S} {U V W : List (Fin n)} (h₁ : Words X ws c₁ U V) (h₂ : Words X ws c₂ V W) :
    Words X ws (.comp c₁ c₂) U W := by
  intro u w x p h
  obtain ⟨v, x₁, x₂, p₁, p₂, e1, e2, -, -⟩ := expandVars_comp_split h
  exact ⟨(h₁ _ _ _ _ e1).1, (h₂ _ _ _ _ e2).2⟩

theorem Words.tensor {c₁ c₂ : CExpr S} {U V U' V' : List (Fin n)} (h₁ : Words X ws c₁ U V)
    (h₂ : Words X ws c₂ U' V') : Words X ws (.tensor c₁ c₂) (U ++ U') (V ++ V') := by
  intro u v x p h
  obtain ⟨u₁, v₁, u₂, v₂, x₁, x₂, p₁, p₂, rfl, rfl, e1, e2, -, -⟩ := expandVars_tensor_split h
  obtain ⟨rfl, rfl⟩ := h₁ _ _ _ _ e1
  obtain ⟨rfl, rfl⟩ := h₂ _ _ _ _ e2
  exact ⟨rfl, rfl⟩

theorem UnitOn.words {c : CExpr S} {w : List (Fin n)} (h : UnitOn Dt X ws c w) : Words X ws c w w := by
  obtain ⟨e, he, -⟩ := h
  intro u v x p h'
  rw [he, Option.some.injEq] at h'
  obtain ⟨rfl, rfl, -, -⟩ := expandPair_eq h'
  exact ⟨rfl, rfl⟩

/-- A unit on the input word of an expression with known words. -/
theorem unit_of_words {c ia : CExpr S} {U V : List (Fin n)} (hw : Words X ws c U V) (hu : UnitOn Dt X ws ia U) :
    ∀ u v x p, CExpr.expandVars X ws c = some (⟨u, v, x⟩, p) → UnitOn Dt X ws ia u := by
  intro u v x p h
  rw [(hw _ _ _ _ h).1]
  exact hu

/-- A unit on the output word of an expression with known words. -/
theorem unit_of_words' {c ib : CExpr S} {U V : List (Fin n)} (hw : Words X ws c U V) (hu : UnitOn Dt X ws ib V) :
    ∀ u v x p, CExpr.expandVars X ws c = some (⟨u, v, x⟩, p) → UnitOn Dt X ws ib v := by
  intro u v x p h
  rw [(hw _ _ _ _ h).2]
  exact hu

/-- Agreement read through equalities of the lists of keys. -/
theorem DEq.keys {c c' : CExpr S} {k k' k₁ k₁' : List PlusVarKey} (h : DEq Dt X ws c k c' k') (hk : k = k₁)
    (hk' : k' = k₁') : DEq Dt X ws c k₁ c' k₁' := by
  subst hk hk'
  exact h

/-- Agreement in the second arm of a tensor product whose first arm is a unit. -/
theorem DEq.unit_tensor {ia c c' : CExpr S} {k k' : List PlusVarKey} {w : List (Fin n)} (hu : UnitOn Dt X ws ia w)
    (h : DEq Dt X ws c k c' k') : DEq Dt X ws (.tensor ia c) k (.tensor ia c') k' :=
  (deq_tensor (DEq.refl ia []) h hu.kOk hu.kOk).keys (List.nil_append k) (List.nil_append k')

/-- Agreement in the first arm of a tensor product whose second arm is a unit. -/
theorem DEq.tensor_unit {ib c c' : CExpr S} {k k' : List PlusVarKey} {w : List (Fin n)} (hu : UnitOn Dt X ws ib w)
    (h : DEq Dt X ws c k c' k') (hk : KOk X ws c k) (hk' : KOk X ws c' k') :
    DEq Dt X ws (.tensor c ib) k (.tensor c' ib) k' :=
  (deq_tensor h (DEq.refl ib []) hk hk').keys (List.append_nil k) (List.append_nil k')

/-! ## Parts beside units -/

/-- **A part beside units.** -/
def besideU (Ia p Ib : CExpr S) : CExpr S := .tensor Ia (.tensor p Ib)

theorem KOk.unit_tensor {ia c : CExpr S} {k : List PlusVarKey} {w : List (Fin n)} (hu : UnitOn Dt X ws ia w)
    (h : KOk X ws c k) : KOk X ws (.tensor ia c) k := by
  have := KOk.tensor hu.kOk h
  rwa [List.nil_append] at this

theorem KOk.tensor_unit {ib c : CExpr S} {k : List PlusVarKey} {w : List (Fin n)} (hu : UnitOn Dt X ws ib w)
    (h : KOk X ws c k) : KOk X ws (.tensor c ib) k := by
  have := KOk.tensor h hu.kOk
  rwa [List.append_nil] at this

theorem KOk.wb {Ia p Ib : CExpr S} {k : List PlusVarKey} {a b : List (Fin n)} (ha : UnitOn Dt X ws Ia a)
    (hb : UnitOn Dt X ws Ib b) (h : KOk X ws p k) : KOk X ws (besideU Ia p Ib) k :=
  (h.tensor_unit hb).unit_tensor ha

theorem Words.wb {Ia p Ib : CExpr S} {a b U V : List (Fin n)} (ha : UnitOn Dt X ws Ia a) (hb : UnitOn Dt X ws Ib b)
    (h : Words X ws p U V) : Words X ws (besideU Ia p Ib) (a ++ (U ++ b)) (a ++ (V ++ b)) :=
  ha.words.tensor (h.tensor hb.words)

/-- **A composite beside units** is the composite of its arms beside the units. -/
theorem deq_wb_comp {Ia Ib p p' : CExpr S} {kp kp' : List PlusVarKey} {a b : List (Fin n)}
    (ha : UnitOn Dt X ws Ia a) (hb : UnitOn Dt X ws Ib b) (hkp : KOk X ws p kp) (hkp' : KOk X ws p' kp') :
    DEq Dt X ws (besideU Ia (.comp p p') Ib) (kp ++ kp') (.comp (besideU Ia p Ib) (besideU Ia p' Ib)) (kp ++ kp') := by
  have h1 : DEq Dt X ws (.tensor (.comp p p') Ib) (kp ++ kp') (.comp (.tensor p Ib) (.tensor p' Ib)) (kp ++ kp') :=
    (deq_comp_unit (Dt := Dt) p p' Ib kp kp' hb hkp hkp').keys (by simp) (by simp)
  have h2 : DEq Dt X ws (.tensor Ia (.comp (.tensor p Ib) (.tensor p' Ib))) (kp ++ kp')
      (.comp (besideU Ia p Ib) (besideU Ia p' Ib)) (kp ++ kp') :=
    (deq_unit_comp (Dt := Dt) Ia (.tensor p Ib) (.tensor p' Ib) (kp ++ []) (kp' ++ []) ha
      (KOk.tensor hkp hb.kOk)).keys (by simp) (by simp)
  exact (h1.unit_tensor ha).trans h2

/-- **A part beside units beside units** is the part beside the tensor products of the units. -/
theorem deq_wb_wb {Ia Ib Ia' Ib' p : CExpr S} {kp : List PlusVarKey} {a b a' b' : List (Fin n)}
    (ha : UnitOn Dt X ws Ia a) (hb : UnitOn Dt X ws Ib b) (ha' : UnitOn Dt X ws Ia' a') (hb' : UnitOn Dt X ws Ib' b')
    (hkp : KOk X ws p kp) :
    DEq Dt X ws (besideU Ia (besideU Ia' p Ib') Ib) kp (besideU (.tensor Ia Ia') p (.tensor Ib' Ib)) kp := by
  have h1 : DEq Dt X ws (.tensor (.tensor Ia' (.tensor p Ib')) Ib) kp (.tensor Ia' (.tensor (.tensor p Ib') Ib)) kp :=
    (deq_tensor_assoc (Dt := Dt) Ia' (.tensor p Ib') Ib [] kp [] ha'.kOk (KOk.tensor_unit hb' hkp)).keys
      (by simp) (by simp)
  have h2 : DEq Dt X ws (.tensor (.tensor p Ib') Ib) kp (.tensor p (.tensor Ib' Ib)) kp :=
    (deq_tensor_assoc (Dt := Dt) p Ib' Ib kp [] [] hkp hb'.kOk).keys (by simp) (by simp)
  have h3 : DEq Dt X ws (.tensor Ia (.tensor Ia' (.tensor p (.tensor Ib' Ib)))) kp
      (.tensor (.tensor Ia Ia') (.tensor p (.tensor Ib' Ib))) kp :=
    (deq_tensor_assoc (Dt := Dt) Ia Ia' (.tensor p (.tensor Ib' Ib)) [] [] kp ha.kOk ha'.kOk).symm.keys
      (by simp) (by simp)
  exact ((h1.trans (h2.unit_tensor ha')).unit_tensor ha).trans h3

/-- Agreement of parts beside the same units. -/
theorem DEq.besideU {Ia Ib M M' : CExpr S} {k k' : List PlusVarKey} {a b : List (Fin n)} (ha : UnitOn Dt X ws Ia a)
    (hb : UnitOn Dt X ws Ib b) (h : DEq Dt X ws M k M' k') (hk : KOk X ws M k) (hk' : KOk X ws M' k') :
    DEq Dt X ws (besideU Ia M Ib) k (besideU Ia M' Ib) k' :=
  (h.tensor_unit hb hk hk').unit_tensor ha

/-- The left unit of a part beside units, moved onto the part. -/
theorem deq_besideU_left {Ia Ib Iu y : CExpr S} {ky : List PlusVarKey} {a b u : List (Fin n)}
    (ha : UnitOn Dt X ws Ia a) (hb : UnitOn Dt X ws Ib b) (hu : UnitOn Dt X ws Iu u) (hky : KOk X ws y ky) :
    DEq Dt X ws (besideU (.tensor Ia Iu) y Ib) ky (besideU Ia (.tensor Iu y) Ib) ky := by
  have h1 : DEq Dt X ws (.tensor (.tensor Ia Iu) (.tensor y Ib)) ky (.tensor Ia (.tensor Iu (.tensor y Ib))) ky :=
    (deq_tensor_assoc (Dt := Dt) Ia Iu (.tensor y Ib) [] [] ky ha.kOk hu.kOk).keys (by simp) (by simp)
  have h2 : DEq Dt X ws (.tensor Iu (.tensor y Ib)) ky (.tensor (.tensor Iu y) Ib) ky :=
    (deq_tensor_assoc (Dt := Dt) Iu y Ib [] ky [] hu.kOk hky).symm.keys (by simp) (by simp)
  exact h1.trans (h2.unit_tensor ha)

/-- The right unit of a part beside units, moved onto the part. -/
theorem deq_besideU_right {Ia Ib Iu x : CExpr S} {kx : List PlusVarKey} {a b u : List (Fin n)}
    (ha : UnitOn Dt X ws Ia a) (hb : UnitOn Dt X ws Ib b) (hu : UnitOn Dt X ws Iu u) (hkx : KOk X ws x kx) :
    DEq Dt X ws (besideU Ia x (.tensor Iu Ib)) kx (besideU Ia (.tensor x Iu) Ib) kx :=
  ((deq_tensor_assoc (Dt := Dt) x Iu Ib kx [] [] hkx hu.kOk).symm.keys (by simp) (by simp)).unit_tensor ha

/-- **Parts on disjoint wires move past each other**: `x` on the left applied first agrees with `y` on the right
applied first, when `x` is right-linear and `y` commutes with the left action and keeps the permutation of its words
(Lemma 13.25); the keys of `y` move before those of `x`. -/
theorem deq_wb_swap {Ia Ib Iux Ivx Iuy Ivy x y : CExpr S} {kx ky : List PlusVarKey}
    {a b ux vx uy vy : List (Fin n)} (ha : UnitOn Dt X ws Ia a) (hb : UnitOn Dt X ws Ib b)
    (hux : UnitOn Dt X ws Iux ux) (hvx : UnitOn Dt X ws Ivx vx) (huy : UnitOn Dt X ws Iuy uy)
    (hvy : UnitOn Dt X ws Ivy vy) (hwx : Words X ws x ux vx) (hwy : Words X ws y uy vy) (hkx : KOk X ws x kx)
    (hky : KOk X ws y ky) (hrx : RLc Dt X ws x kx) (hly : LCc Dt X ws y ky) (huty : UTc Dt X ws y) :
    DEq Dt X ws (.comp (besideU Ia x (.tensor Iuy Ib)) (besideU (.tensor Ia Ivx) y Ib)) (kx ++ ky)
      (.comp (besideU (.tensor Ia Iux) y Ib) (besideU Ia x (.tensor Ivy Ib))) (ky ++ kx) := by
  have kA : KOk X ws (.tensor x Iuy) kx := hkx.tensor_unit huy
  have kB : KOk X ws (.tensor Ivx y) ky := hky.unit_tensor hvx
  have kC : KOk X ws (.tensor Iux y) ky := hky.unit_tensor hux
  have kD : KOk X ws (.tensor x Ivy) kx := hkx.tensor_unit hvy
  have s12 := deq_comp (deq_besideU_right ha hb huy hkx) (deq_besideU_left ha hb hvx hky)
    ((hkx.tensor_unit (huy.tensor hb)).unit_tensor ha)
    (kA.wb ha hb)
  have s3 := (deq_wb_comp ha hb kA kB).symm
  have s4 : DEq Dt X ws (.comp (.tensor x Iuy) (.tensor Ivx y)) (kx ++ ky) (.tensor x y) (kx ++ ky) :=
    (deq_tensor_comm (Dt := Dt) x y Ivx Iuy kx ky hkx (unit_of_words' hwx hvx) (unit_of_words hwy huy) hrx hly
      huty).symm.keys (by simp) rfl
  have s5 : DEq Dt X ws (.tensor x y) (kx ++ ky) (.comp (.tensor Iux y) (.tensor x Ivy)) (ky ++ kx) :=
    (deq_whisker (Dt := Dt) x y Iux Ivy kx ky hkx hky (unit_of_words hwx hux) (unit_of_words' hwy hvy)).keys rfl
      (by simp)
  have s45 := DEq.besideU ha hb (s4.trans s5) (kA.comp kB) (kC.comp kD)
  have s6 := deq_wb_comp ha hb kC kD
  have s78 := deq_comp (deq_besideU_left ha hb hux hky).symm (deq_besideU_right ha hb hvy hkx).symm (kC.wb ha hb)
    ((hky.tensor_unit hb).unit_tensor (ha.tensor hux))
  exact ((s12.trans s3).trans s45).trans (s6.trans s78)

/-- **A part with no keys on the left moves past a part on disjoint wires** (law (6a)). -/
theorem deq_wb_swap_free {Ia Ib Iux Ivx Iuy Ivy x y : CExpr S} {ky : List PlusVarKey}
    {a b ux vx uy vy : List (Fin n)} (ha : UnitOn Dt X ws Ia a) (hb : UnitOn Dt X ws Ib b)
    (hux : UnitOn Dt X ws Iux ux) (hvx : UnitOn Dt X ws Ivx vx) (huy : UnitOn Dt X ws Iuy uy)
    (hvy : UnitOn Dt X ws Ivy vy) (hwx : Words X ws x ux vx) (hwy : Words X ws y uy vy) (hkx : KOk X ws x [])
    (hky : KOk X ws y ky) :
    DEq Dt X ws (.comp (besideU Ia x (.tensor Iuy Ib)) (besideU (.tensor Ia Ivx) y Ib)) ky
      (.comp (besideU (.tensor Ia Iux) y Ib) (besideU Ia x (.tensor Ivy Ib))) ky := by
  have kA : KOk X ws (.tensor x Iuy) [] := hkx.tensor_unit huy
  have kB : KOk X ws (.tensor Ivx y) ky := hky.unit_tensor hvx
  have kC : KOk X ws (.tensor Iux y) ky := hky.unit_tensor hux
  have kD : KOk X ws (.tensor x Ivy) [] := hkx.tensor_unit hvy
  have s12 := deq_comp (deq_besideU_right ha hb huy hkx) (deq_besideU_left ha hb hvx hky)
    ((hkx.tensor_unit (huy.tensor hb)).unit_tensor ha) (kA.wb ha hb)
  have s3 := (deq_wb_comp ha hb kA kB).symm
  have s4 : DEq Dt X ws (.comp (.tensor x Iuy) (.tensor Ivx y)) ([] ++ ky) (.tensor x y) ([] ++ ky) :=
    (deq_tensor_free (Dt := Dt) x y Ivx Iuy ky hkx (unit_of_words' hwx hvx) (unit_of_words hwy huy)).symm.keys
      (by simp) rfl
  have s5 : DEq Dt X ws (.tensor x y) ([] ++ ky) (.comp (.tensor Iux y) (.tensor x Ivy)) (ky ++ []) :=
    (deq_whisker (Dt := Dt) x y Iux Ivy [] ky hkx hky (unit_of_words hwx hux) (unit_of_words' hwy hvy)).keys rfl
      (by simp)
  have s45 := DEq.besideU ha hb (s4.trans s5) (kA.comp kB) (kC.comp kD)
  have s6 := deq_wb_comp ha hb kC kD
  have s78 := deq_comp (deq_besideU_left ha hb hux hky).symm (deq_besideU_right ha hb hvy hkx).symm (kC.wb ha hb)
    ((hky.tensor_unit hb).unit_tensor (ha.tensor hux))
  exact (((s12.trans s3).trans s45).trans (s6.trans s78)).keys (by simp) (by simp)

end SymPlGH.Paper.Section14Record
