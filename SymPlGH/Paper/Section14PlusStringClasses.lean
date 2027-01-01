module

public import SymPlGH.Paper.Section14DecorationsNames
public import SymPlGH.Core.MalTsevCompactness

/-!
# The class that a string reaches (the proof of Lemma 14.36, 'The class that a string reaches')

For a node `Y` of the program, a bijection `a` and a station `(ς, ω)`, and a point `z` of `Inv`, the node stands
with its right end at a gap of offset `ς`, as the pure numbered string whose letters have the names that `a ∘ ν_Y`
gives them; `𝓗_{Y,a}(z; ς, ω)` is the visible class of the image of `ω` under its matching. The proof computes it
along the program, by one rule for a letter, one for a concatenation and one for a dual.

The data read here (`StringReach`): the program and the lists of the leaves at `z` (the bijections `b₁`, `b₂`, `b` of
the slots, `RibbonDiagram.bSlot`, Lemma 14.47), the names `ν_Y` of the leaves of the program, the visible class of a
summand, the stations of an offset with one summand chosen in every class that occurs at the offset, the offsets at
the right end of the first part of a concatenation and at the left end of the occurrence of a dual, and the matching
of a letter by its name at an offset.

* `StringReach.reach`: **the class reached, computed along the program**: at a letter, the class of the image of `ω`
  under the matching of the letter by its name; at a concatenation `Y = Y₁ Y₂`, the class that `Y₁`, standing at the
  offset `Y₂⁻¹ ς`, reaches from the chosen summand of the class that `Y₂` reaches from `ω`; at a dual of `Y₁`, the
  class `𝓗` occurring at the offset `Y₁ ς` from whose chosen summand `Y₁` reaches the class of `ω`.
* `StringMatch`: the matchings of the nodes (Lemma 14.48): a letter by its name, a concatenation the matching of its
  second part followed by that of its first, a dual the inverse; they take stations to stations and carry visible
  classes to visible classes bijectively.
* `StringReach.reach_spec`: **the computed class is the class that the string reaches**, `𝓗_{Y,a}(z; ς, ω)`.
* `StringReach.stringSet`: the sets `S_{Y,a,ς,ω,𝓗} = {z ∈ Inv : 𝓗_{Y,a}(z; ς, ω) = 𝓗}`, with **the three rules**
  `stringSet_leaf`, `stringSet_cat`, `stringSet_dual`: unions over the names of a letter, over the values of `b₁`,
  `b₂` and the visible classes, and over the values of `b`, of intersections with sets of the same form.
* `stringSet_preserved`: **the sets are preserved** when each is, on `Inv`, the support of a preserved table read at
  the image of the tuple under a map commuting with the operations (the probe `χ_𝓗` enclosed in the loops of the
  strings, read at the names, by (ML3) and (ML4)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations

attribute [local instance] Classical.propDecidable

/-- **The data from which the class that a string reaches is computed along the program** (the proof of Lemma
14.36): the program `D`, the lists of the leaves at every point (`lv`), the names of the letters of the leaves of the
program (`nu`), the visible class of a summand (`cls`), the stations of an offset (`station`) with a chosen summand of
every class (`rep`), the offset at the right end of the first part of a concatenation whose second part is a node
(`offR`), the offset at the left end of the occurrence of a dual of a node (`offD`), and the matching of a letter by its
name at an offset, at every leaf of the program (`lm`). -/
structure StringReach (D : RibbonDiagram) (Z Ω K G Nm Off : Type*) [Group G] [SMul G Nm] where
  lv : Z → ℕ → G
  nu : ℕ → Z → Nm
  cls : Ω → K
  station : Off → Ω → Prop
  rep : Off → K → Ω
  offR : ℕ → Off → Off
  offD : ℕ → Off → Off
  lm : ℕ → Nm → Off → Ω → Ω

namespace StringReach

variable {D : RibbonDiagram} {Z Ω K G Nm Off : Type*} [Group G] [SMul G Nm] (F : StringReach D Z Ω K G Nm Off)

/-- **The class that a string reaches, computed along the program** (the three rules of the proof of Lemma 14.36): a
letter by the matching of its name; a concatenation `Y₁ Y₂` by `Y₂` from `ω`, then `Y₁` from the chosen summand of the
class reached, with the names moved by `b₂` and `b₁`; a dual of `Y₁` as the class occurring at the offset of the left
end from whose chosen summand `Y₁`, with the names moved by `b`, reaches the class of `ω`. The empty node reaches the
class of `ω`. -/
def reach (Y : ℕ) (a : G) (z : Z) (ς : Off) (ω : Ω) : K :=
  match D.progNode Y with
  | .empty => F.cls ω
  | .leaf => F.cls (F.lm Y (a • F.nu Y z) ς ω)
  | .cat Y₁ Y₂ =>
      if _h : Y₁ < Y ∧ Y₂ < Y then
        reach Y₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z (F.offR Y₂ ς)
          (F.rep (F.offR Y₂ ς) (reach Y₂ (a * D.bSlot (F.lv z) Y 1 Y₂) z ς ω))
      else if _h' : Y₁ < Y ∧ Y₂ = Y then reach Y₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z ς ω
      else F.cls ω
  | .dual Y₁ =>
      if _h : Y₁ < Y then
        if hH : ∃ H, (∃ ω', F.station (F.offD Y₁ ς) ω' ∧ F.cls ω' = H) ∧
            reach Y₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z (F.offD Y₁ ς) (F.rep (F.offD Y₁ ς) H) = F.cls ω then
          Classical.choose hH
        else F.cls ω
      else F.cls ω
termination_by Y
decreasing_by all_goals omega

theorem reach_leaf {Y : ℕ} (h : D.progNode Y = .leaf) (a : G) (z : Z) (ς : Off) (ω : Ω) :
    F.reach Y a z ς ω = F.cls (F.lm Y (a • F.nu Y z) ς ω) := by
  rw [reach]; simp only [h]

theorem reach_cat {Y Y₁ Y₂ : ℕ} (h : D.progNode Y = .cat Y₁ Y₂) (h₁ : Y₁ < Y) (h₂ : Y₂ < Y) (a : G) (z : Z)
    (ς : Off) (ω : Ω) :
    F.reach Y a z ς ω = F.reach Y₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z (F.offR Y₂ ς)
      (F.rep (F.offR Y₂ ς) (F.reach Y₂ (a * D.bSlot (F.lv z) Y 1 Y₂) z ς ω)) := by
  rw [reach]; simp only [h, h₁, h₂, and_self, ↓reduceDIte]

/-- A decoration `Y = Y₁ Y`, a concatenation whose second part is the node itself, reaches what `Y₁` reaches. -/
theorem reach_deco {Y Y₁ : ℕ} (h : D.progNode Y = .cat Y₁ Y) (h₁ : Y₁ < Y) (a : G) (z : Z) (ς : Off) (ω : Ω) :
    F.reach Y a z ς ω = F.reach Y₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z ς ω := by
  rw [reach]; simp only [h, h₁, lt_irrefl, and_false, ↓reduceDIte, and_self]

theorem reach_dual {Y Y₁ : ℕ} (h : D.progNode Y = .dual Y₁) (h₁ : Y₁ < Y) (a : G) (z : Z) (ς : Off) (ω : Ω)
    (hH : ∃ H, (∃ ω', F.station (F.offD Y₁ ς) ω' ∧ F.cls ω' = H) ∧
      F.reach Y₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z (F.offD Y₁ ς) (F.rep (F.offD Y₁ ς) H) = F.cls ω) :
    F.reach Y a z ς ω = Classical.choose hH := by
  rw [reach]; simp only [h, h₁, ↓reduceDIte, hH]

/-- **The matchings of the nodes of the program** (Lemma 14.48, with Lemma 14.47 for the names): a letter by the
matching of its name; a concatenation `Y₁ Y₂` by that of `Y₂` followed by that of `Y₁` at the offset of its right end,
the names moved by `b₂` and `b₁`; a dual by the inverse of the matching of its node at the offset of its left end, the
names moved by `b`; the other nodes by the identity. They take stations to stations, and they carry the visible classes
of the stations of an offset to visible classes bijectively; every class occurring at an offset has its chosen summand
there. -/
structure StringMatch where
  m : ℕ → G → Z → Off → Equiv.Perm Ω
  leaf : ∀ Y a z ς, D.progNode Y = .leaf → ∀ ω, m Y a z ς ω = F.lm Y (a • F.nu Y z) ς ω
  cat : ∀ Y Y₁ Y₂ a z ς, D.progNode Y = .cat Y₁ Y₂ → Y₁ < Y → Y₂ < Y → ∀ ω,
    m Y a z ς ω = m Y₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z (F.offR Y₂ ς) (m Y₂ (a * D.bSlot (F.lv z) Y 1 Y₂) z ς ω)
  dual : ∀ Y Y₁ a z ς, D.progNode Y = .dual Y₁ → Y₁ < Y → ∀ ω,
    m Y a z ς ω = (m Y₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z (F.offD Y₁ ς)).symm ω
  empty : ∀ Y a z ς, D.progNode Y = .empty → ∀ ω, m Y a z ς ω = ω
  catLate : ∀ Y Y₁ Y₂ a z ς, D.progNode Y = .cat Y₁ Y₂ → ¬ (Y₁ < Y ∧ Y₂ < Y) → ¬ (Y₁ < Y ∧ Y₂ = Y) → ∀ ω,
    m Y a z ς ω = ω
  deco : ∀ Y Y₁ a z ς, D.progNode Y = .cat Y₁ Y → Y₁ < Y → ∀ ω,
    m Y a z ς ω = m Y₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z ς ω
  dualLate : ∀ Y Y₁ a z ς, D.progNode Y = .dual Y₁ → ¬ Y₁ < Y → ∀ ω, m Y a z ς ω = ω
  staCat : ∀ Y Y₁ Y₂ a z ς ω, D.progNode Y = .cat Y₁ Y₂ → Y₁ < Y → Y₂ < Y → F.station ς ω →
    F.station (F.offR Y₂ ς) (m Y₂ (a * D.bSlot (F.lv z) Y 1 Y₂) z ς ω)
  staDual : ∀ Y Y₁ a z ς ω, D.progNode Y = .dual Y₁ → Y₁ < Y → F.station ς ω →
    F.station (F.offD Y₁ ς) ((m Y₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z (F.offD Y₁ ς)).symm ω)
  carries : ∀ Y a z ς ω ω', F.station ς ω → F.station ς ω' →
    (F.cls (m Y a z ς ω) = F.cls (m Y a z ς ω') ↔ F.cls ω = F.cls ω')
  rep : ∀ o ω, F.station o ω → F.station o (F.rep o (F.cls ω)) ∧ F.cls (F.rep o (F.cls ω)) = F.cls ω

variable {F}

/-- **The computed class is the class that the string reaches** (the proof of Lemma 14.36, 'The class that a string
reaches'): at every station `(ς, ω)`, `reach Y a z ς ω` is the visible class of the image of `ω` under the matching of
the node `Y` with the names `a ∘ ν_Y`. -/
theorem reach_spec (S : F.StringMatch) :
    ∀ Y a z ς ω, F.station ς ω → F.reach Y a z ς ω = F.cls (S.m Y a z ς ω) := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
  intro a z ς ω hω
  cases hY : D.progNode Y with
  | empty =>
      rw [reach]; simp only [hY]; rw [S.empty Y a z ς hY]
  | leaf => rw [F.reach_leaf hY, S.leaf Y a z ς hY]
  | cat Y₁ Y₂ =>
      by_cases hl : Y₁ < Y ∧ Y₂ < Y
      · rw [F.reach_cat hY hl.1 hl.2, S.cat Y Y₁ Y₂ a z ς hY hl.1 hl.2]
        have hs := S.staCat Y Y₁ Y₂ a z ς ω hY hl.1 hl.2 hω
        rw [ih Y₂ hl.2 _ z ς ω hω]
        obtain ⟨hr, hc⟩ := S.rep _ _ hs
        rw [ih Y₁ hl.1 _ z _ _ hr]
        exact (S.carries _ _ z _ _ _ hr hs).mpr hc
      · by_cases hd : Y₁ < Y ∧ Y₂ = Y
        · obtain ⟨hd1, hd2⟩ := hd; subst Y₂
          rw [F.reach_deco hY hd1, S.deco Y Y₁ a z ς hY hd1]
          exact ih Y₁ hd1 _ z ς ω hω
        · rw [reach]; simp only [hY, hl, hd, ↓reduceDIte]; rw [S.catLate Y Y₁ Y₂ a z ς hY hl hd]
  | dual Y₁ =>
      by_cases hl : Y₁ < Y
      · set b := D.bSlot (F.lv z) Y 0 Y₁
        set o := F.offD Y₁ ς
        set ω₀ := (S.m Y₁ (a * b) z o).symm ω with hω₀
        have hs : F.station o ω₀ := S.staDual Y Y₁ a z ς ω hY hl hω
        obtain ⟨hr, hc⟩ := S.rep _ _ hs
        have key : ∀ H, ((∃ ω', F.station o ω' ∧ F.cls ω' = H) ∧
            F.reach Y₁ (a * b) z o (F.rep o H) = F.cls ω) ↔ H = F.cls ω₀ := by
          intro H
          constructor
          · rintro ⟨⟨ω', hω', rfl⟩, he⟩
            obtain ⟨hr', hc'⟩ := S.rep _ _ hω'
            rw [ih Y₁ hl _ z _ _ hr'] at he
            have h2 : F.cls (S.m Y₁ (a * b) z o (F.rep o (F.cls ω'))) =
                F.cls (S.m Y₁ (a * b) z o ω₀) := by
              rw [he, hω₀, Equiv.apply_symm_apply]
            rw [← hc']
            exact (S.carries Y₁ (a * b) z _ _ _ hr' hs).mp h2
          · rintro rfl
            refine ⟨⟨ω₀, hs, rfl⟩, ?_⟩
            rw [ih Y₁ hl _ z _ _ hr]
            have h2 := (S.carries Y₁ (a * b) z _ _ _ hr hs).mpr hc
            rw [h2, hω₀, Equiv.apply_symm_apply]
        have hH : ∃ H, (∃ ω', F.station o ω' ∧ F.cls ω' = H) ∧
            F.reach Y₁ (a * b) z o (F.rep o H) = F.cls ω := ⟨_, (key _).mpr rfl⟩
        rw [F.reach_dual hY hl a z ς ω hH, S.dual Y Y₁ a z ς hY hl]
        exact (key _).mp (Classical.choose_spec hH)
      · rw [reach]; simp only [hY, hl, ↓reduceDIte]; rw [S.dualLate Y Y₁ a z ς hY hl]

variable (F)

/-- **The sets of the classes that the strings reach** (the proof of Lemma 14.36): `S_{Y,a,ς,ω,𝓗}`, the points of
`Inv` at which the node `Y` with the names `a ∘ ν_Y`, standing at the offset `ς`, reaches the class `𝓗` from `ω`. -/
def stringSet (Inv : Z → Prop) (Y : ℕ) (a : G) (ς : Off) (ω : Ω) (H : K) (z : Z) : Prop :=
  Inv z ∧ F.reach Y a z ς ω = H

variable {F}

/-- **The rule for a letter**: the union, over the names `x` whose matching takes `ω` into `𝓗`, of the sets on which
the name of the letter is `x`. -/
theorem stringSet_leaf (Inv : Z → Prop) {Y : ℕ} (h : D.progNode Y = .leaf) (a : G) (ς : Off) (ω : Ω) (H : K)
    (z : Z) : F.stringSet Inv Y a ς ω H z ↔ Inv z ∧ ∃ x, F.cls (F.lm Y x ς ω) = H ∧ a • F.nu Y z = x := by
  unfold stringSet
  rw [F.reach_leaf h]
  exact ⟨fun ⟨hi, he⟩ => ⟨hi, _, he, rfl⟩, fun ⟨hi, x, hx, hxe⟩ => ⟨hi, hxe ▸ hx⟩⟩

/-- **The rule for a concatenation `Y = Y₁ Y₂`**: the union, over the values `a₁`, `a₂` of `b₁`, `b₂` and the
visible classes `𝓗'`, of the intersections of `{b₁ = a₁}`, `{b₂ = a₂}`, `S_{Y₂, a a₂, ς, ω, 𝓗'}` and
`S_{Y₁, a a₁, Y₂⁻¹ς, ω', 𝓗}`, `ω'` the chosen summand of `𝓗'` at the offset `Y₂⁻¹ς`. -/
theorem stringSet_cat (Inv : Z → Prop) {Y Y₁ Y₂ : ℕ} (h : D.progNode Y = .cat Y₁ Y₂) (h₁ : Y₁ < Y) (h₂ : Y₂ < Y)
    (a : G) (ς : Off) (ω : Ω) (H : K) (z : Z) :
    F.stringSet Inv Y a ς ω H z ↔ ∃ (a₁ a₂ : G) (H' : K), D.bSlot (F.lv z) Y 0 Y₁ = a₁ ∧
      D.bSlot (F.lv z) Y 1 Y₂ = a₂ ∧ F.stringSet Inv Y₂ (a * a₂) ς ω H' z ∧
      F.stringSet Inv Y₁ (a * a₁) (F.offR Y₂ ς) (F.rep (F.offR Y₂ ς) H') H z := by
  unfold stringSet
  rw [F.reach_cat h h₁ h₂]
  constructor
  · rintro ⟨hi, he⟩
    exact ⟨_, _, _, rfl, rfl, ⟨hi, rfl⟩, hi, he⟩
  · rintro ⟨a₁, a₂, H', rfl, rfl, ⟨hi, rfl⟩, -, he⟩
    exact ⟨hi, he⟩

/-- **The rule for a dual `Y` of a node `Y₁`**: at a station, the union over the values `a'` of `b` of the
intersections of `{b = a'}` with `S_{Y₁, a a', Y₁ς, ω', 𝓗''}`, `𝓗''` the visible class of `ω` and `ω'` the chosen
summand of `𝓗` at the offset `Y₁ς` of the left end, where `𝓗` occurs there. -/
theorem stringSet_dual (S : F.StringMatch) (Inv : Z → Prop) {Y Y₁ : ℕ} (h : D.progNode Y = .dual Y₁) (h₁ : Y₁ < Y)
    (a : G) {ς : Off} {ω : Ω} (hω : F.station ς ω) (H : K) (z : Z) :
    F.stringSet Inv Y a ς ω H z ↔ ∃ a' : G, D.bSlot (F.lv z) Y 0 Y₁ = a' ∧
      (∃ ω', F.station (F.offD Y₁ ς) ω' ∧ F.cls ω' = H) ∧
      F.stringSet Inv Y₁ (a * a') (F.offD Y₁ ς) (F.rep (F.offD Y₁ ς) H) (F.cls ω) z := by
  unfold stringSet
  set b := D.bSlot (F.lv z) Y 0 Y₁
  set o := F.offD Y₁ ς
  set ω₀ := (S.m Y₁ (a * b) z o).symm ω with hω₀
  have hs : F.station o ω₀ := S.staDual Y Y₁ a z ς ω h h₁ hω
  have hY : F.reach Y a z ς ω = F.cls ω₀ := by
    rw [reach_spec S Y a z ς ω hω, S.dual Y Y₁ a z ς h h₁]
  have key : ((∃ ω', F.station o ω' ∧ F.cls ω' = H) ∧ F.reach Y₁ (a * b) z o (F.rep o H) = F.cls ω) ↔
      H = F.cls ω₀ := by
    constructor
    · rintro ⟨⟨ω', hω', rfl⟩, he⟩
      obtain ⟨hr', hc'⟩ := S.rep _ _ hω'
      rw [reach_spec S Y₁ _ z _ _ hr'] at he
      have h2 : F.cls (S.m Y₁ (a * b) z o (F.rep o (F.cls ω'))) = F.cls (S.m Y₁ (a * b) z o ω₀) := by
        rw [he, hω₀, Equiv.apply_symm_apply]
      rw [← hc']
      exact (S.carries Y₁ (a * b) z _ _ _ hr' hs).mp h2
    · rintro rfl
      obtain ⟨hr, hc⟩ := S.rep _ _ hs
      refine ⟨⟨ω₀, hs, rfl⟩, ?_⟩
      rw [reach_spec S Y₁ _ z _ _ hr, (S.carries Y₁ (a * b) z _ _ _ hr hs).mpr hc, hω₀, Equiv.apply_symm_apply]
  rw [hY]
  constructor
  · rintro ⟨hi, rfl⟩
    obtain ⟨hst, he⟩ := key.mpr rfl
    exact ⟨_, rfl, hst, hi, he⟩
  · rintro ⟨a', rfl, hst, hi, he⟩
    exact ⟨hi, (key.mp ⟨hst, he⟩).symm⟩

end StringReach

/-- **A set that is, on a preserved set `Inv`, the support of a preserved table read at the image of the tuple under
a map commuting with the operations, is preserved** (the proof of Lemma 14.36, 'the sets are preserved': the probe
`χ_𝓗` enclosed in the loops of the strings, a table of the scheme with some labels fixed, read at the names of the
letters, whose maps commute with `φ` by (ML3) and (ML4)). -/
theorem stringSet_preserved {n m : ℕ} {Q Q' : Type*} {op : Q → Q → Q → Q} {op' : Q' → Q' → Q' → Q'}
    {Inv : (Fin n → Q) → Prop} (hInv : PreservesRelation op Inv) {T : (Fin m → Q') → Prop}
    (hT : PreservesRelation op' T) (g : (Fin n → Q) → Fin m → Q')
    (hg : ∀ z₁ z₂ z₃, Inv z₁ → Inv z₂ → Inv z₃ →
      g (fun i => op (z₁ i) (z₂ i) (z₃ i)) = fun j => op' (g z₁ j) (g z₂ j) (g z₃ j))
    {S : (Fin n → Q) → Prop} (hS : ∀ z, S z ↔ Inv z ∧ T (g z)) : PreservesRelation op S := by
  intro z₁ z₂ z₃ h₁ h₂ h₃
  rw [hS] at h₁ h₂ h₃ ⊢
  refine ⟨hInv _ _ _ h₁.1 h₂.1 h₃.1, ?_⟩
  rw [hg _ _ _ h₁.1 h₂.1 h₃.1]
  exact hT _ _ _ h₁.2 h₂.2 h₃.2

end SymPlGH.Paper.Section14Record
