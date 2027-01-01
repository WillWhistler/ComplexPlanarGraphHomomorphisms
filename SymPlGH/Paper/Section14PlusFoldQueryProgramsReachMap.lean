module

public import SymPlGH.Paper.Section14PlusStringClasses
public import SymPlGH.Paper.Section14DecorationsWords

/-!
# The class that a string reaches along a homomorphism of the bijections (proof of Lemma 14.36)

Two data of the strings with the same names, classes, stations, representatives, offsets and matchings, whose lists
of the leaves correspond under a homomorphism `f` of the groups of the bijections acting alike on the names, compute
the same class that a string reaches, at a bijection and at its image (`StringReach.reach_map`); so their sets of the
classes reached agree (`StringReach.stringSet_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations

attribute [local instance] Classical.propDecidable

namespace StringReach

variable {D : RibbonDiagram} {Z Ω K G G' Nm Off : Type*} [Group G] [SMul G Nm] [Group G'] [SMul G' Nm]
  (F : StringReach D Z Ω K G Nm Off) (F' : StringReach D Z Ω K G' Nm Off) (f : G →* G')
  (hlv : ∀ z ℓ, F'.lv z ℓ = f (F.lv z ℓ)) (hnu : F'.nu = F.nu) (hcls : F'.cls = F.cls)
  (hst : F'.station = F.station) (hrep : F'.rep = F.rep) (hoR : F'.offR = F.offR) (hoD : F'.offD = F.offD)
  (hlm : F'.lm = F.lm) (hact : ∀ (a : G) (x : Nm), f a • x = a • x)

include hlv hnu hcls hst hrep hoR hoD hlm hact in
/-- **The class that a string reaches along a homomorphism**: at the image of a bijection, the data with the lists
carried by the homomorphism reach the class that the data reach at the bijection. -/
theorem reach_map : ∀ Y (a : G) z ς ω, F'.reach Y (f a) z ς ω = F.reach Y a z ς ω := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
    intro a z ς ω
    have hb : ∀ c ch, D.bSlot (F'.lv z) Y c ch = f (D.bSlot (F.lv z) Y c ch) := by
      intro c ch
      rw [show F'.lv z = fun ℓ => f (F.lv z ℓ) from funext (hlv z)]
      exact RibbonDiagram.bSlot_map f (F.lv z) Y c ch
    cases hY : D.progNode Y with
    | empty =>
      conv_lhs => rw [StringReach.reach]
      conv_rhs => rw [StringReach.reach]
      simp only [hY, hcls]
    | leaf =>
      rw [reach_leaf F' hY, reach_leaf F hY, hcls, hlm, hnu, hact]
    | cat Y₁ Y₂ =>
      by_cases h : Y₁ < Y ∧ Y₂ < Y
      · rw [reach_cat F' hY h.1 h.2, reach_cat F hY h.1 h.2, hb, hb, ← map_mul, ← map_mul, ih Y₂ h.2, hoR, hrep,
          ih Y₁ h.1]
      · by_cases hd : Y₁ < Y ∧ Y₂ = Y
        · obtain ⟨hd1, hd2⟩ := hd
          subst Y₂
          rw [reach_deco F' hY hd1, reach_deco F hY hd1, hb, ← map_mul, ih Y₁ hd1]
        · conv_lhs => rw [StringReach.reach]
          conv_rhs => rw [StringReach.reach]
          simp only [hY, h, hd, ↓reduceDIte, hcls]
    | dual Y₁ =>
      by_cases h : Y₁ < Y
      · conv_lhs => rw [StringReach.reach]
        conv_rhs => rw [StringReach.reach]
        simp only [hY, h, ↓reduceDIte, hb, ← map_mul, ih Y₁ h, hst, hcls, hrep, hoD]
      · conv_lhs => rw [StringReach.reach]
        conv_rhs => rw [StringReach.reach]
        simp only [hY, h, ↓reduceDIte, hcls]

include hlv hnu hcls hst hrep hoR hoD hlm hact in
/-- **The sets of the classes reached along a homomorphism**: at the image of a bijection they are those of the data
at the bijection. -/
theorem stringSet_map (Inv : Z → Prop) (Y : ℕ) (a : G) (ς : Off) (ω : Ω) (H : K) :
    F'.stringSet Inv Y (f a) ς ω H = F.stringSet Inv Y a ς ω H := by
  funext z
  unfold stringSet
  rw [reach_map F F' f hlv hnu hcls hst hrep hoR hoD hlm hact]

end StringReach

end SymPlGH.Paper.Section14Record
