module

public import SymPlGH.Paper.Section14PlusStringClasses

/-!
# The matchings of the nodes of the program, computed along the program (Lemma 14.48(c))

From the matchings of the letters by their names at the offsets of their right ends (`lmP`, bijections of the
summands), the matching of every node of the program is computed along the program (`matchOf`): a letter by its name,
a concatenation `Y₁ Y₂` by the matching of `Y₂` followed by that of `Y₁` at the offset of its right end, the names
moved by `b₂` and `b₁`, a dual by the inverse of the matching of its node at the offset of its left end, the names
moved by `b`, the other nodes by the identity (Lemma 14.48(c): a concatenation composes, a dual inverts).

The offset `offR Y ς` is the offset at the left end of the node `Y` standing with its right end at `ς`: the left end of
a concatenation is that of its first part standing at the left end of its second (`OffLaws.cat`), the left end of a
dual of `Y₁` is the offset `offD Y₁ ς` at which `Y₁` stands, and `Y₁` standing there ends at `ς` (`OffLaws.dual`), the
other nodes do not move the offset. When every letter takes the stations of its right end bijectively onto those of
its left end and carries visible classes bijectively (`LetterLaws`), so does every node (`matchOf_laws`), and the
matchings of the nodes satisfy the laws of `StringMatch` (`stringMatchOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations

variable {D : RibbonDiagram} {Z Ω K G Nm Off : Type*} [Group G] [SMul G Nm] (F : StringReach D Z Ω K G Nm Off)
  (lmP : ℕ → Nm → Off → Equiv.Perm Ω)

/-- **The matching of a node of the program, computed along the program** (Lemma 14.48(c)). -/
def matchOf (Y : ℕ) (a : G) (z : Z) (ς : Off) : Equiv.Perm Ω :=
  match D.progNode Y with
  | .leaf => lmP Y (a • F.nu Y z) ς
  | .cat Y₁ Y₂ =>
      if h : Y₁ < Y ∧ Y₂ < Y then
        matchOf Y₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z (F.offR Y₂ ς) * matchOf Y₂ (a * D.bSlot (F.lv z) Y 1 Y₂) z ς
      else if _h' : Y₁ < Y ∧ Y₂ = Y then matchOf Y₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z ς
      else 1
  | .dual Y₁ => if h : Y₁ < Y then (matchOf Y₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z (F.offD Y₁ ς))⁻¹ else 1
  | .empty => 1
termination_by Y
decreasing_by all_goals omega

/-- **The offsets at the left ends of the nodes**: a concatenation ends where its first part, standing at the left
end of its second, ends; a dual of `Y₁` ends at the offset at which `Y₁` stands, and `Y₁` standing there ends at the
right end of the dual; the other nodes keep the offset. -/
structure OffLaws : Prop where
  cat : ∀ Y Y₁ Y₂ ς, D.progNode Y = .cat Y₁ Y₂ → Y₁ < Y → Y₂ < Y → F.offR Y ς = F.offR Y₁ (F.offR Y₂ ς)
  dual : ∀ Y Y₁ ς, D.progNode Y = .dual Y₁ → Y₁ < Y → F.offR Y ς = F.offD Y₁ ς ∧ F.offR Y₁ (F.offD Y₁ ς) = ς
  empty : ∀ Y ς, D.progNode Y = .empty → F.offR Y ς = ς
  catLate : ∀ Y Y₁ Y₂ ς, D.progNode Y = .cat Y₁ Y₂ → ¬ (Y₁ < Y ∧ Y₂ < Y) → ¬ (Y₁ < Y ∧ Y₂ = Y) → F.offR Y ς = ς
  deco : ∀ Y Y₁ ς, D.progNode Y = .cat Y₁ Y → Y₁ < Y → F.offR Y ς = F.offR Y₁ ς
  dualLate : ∀ Y Y₁ ς, D.progNode Y = .dual Y₁ → ¬ Y₁ < Y → F.offR Y ς = ς

/-- **The laws of the matchings of the letters**: at a leaf of the program, the matching of the letter by every name
takes the stations of the right end onto those of the left end, and carries the visible classes of the stations
bijectively. -/
structure LetterLaws : Prop where
  station : ∀ Y x ς ω, D.progNode Y = .leaf → F.station ς ω → F.station (F.offR Y ς) (lmP Y x ς ω)
  station_symm : ∀ Y x ς ω, D.progNode Y = .leaf → F.station (F.offR Y ς) ω → F.station ς ((lmP Y x ς).symm ω)
  carries : ∀ Y x ς ω ω', D.progNode Y = .leaf → F.station ς ω → F.station ς ω' →
    (F.cls (lmP Y x ς ω) = F.cls (lmP Y x ς ω') ↔ F.cls ω = F.cls ω')

variable {F lmP}

theorem matchOf_eq (Y : ℕ) (a : G) (z : Z) (ς : Off) : matchOf F lmP Y a z ς = match D.progNode Y with
    | .leaf => lmP Y (a • F.nu Y z) ς
    | .cat Y₁ Y₂ =>
        if h : Y₁ < Y ∧ Y₂ < Y then
          matchOf F lmP Y₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z (F.offR Y₂ ς) *
            matchOf F lmP Y₂ (a * D.bSlot (F.lv z) Y 1 Y₂) z ς
        else if _h' : Y₁ < Y ∧ Y₂ = Y then matchOf F lmP Y₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z ς
        else 1
    | .dual Y₁ => if h : Y₁ < Y then (matchOf F lmP Y₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z (F.offD Y₁ ς))⁻¹ else 1
    | .empty => 1 := by
  rw [matchOf]

/-- **Every node takes the stations of its right end onto those of its left end, and carries the visible classes of
the stations bijectively.** -/
theorem matchOf_laws (hO : OffLaws F) (hL : LetterLaws F lmP) :
    ∀ Y, (∀ a z ς ω, F.station ς ω → F.station (F.offR Y ς) (matchOf F lmP Y a z ς ω)) ∧
      (∀ a z ς ω, F.station (F.offR Y ς) ω → F.station ς ((matchOf F lmP Y a z ς).symm ω)) ∧
      (∀ a z ς ω ω', F.station ς ω → F.station ς ω' →
        (F.cls (matchOf F lmP Y a z ς ω) = F.cls (matchOf F lmP Y a z ς ω') ↔ F.cls ω = F.cls ω')) := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
  cases hY : D.progNode Y with
  | leaf =>
      simp only [matchOf_eq, hY]
      exact ⟨fun a z ς ω h => hL.station Y _ ς ω hY h, fun a z ς ω h => hL.station_symm Y _ ς ω hY h,
        fun a z ς ω ω' h h' => hL.carries Y _ ς ω ω' hY h h'⟩
  | empty =>
      simp only [matchOf_eq, hY]
      refine ⟨fun a z ς ω h => ?_, fun a z ς ω h => ?_, fun a z ς ω ω' _ _ => by simp⟩
      · simpa [hO.empty Y ς hY] using h
      · rw [hO.empty Y ς hY] at h; exact h
  | cat Y₁ Y₂ =>
      by_cases hl : Y₁ < Y ∧ Y₂ < Y
      · simp only [matchOf_eq (Y := Y), hY, hl, and_self, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply]
        obtain ⟨f₁, b₁, c₁⟩ := ih Y₁ hl.1
        obtain ⟨f₂, b₂, c₂⟩ := ih Y₂ hl.2
        refine ⟨fun a z ς ω h => ?_, fun a z ς ω h => ?_, fun a z ς ω ω' h h' => ?_⟩
        · rw [hO.cat Y Y₁ Y₂ ς hY hl.1 hl.2]
          exact f₁ _ z _ _ (f₂ _ z ς ω h)
        · rw [hO.cat Y Y₁ Y₂ ς hY hl.1 hl.2] at h
          rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]
          exact b₂ _ z ς _ (b₁ _ z _ ω h)
        · rw [c₁ _ z _ _ _ (f₂ _ z ς ω h) (f₂ _ z ς ω' h')]
          exact c₂ _ z ς ω ω' h h'
      · by_cases hd : Y₁ < Y ∧ Y₂ = Y
        · obtain ⟨hd1, hd2⟩ := hd; subst Y₂
          have hm : ∀ a z ς, matchOf F lmP Y a z ς = matchOf F lmP Y₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z ς := by
            intro a z ς
            rw [matchOf_eq (Y := Y)]
            simp only [hY, hd1, lt_irrefl, and_false, and_self, ↓reduceDIte]
          simp only [hm]
          obtain ⟨f₁, b₁, c₁⟩ := ih Y₁ hd1
          refine ⟨fun a z ς ω h => ?_, fun a z ς ω h => ?_, fun a z ς ω ω' h h' => ?_⟩
          · rw [hO.deco Y Y₁ ς hY hd1]; exact f₁ _ z ς ω h
          · rw [hO.deco Y Y₁ ς hY hd1] at h; exact b₁ _ z ς ω h
          · exact c₁ _ z ς ω ω' h h'
        · simp only [matchOf_eq (Y := Y), hY, hl, hd, ↓reduceDIte]
          refine ⟨fun a z ς ω h => ?_, fun a z ς ω h => ?_, fun a z ς ω ω' _ _ => by simp⟩
          · simpa [hO.catLate Y Y₁ Y₂ ς hY hl hd] using h
          · rw [hO.catLate Y Y₁ Y₂ ς hY hl hd] at h; exact h
  | dual Y₁ =>
      by_cases hl : Y₁ < Y
      · simp only [matchOf_eq (Y := Y), hY, hl, ↓reduceDIte]
        obtain ⟨f₁, b₁, c₁⟩ := ih Y₁ hl
        refine ⟨fun a z ς ω h => ?_, fun a z ς ω h => ?_, fun a z ς ω ω' h h' => ?_⟩
        · rw [(hO.dual Y Y₁ ς hY hl).1, Equiv.Perm.inv_def]
          exact b₁ _ z _ ω (by rw [(hO.dual Y Y₁ ς hY hl).2]; exact h)
        · rw [(hO.dual Y Y₁ ς hY hl).1] at h
          rw [Equiv.Perm.inv_def, Equiv.symm_symm]
          have := f₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z _ ω h
          rwa [(hO.dual Y Y₁ ς hY hl).2] at this
        · have e := (hO.dual Y Y₁ ς hY hl).2
          have hs : F.station (F.offR Y₁ (F.offD Y₁ ς)) ω := by rw [e]; exact h
          have hs' : F.station (F.offR Y₁ (F.offD Y₁ ς)) ω' := by rw [e]; exact h'
          have u := b₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z _ ω hs
          have u' := b₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z _ ω' hs'
          have k := c₁ (a * D.bSlot (F.lv z) Y 0 Y₁) z _ _ _ u u'
          simp only [Equiv.apply_symm_apply] at k
          rw [Equiv.Perm.inv_def]
          exact k.symm
      · simp only [matchOf_eq (Y := Y), hY, hl, ↓reduceDIte]
        refine ⟨fun a z ς ω h => ?_, fun a z ς ω h => ?_, fun a z ς ω ω' _ _ => by simp⟩
        · simpa [hO.dualLate Y Y₁ ς hY hl] using h
        · rw [hO.dualLate Y Y₁ ς hY hl] at h; exact h

/-- **The matchings of the nodes computed along the program satisfy the laws of the matchings**, with the matchings of
the letters `lmP`, when every class occurring at an offset has its chosen summand there (`hrep`). -/
def stringMatchOf (hlm : ∀ Y x ς ω, F.lm Y x ς ω = lmP Y x ς ω) (hO : OffLaws F) (hL : LetterLaws F lmP)
    (hrep : ∀ o ω, F.station o ω → F.station o (F.rep o (F.cls ω)) ∧ F.cls (F.rep o (F.cls ω)) = F.cls ω) :
    F.StringMatch where
  m := matchOf F lmP
  leaf Y a z ς hY ω := by rw [matchOf_eq]; simp only [hY]; exact (hlm _ _ _ _).symm
  cat Y Y₁ Y₂ a z ς hY h₁ h₂ ω := by
    rw [matchOf_eq]; simp only [hY, h₁, h₂, and_self, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply]
  dual Y Y₁ a z ς hY h₁ ω := by rw [matchOf_eq]; simp only [hY, h₁, ↓reduceDIte]; rfl
  empty Y a z ς hY ω := by rw [matchOf_eq]; simp only [hY]; rfl
  catLate Y Y₁ Y₂ a z ς hY hl hd ω := by rw [matchOf_eq]; simp only [hY, hl, hd, ↓reduceDIte]; rfl
  deco Y Y₁ a z ς hY h₁ ω := by
    rw [matchOf_eq]; simp only [hY, h₁, lt_irrefl, and_false, and_self, ↓reduceDIte]
  dualLate Y Y₁ a z ς hY hl ω := by rw [matchOf_eq]; simp only [hY, hl, ↓reduceDIte]; rfl
  staCat Y Y₁ Y₂ a z ς ω _ _ _ hω := (matchOf_laws hO hL Y₂).1 _ z ς ω hω
  staDual Y Y₁ a z ς ω hY h₁ hω :=
    (matchOf_laws hO hL Y₁).2.1 (a * D.bSlot (F.lv z) Y 0 Y₁) z (F.offD Y₁ ς) ω
      (by rw [(hO.dual Y Y₁ ς hY h₁).2]; exact hω)
  carries Y a z ς ω ω' hω hω' := (matchOf_laws hO hL Y).2.2 a z ς ω ω' hω hω'
  rep := hrep

end SymPlGH.Paper.Section14Record
