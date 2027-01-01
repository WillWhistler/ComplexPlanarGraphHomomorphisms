module

public import SymPlGH.Even.Direct.PureCaps
public import SymPlGH.Even.Direct.Replay.ReplayRespell
public import SymPlGH.Even.Direct.IslandLabels
public import SymPlGH.Even.Direct.IslandEnlarged
public import SymPlGH.Even.Direct.White.WhitePetalUnglueEval

/-!
# The caps of a recipe outside its island cores

See Section 14 (the enlarged leaf of a decoder closes the dual strand between the two rails, inside the island core;
the cap of every word but a word of rails is read).

An island core is a composite whose first arm is a coupon of a closure label (`Expr.coreHead`, the form in a recipe of
the island test of the compiled expression). The cap addresses of a recipe outside its island cores (`Expr.capsOut`)
are its cap addresses but those inside such composites, and a property holds at the caps outside the cores
(`Expr.CapsOutIn`) when it holds at each of them; the caps outside the cores close words off the rails (`Expr.CapsOff`)
when no letter of those words is on the rails. The closure labels of a table are the closures of the charts of its two
shores on the strands of the shores (`ReplayTable.coreClose`).

The caps outside the cores are caps of the recipe (`Expr.capsOut_sub`), so a property of every cap holds outside the
cores (`Expr.CapsOutIn.of_capsIn`); it passes to compositions and juxtapositions (`Expr.CapsOutIn.comp`,
`Expr.CapsOutIn.tensor`); a composite on a coupon of a closure label has no cap outside the cores
(`Expr.capsOutIn_comp_core`). Appending words to the program keeps the words of the caps of a recipe read inside it
(`Expr.CapsOff.append`), and a respelled recipe reads at its caps outside the cores copies of the words of the caps
outside the cores of the recipe it respells (`Expr.RespellRel.capsOut`, `Expr.CapsOff.of_respellRel`). The enlarged
recipe of an island owner is an island core (`capsOut_islandJE`), and an owner with a factor unglued through a current
cup has, besides the caps outside the cores of the old owner, the cap of the dual leg of the cup
(`Expr.CapsOutIn.unglueLast`, `Expr.CapsOutIn.unglueFirst`). The owners of a state have their caps outside the cores
off the rails (`CapsOffAt`) at the respelled state when they have them at the state (`CapsOffAt.respell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

/-- **The head test of an island core**: a coupon whose label passes the closure test `core`. -/
def coreHead (core : ℕ → Bool) : SymPlGH.Record.Direct.Expr → Bool
  | .coupon l _ _ => core l
  | _ => false

/-- **The cap addresses of a recipe outside its island cores** (Section 14): those of `capAddrs`, the composites
whose first arm is a coupon of a closure label skipped. -/
def capsOut (core : ℕ → Bool) : SymPlGH.Record.Direct.Expr → List ℕ
  | .coupon _ _ _ => []
  | .identity _ => []
  | .cup _ => []
  | .cap w => [w]
  | .comp f g => if f.coreHead core then [] else capsOut core f ++ capsOut core g
  | .tensor f g => capsOut core f ++ capsOut core g

/-- **The property `P` at every cap address of a recipe outside its island cores.** -/
def CapsOutIn (core : ℕ → Bool) (P : ℕ → Prop) (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ w ∈ r.capsOut core, P w

/-- **The caps of a recipe outside its island cores close words off the rails** (Section 14). -/
def CapsOff (core : ℕ → Bool) (ws : WordProgram) (rail : Letter → Bool) (r : SymPlGH.Record.Direct.Expr) : Prop :=
  r.CapsOutIn core fun w => ∀ a ∈ ws.word w, rail a = false

variable {core : ℕ → Bool} {P Q : ℕ → Prop}

/-- **The caps outside the cores are caps of the recipe.** -/
theorem capsOut_sub : ∀ (r : SymPlGH.Record.Direct.Expr), ∀ w ∈ r.capsOut core, w ∈ capAddrs r
  | .coupon _ _ _, _, h => by simp [capsOut] at h
  | .identity _, _, h => by simp [capsOut] at h
  | .cup _, _, h => by simp [capsOut] at h
  | .cap w, _, h => by simpa [capsOut, capAddrs] using h
  | .comp f g, w, h => by
      simp only [capsOut] at h
      split_ifs at h with hc
      · exact absurd h List.not_mem_nil
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (capsOut_sub f w h)
        · exact List.mem_append_right _ (capsOut_sub g w h)
  | .tensor f g, w, h => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (capsOut_sub f w h)
      · exact List.mem_append_right _ (capsOut_sub g w h)

/-- A coupon has its caps outside the cores. -/
theorem capsOutIn_coupon (l s t : ℕ) : (Expr.coupon l s t).CapsOutIn core P := fun _ h => by simp [capsOut] at h

/-- An identity has its caps outside the cores. -/
theorem capsOutIn_identity (w : ℕ) : (Expr.identity w).CapsOutIn core P := fun _ h => by simp [capsOut] at h

/-- A cup has its caps outside the cores. -/
theorem capsOutIn_cup (w : ℕ) : (Expr.cup w).CapsOutIn core P := fun _ h => by simp [capsOut] at h

/-- A cap has its caps outside the cores exactly when its word satisfies `P`. -/
theorem capsOutIn_cap {w : ℕ} : (Expr.cap w).CapsOutIn core P ↔ P w := by
  simp [CapsOutIn, capsOut]

/-- A cap whose word satisfies `P` has its caps outside the cores. -/
theorem CapsOutIn.cap {w : ℕ} (h : P w) : (Expr.cap w).CapsOutIn core P := capsOutIn_cap.mpr h

/-- A tensor has its caps outside the cores exactly when both factors do. -/
theorem capsOutIn_tensor {f g : SymPlGH.Record.Direct.Expr} :
    (Expr.tensor f g).CapsOutIn core P ↔ f.CapsOutIn core P ∧ g.CapsOutIn core P := by
  simp only [CapsOutIn, capsOut, List.mem_append]
  exact ⟨fun h => ⟨fun w hw => h w (Or.inl hw), fun w hw => h w (Or.inr hw)⟩, fun h w hw => hw.elim (h.1 w) (h.2 w)⟩

/-- A tensor of factors with caps outside the cores has its caps outside the cores. -/
theorem CapsOutIn.tensor {f g : SymPlGH.Record.Direct.Expr} (hf : f.CapsOutIn core P) (hg : g.CapsOutIn core P) :
    (Expr.tensor f g).CapsOutIn core P :=
  capsOutIn_tensor.mpr ⟨hf, hg⟩

/-- **A composite passes the property from its two arms.** -/
theorem CapsOutIn.comp {f g : SymPlGH.Record.Direct.Expr} (hf : f.CapsOutIn core P) (hg : g.CapsOutIn core P) :
    (Expr.comp f g).CapsOutIn core P := by
  intro w hw
  simp only [capsOut] at hw
  split_ifs at hw with hc
  · exact absurd hw List.not_mem_nil
  · rcases List.mem_append.mp hw with hw | hw
    · exact hf w hw
    · exact hg w hw

/-- **The arms of a composite that is no island core keep the property.** -/
theorem CapsOutIn.comp_left {f g : SymPlGH.Record.Direct.Expr} (h : (Expr.comp f g).CapsOutIn core P)
    (hc : f.coreHead core = false) : f.CapsOutIn core P := fun w hw =>
  h w (by simp only [capsOut, hc]; exact List.mem_append_left _ hw)

/-- If a composite has its caps outside the cores and its left factor is not headed by a core, so
does its right factor. -/
theorem CapsOutIn.comp_right {f g : SymPlGH.Record.Direct.Expr} (h : (Expr.comp f g).CapsOutIn core P)
    (hc : f.coreHead core = false) : g.CapsOutIn core P := fun w hw =>
  h w (by simp only [capsOut, hc]; exact List.mem_append_right _ hw)

/-- The first arm of a composite whose first arm is a juxtaposition is no island core. -/
theorem coreHead_tensor (f g : SymPlGH.Record.Direct.Expr) : (Expr.tensor f g).coreHead core = false := rfl

/-- Having caps outside the cores is monotone in the predicate on the cap words. -/
theorem CapsOutIn.mono {r : SymPlGH.Record.Direct.Expr} (h : r.CapsOutIn core P) (hPQ : ∀ w, P w → Q w) :
    r.CapsOutIn core Q :=
  fun w hw => hPQ w (h w hw)

/-- **A property of every cap holds at the caps outside the cores.** -/
theorem CapsOutIn.of_capsIn {r : SymPlGH.Record.Direct.Expr} (h : r.CapsIn P) : r.CapsOutIn core P :=
  fun w hw => (capsIn_iff r).mp h w (capsOut_sub r w hw)

/-- **Caps off the rails everywhere are off the rails outside the cores.** -/
theorem CapsOff.of_capsIn {ws : WordProgram} {rail : Letter → Bool} {r : SymPlGH.Record.Direct.Expr}
    (h : r.CapsIn fun w => ∀ a ∈ ws.word w, rail a = false) : r.CapsOff core ws rail :=
  CapsOutIn.of_capsIn h

/-- **Appending words to the program keeps the caps outside the cores of a recipe read inside it off the rails.** -/
theorem CapsOff.append {ws : WordProgram} {rail : Letter → Bool} {r : SymPlGH.Record.Direct.Expr}
    (h : r.CapsOff core ws rail) (hin : r.Within ws.length) (more : WordProgram) :
    r.CapsOff core (ws ++ more) rail := by
  intro w hw
  rw [WordProgram.word_append ws more (addresses_lt r hin w (capAddrs_sub r w (capsOut_sub r w hw)))]
  exact h w hw

/-- **A respelled coupon keeps the head test**: respelling keeps the labels. -/
theorem RespellRel.coreHead_eq {ws ws' : WordProgram} :
    ∀ {f f' : SymPlGH.Record.Direct.Expr}, RespellRel ws ws' f f' → f'.coreHead core = f.coreHead core
  | .coupon l s t, f', h => by
      cases f' <;> simp only [RespellRel] at h
      simp only [coreHead, h.1]
  | .identity _, f', h => by cases f' <;> first | rfl | exact (h : False).elim
  | .cup _, f', h => by cases f' <;> first | rfl | exact (h : False).elim
  | .cap _, f', h => by cases f' <;> first | rfl | exact (h : False).elim
  | .comp _ _, f', h => by cases f' <;> first | rfl | exact (h : False).elim
  | .tensor _ _, f', h => by cases f' <;> first | rfl | exact (h : False).elim

/-- **Respelled recipes read copies of the words of the recipe at their caps outside the cores.** -/
theorem RespellRel.capsOut {ws ws' : WordProgram} :
    ∀ (r r' : SymPlGH.Record.Direct.Expr), RespellRel ws ws' r r' →
      ∀ b ∈ r'.capsOut core, ∃ a ∈ r.capsOut core, ws'.word b = ws.word a
  | .coupon _ _ _, r', h, b, hb => by
      cases r' <;> simp only [RespellRel] at h
      simp [Expr.capsOut] at hb
  | .identity _, r', h, b, hb => by
      cases r' <;> simp only [RespellRel] at h
      simp [Expr.capsOut] at hb
  | .cup _, r', h, b, hb => by
      cases r' <;> simp only [RespellRel] at h
      simp [Expr.capsOut] at hb
  | .cap w, r', h, b, hb => by
      cases r' <;> simp only [RespellRel] at h
      simp only [Expr.capsOut, List.mem_singleton] at hb
      subst hb
      exact ⟨w, by simp [Expr.capsOut], h.word⟩
  | .comp f g, r', h, b, hb => by
      cases r' with
      | comp f' g' =>
          simp only [RespellRel] at h
          simp only [Expr.capsOut, RespellRel.coreHead_eq h.1] at hb ⊢
          split_ifs at hb ⊢ with hc
          · exact absurd hb List.not_mem_nil
          · rcases List.mem_append.mp hb with hb | hb
            · obtain ⟨a, ha, e⟩ := RespellRel.capsOut f f' h.1 b hb
              exact ⟨a, List.mem_append_left _ ha, e⟩
            · obtain ⟨a, ha, e⟩ := RespellRel.capsOut g g' h.2 b hb
              exact ⟨a, List.mem_append_right _ ha, e⟩
      | _ => simp only [RespellRel] at h
  | .tensor f g, r', h, b, hb => by
      cases r' with
      | tensor f' g' =>
          simp only [RespellRel] at h
          simp only [Expr.capsOut] at hb
          rcases List.mem_append.mp hb with hb | hb
          · obtain ⟨a, ha, e⟩ := RespellRel.capsOut f f' h.1 b hb
            exact ⟨a, by simp only [Expr.capsOut]; exact List.mem_append_left _ ha, e⟩
          · obtain ⟨a, ha, e⟩ := RespellRel.capsOut g g' h.2 b hb
            exact ⟨a, by simp only [Expr.capsOut]; exact List.mem_append_right _ ha, e⟩
      | _ => simp only [RespellRel] at h

/-- **The caps outside the cores of a respelled recipe are off the rails** when those of the recipe are: a respelled
cap reads a copy of the word of a cap of the recipe. -/
theorem CapsOff.of_respellRel {ws ws' : WordProgram} {rail : Letter → Bool} {r r' : SymPlGH.Record.Direct.Expr}
    (hrel : RespellRel ws ws' r r') (h : r.CapsOff core ws rail) : r'.CapsOff core ws' rail := by
  intro w hw
  obtain ⟨a, ha, e⟩ := RespellRel.capsOut r r' hrel w hw
  rw [e]
  exact h a ha

/-! ## The owners with a factor unglued -/

/-- **The owner with its last factor unglued** (Section 14) has, besides the caps outside the cores of the old owner,
the cap of the dual leg of the current cup. -/
theorem CapsOutIn.unglueLast {κ e₀ w l x y z : ℕ} {vb J : SymPlGH.Record.Direct.Expr}
    (hold : (Expr.comp (.tensor vb (.coupon l x y)) J).CapsOutIn core P) (hz : P z) :
    (unglueLast κ e₀ w vb J y z).CapsOutIn core P := by
  have hvb : vb.CapsOutIn core P :=
    (capsOutIn_tensor.mp (hold.comp_left (coreHead_tensor _ _))).1
  have hJ : J.CapsOutIn core P := hold.comp_right (coreHead_tensor _ _)
  exact CapsOutIn.comp (CapsOutIn.tensor hvb (capsOutIn_cup y))
    (CapsOutIn.tensor hJ (CapsOutIn.comp (CapsOutIn.tensor (capsOutIn_coupon κ e₀ w) (capsOutIn_identity z))
      (CapsOutIn.tensor (capsOutIn_identity z) (CapsOutIn.cap hz))))

/-- **The owner with its first factor unglued** (Section 14) has, besides the caps outside the cores of the old owner,
the cap of the dual leg of the current cup. -/
theorem CapsOutIn.unglueFirst {κ e₀ w l x y z : ℕ} {va J : SymPlGH.Record.Direct.Expr}
    (hold : (Expr.comp (.tensor (.coupon l x y) va) J).CapsOutIn core P) (hz : P z) :
    (unglueFirst κ e₀ w va J z).CapsOutIn core P := by
  have hva : va.CapsOutIn core P :=
    (capsOutIn_tensor.mp (hold.comp_left (coreHead_tensor _ _))).2
  have hJ : J.CapsOutIn core P := hold.comp_right (coreHead_tensor _ _)
  exact CapsOutIn.comp (CapsOutIn.tensor (capsOutIn_cup z) hva)
    (CapsOutIn.tensor (CapsOutIn.comp (CapsOutIn.tensor (capsOutIn_coupon κ e₀ w) (capsOutIn_identity z))
      (CapsOutIn.tensor (capsOutIn_identity z) (CapsOutIn.cap hz))) hJ)

end Expr

/-! ## The island cores -/

/-- **The enlarged recipe of an island owner is an island core** (Section 14): it is the closure coupon followed by
the enlarged tree, so it has no cap outside the cores when its closure label passes the closure test. -/
theorem capsOut_islandJE {core : ℕ → Bool} (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram)
    (lab : IslandShape → ℕ) (A : ℕ) (ad : IslandAddrs) (N chartL : ℕ) (gs : List GraftedDecoder)
    (h : core (lab (.cl A N chartL)) = true) : (islandJE ta ea ws lab A ad N chartL gs).capsOut core = [] := by
  simp [islandJE, Expr.capsOut, Expr.coreHead, h]

/-! ## The owners of a state -/

/-- **The caps of the owners of a state outside their island cores close words off the rails** (Section 14). -/
def CapsOffAt (core : ℕ → Bool) (rail : Letter → Bool) (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CapsOff core p.1.1 rail

/-- **The caps of the respelled owners outside their island cores are off the rails** when those of the owners are: a
respelled owner reads copies of the words of the owner it respells. -/
theorem CapsOffAt.respell {core : ℕ → Bool} {rail : Letter → Bool} {p : MacroState} (h : CapsOffAt core rail p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) : CapsOffAt core rail (respellState p) := by
  intro v' hv' r' hr'
  obtain ⟨v, hv, -, ⟨l, hl, hvv⟩ | ⟨recipe, r'', hr, hr'', hrel, -⟩⟩ :=
    exists_rel_of_mem_right (respellState_nodes p hwf) v' hv'
  · rw [hvv, hl] at hr'
    exact absurd hr' Sum.inl_ne_inr
  · rw [hr''] at hr'
    obtain rfl := Sum.inr.inj hr'
    exact Expr.CapsOff.of_respellRel hrel (h v hv recipe hr)

/-! ## The closure labels of a table -/

/-- **The closure labels of a table** (Section 14): the labels of the closures of the charts of either shore on the
strand of the shore; the closure label does not read the current of its shape (`ReplayTable.islandLabel_wordFree`). -/
def ReplayTable.coreClose {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (l : ℕ) : Bool :=
  [false, true].any fun s => (T.charts s).any fun ch => T.islandLabel (.cl (T.L.strand s) 0 ch) == l

/-- A label is closed by a core exactly when it is the island label of a closing chart. -/
theorem ReplayTable.coreClose_iff {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (l : ℕ) :
    T.coreClose l = true ↔ ∃ s, ∃ ch ∈ T.charts s, T.islandLabel (.cl (T.L.strand s) 0 ch) = l := by
  simp only [ReplayTable.coreClose, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨s, -, ch, hch, e⟩
    exact ⟨s, ch, hch, e⟩
  · rintro ⟨s, ch, hch, e⟩
    exact ⟨s, by cases s <;> simp, ch, hch, e⟩

/-- **The closure of a chart of a shore passes the closure test**, at every current of its shape. -/
theorem ReplayTable.coreClose_cl {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {s : Bool} {ch : ℕ}
    (h : ch ∈ T.charts s) (N : ℕ) : T.coreClose (T.islandLabel (.cl (T.L.strand s) N ch)) = true :=
  (T.coreClose_iff _).mpr ⟨s, ch, h, rfl⟩

end SymPlGH.Record.Direct
