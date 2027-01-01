module

public import SymPlGH.Even.Direct.Route.RouteIslandCores
public import SymPlGH.Even.Direct.CircleCutsRails
public import SymPlGH.Even.Direct.White.WhitePetalUnglueEval

/-!
# The caps inside the island cores close words of rails

Lemma 14.37 (the enlarged leaf of a decoder closes the dual strand
between the two rails; no reader reads a rail letter), Lemma 14.34 (a circle inside
an owner is cut at its first read cap letter, off the rails).

A recipe has its caps on the rails (`Expr.CapRails`) when every cap word is a word of rail letters. The caps of the
enlarged recipe of an island owner close only the dual strand, a word of one letter of the strand of its shore, so an
island owner has its caps on the rails at its islands when the strands are rails (`islandsR_capRails_islandOwner`).
Appending words keeps the property at the islands (`Expr.IslandsR.capRails_append`), and so does the respelling
(`Expr.IslandsR.capRails_respell`, `islandCapRailsAt_respell`); the other owners of the moves hold their islands from
their factors (`Expr.IslandsR.unglueLast`, `Expr.IslandsR.unglueFirst`).

A cut of a circle is a read cap letter, off the rails; so at a state whose owners have their island caps on the rails
no cut falls on a cap word inside an island core (`islandCapsUncut_circleCuts`), the premise of the island cores of the
compressed expression with the readers at the cuts (`coresC_compressReplayC`, `routeCC_island_transfer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## Properties at the islands -/

section Islands

variable {closeL : ℕ → Bool} {P Q : Recipe → Prop}

/-- **A property at the islands implies every weaker property there.** -/
theorem Expr.IslandsR.imp (hPQ : ∀ e, P e → Q e) : ∀ {r : Recipe}, Expr.IslandsR closeL P r → Expr.IslandsR closeL Q r
  | .comp _ _, h => ⟨fun hi => hPQ _ (h.1 hi), Expr.IslandsR.imp hPQ h.2.1, Expr.IslandsR.imp hPQ h.2.2⟩
  | .tensor _ _, h => ⟨Expr.IslandsR.imp hPQ h.1, Expr.IslandsR.imp hPQ h.2⟩
  | .coupon _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

/-- **Two properties at the islands hold together there.** -/
theorem Expr.IslandsR.and : ∀ {r : Recipe}, Expr.IslandsR closeL P r → Expr.IslandsR closeL Q r →
    Expr.IslandsR closeL (fun e => P e ∧ Q e) r
  | .comp _ _, h, h' => ⟨fun hi => ⟨h.1 hi, h'.1 hi⟩, Expr.IslandsR.and h.2.1 h'.2.1, Expr.IslandsR.and h.2.2 h'.2.2⟩
  | .tensor _ _, h, h' => ⟨Expr.IslandsR.and h.1 h'.1, Expr.IslandsR.and h.2 h'.2⟩
  | .coupon _ _ _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap _, _, _ => trivial

/-- **A property at the islands of a wider closure test holds at the islands of a narrower one.** -/
theorem Expr.IslandsR.mono_close {closeL' : ℕ → Bool} (hc : ∀ l, closeL l = true → closeL' l = true) :
    ∀ {r : Recipe}, Expr.IslandsR closeL' P r → Expr.IslandsR closeL P r
  | .comp f _, h => by
      refine ⟨fun hi => h.1 ?_, Expr.IslandsR.mono_close hc h.2.1, Expr.IslandsR.mono_close hc h.2.2⟩
      cases f with
      | coupon l _ _ => exact hc l hi
      | _ => exact absurd hi (by simp [isIslandR])
  | .tensor _ _, h => ⟨Expr.IslandsR.mono_close hc h.1, Expr.IslandsR.mono_close hc h.2⟩
  | .coupon _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

/-- **A property at the islands carried along the subrecipes of a recipe within the program.** -/
theorem Expr.IslandsR.imp_within {n : ℕ} (hPQ : ∀ e, e.Within n → P e → Q e) :
    ∀ {r : Recipe}, r.Within n → Expr.IslandsR closeL P r → Expr.IslandsR closeL Q r
  | .comp _ _, hin, h => ⟨fun hi => hPQ _ hin (h.1 hi), Expr.IslandsR.imp_within hPQ hin.1 h.2.1,
      Expr.IslandsR.imp_within hPQ hin.2 h.2.2⟩
  | .tensor _ _, hin, h => ⟨Expr.IslandsR.imp_within hPQ hin.1 h.1, Expr.IslandsR.imp_within hPQ hin.2 h.2⟩
  | .coupon _ _ _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap _, _, _ => trivial

/-- A respelling keeps the island test. -/
theorem isIslandR_of_respellRel {ws ws' : WordProgram} {f g f' g' : Recipe} (hf : Expr.RespellRel ws ws' f f')
    (hi : isIslandR closeL (.comp f' g') = true) : isIslandR closeL (.comp f g) = true := by
  cases f' with
  | coupon l' s' t' =>
      cases f with
      | coupon l s t =>
          obtain ⟨rfl, -, -⟩ := hf
          exact hi
      | _ => exact hf.elim
  | _ => exact absurd hi (by simp [isIslandR])

/-- **A respelling carries a property at the islands**: its islands are the respellings of the islands. -/
theorem Expr.IslandsR.of_respellRel {ws ws' : WordProgram}
    (hPQ : ∀ e e', Expr.RespellRel ws ws' e e' → P e → Q e') :
    ∀ (r r' : Recipe), Expr.RespellRel ws ws' r r' → Expr.IslandsR closeL P r → Expr.IslandsR closeL Q r'
  | .comp f g, r', hr, h => by
      cases r' with
      | comp f' g' =>
          exact ⟨fun hi => hPQ _ _ hr (h.1 (isIslandR_of_respellRel hr.1 hi)),
            Expr.IslandsR.of_respellRel hPQ f f' hr.1 h.2.1, Expr.IslandsR.of_respellRel hPQ g g' hr.2 h.2.2⟩
      | _ => exact hr.elim
  | .tensor f g, r', hr, h => by
      cases r' with
      | tensor f' g' =>
          exact ⟨Expr.IslandsR.of_respellRel hPQ f f' hr.1 h.1, Expr.IslandsR.of_respellRel hPQ g g' hr.2 h.2⟩
      | _ => exact hr.elim
  | .coupon _ _ _, r', hr, _ => by cases r' <;> trivial
  | .identity _, r', hr, _ => by cases r' <;> trivial
  | .cup _, r', hr, _ => by cases r' <;> trivial
  | .cap _, r', hr, _ => by cases r' <;> trivial

/-- The leg through the current cup has no island when the current cup passes no closure test. -/
theorem Expr.islandsR_cupSnake {κ e₀ w z : ℕ} (hκ : closeL κ = false) :
    Expr.IslandsR closeL P (cupSnake κ e₀ w z) :=
  Expr.islandsR_of_noCloseCoupon ⟨⟨hκ, trivial⟩, trivial, trivial⟩

/-- **An owner with its last factor unglued has the islands of the owner it unglues** (Section 14). -/
theorem Expr.IslandsR.unglueLast {κ e₀ w l x y z : ℕ} {vb J : Recipe}
    (hold : Expr.IslandsR closeL P (.comp (.tensor vb (.coupon l x y)) J)) (hκ : closeL κ = false) :
    Expr.IslandsR closeL P (unglueLast κ e₀ w vb J y z) :=
  ⟨fun h => absurd h (by simp [isIslandR]), ⟨hold.2.1.1, trivial⟩, ⟨hold.2.2, Expr.islandsR_cupSnake hκ⟩⟩

/-- **An owner with its first factor unglued has the islands of the owner it unglues** (Section 14). -/
theorem Expr.IslandsR.unglueFirst {κ e₀ w l x y z : ℕ} {va J : Recipe}
    (hold : Expr.IslandsR closeL P (.comp (.tensor (.coupon l x y) va) J)) (hκ : closeL κ = false) :
    Expr.IslandsR closeL P (unglueFirst κ e₀ w va J z) :=
  ⟨fun h => absurd h (by simp [isIslandR]), ⟨trivial, hold.2.1.2⟩, ⟨Expr.islandsR_cupSnake hκ, hold.2.2⟩⟩

end Islands

/-! ## Caps on the rails -/

section Caps

variable {P : ℕ → Prop}

/-- **Every cap word of a recipe satisfies `P`** exactly when every address of its caps does. -/
theorem allCaps_iff : ∀ {r : Recipe}, AllCaps P r ↔ ∀ w ∈ Expr.capAddrs r, P w
  | .coupon _ _ _ => by simp [AllCaps, Expr.capAddrs]
  | .identity _ => by simp [AllCaps, Expr.capAddrs]
  | .cup _ => by simp [AllCaps, Expr.capAddrs]
  | .cap _ => by simp [AllCaps, Expr.capAddrs]
  | .comp f g => by
      simp only [AllCaps, Expr.capAddrs, List.mem_append, allCaps_iff (r := f), allCaps_iff (r := g)]
      exact ⟨fun h w hw => hw.elim (h.1 w) (h.2 w), fun h => ⟨fun w hw => h w (Or.inl hw),
        fun w hw => h w (Or.inr hw)⟩⟩
  | .tensor f g => by
      simp only [AllCaps, Expr.capAddrs, List.mem_append, allCaps_iff (r := f), allCaps_iff (r := g)]
      exact ⟨fun h w hw => hw.elim (h.1 w) (h.2 w), fun h => ⟨fun w hw => h w (Or.inl hw),
        fun w hw => h w (Or.inr hw)⟩⟩

/-- **A recipe all of whose cap words satisfy `P` has this property at its islands.** -/
theorem Expr.islandsR_of_allCaps {closeL : ℕ → Bool} :
    ∀ {r : Recipe}, AllCaps P r → Expr.IslandsR closeL (AllCaps P) r
  | .comp _ _, h => ⟨fun _ => h, Expr.islandsR_of_allCaps h.1, Expr.islandsR_of_allCaps h.2⟩
  | .tensor _ _, h => ⟨Expr.islandsR_of_allCaps h.1, Expr.islandsR_of_allCaps h.2⟩
  | .coupon _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

/-- **The cap words inside the island cores of a recipe satisfy `P`** when every island has all its cap words
satisfying `P`. -/
theorem islandCapsUncut_of_islandsR {closeL : ℕ → Bool} :
    ∀ {r : Recipe}, Expr.IslandsR closeL (AllCaps P) r → IslandCapsUncut closeL P r
  | .comp f g, h => by
      refine ⟨fun l s t e hl => ?_, islandCapsUncut_of_islandsR h.2.1, islandCapsUncut_of_islandsR h.2.2⟩
      subst e
      exact (h.1 hl).2
  | .tensor _ _, h => ⟨islandCapsUncut_of_islandsR h.1, islandCapsUncut_of_islandsR h.2⟩
  | .coupon _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

variable (rail : Letter → Bool)

/-- **A recipe with its caps on the rails** (Lemma 14.37): every cap word is a word of rail letters. -/
def Expr.CapRails (ws : WordProgram) (r : Recipe) : Prop :=
  AllCaps (fun w => ∀ a ∈ ws.word w, rail a = true) r

variable {rail}

/-- **Appending words keeps the caps on the rails** of a recipe within the program. -/
theorem Expr.CapRails.append {ws : WordProgram} (more : WordProgram) :
    ∀ {r : Recipe}, r.Within ws.length → r.CapRails rail ws → r.CapRails rail (ws ++ more)
  | .comp _ _, hin, h => ⟨Expr.CapRails.append more hin.1 h.1, Expr.CapRails.append more hin.2 h.2⟩
  | .tensor _ _, hin, h => ⟨Expr.CapRails.append more hin.1 h.1, Expr.CapRails.append more hin.2 h.2⟩
  | .coupon _ _ _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap w, hin, h => by
      intro a ha
      rw [WordProgram.word_append ws more hin] at ha
      exact h a ha

/-- **A respelling keeps the caps on the rails**: it reads copies of the cap words. -/
theorem Expr.CapRails.of_respellRel {ws ws' : WordProgram} {r r' : Recipe} (hR : Expr.RespellRel ws ws' r r')
    (h : r.CapRails rail ws) : r'.CapRails rail ws' :=
  allCaps_iff.mpr (capWords_rails_respell rail hR (allCaps_iff.mp h))

/-- **Appending words keeps the caps on the rails at the islands** of a recipe within the program. -/
theorem Expr.IslandsR.capRails_append {closeL : ℕ → Bool} {ws : WordProgram} (more : WordProgram) {r : Recipe}
    (h : Expr.IslandsR closeL (Expr.CapRails rail ws) r) (hin : r.Within ws.length) :
    Expr.IslandsR closeL (Expr.CapRails rail (ws ++ more)) r :=
  Expr.IslandsR.imp_within (fun _ he h' => h'.append more he) hin h

/-- **A respelling keeps the caps on the rails at the islands.** -/
theorem Expr.IslandsR.capRails_respell {closeL : ℕ → Bool} {ws ws' : WordProgram} {r r' : Recipe}
    (hR : Expr.RespellRel ws ws' r r') (h : Expr.IslandsR closeL (Expr.CapRails rail ws) r) :
    Expr.IslandsR closeL (Expr.CapRails rail ws') r' :=
  Expr.IslandsR.of_respellRel (fun _ _ he h' => h'.of_respellRel he) r r' hR h

/-- **The owner of a retired island has its caps on the rails** (Lemmas 14.22 and 14.37): its vacuum has no cap and
the only caps of its enlarged recipe close the dual strand, a word of one letter of the strand, a rail. -/
theorem capRails_islandOwner (s : Bool) {e ω src tgt : ℕ} {ta : TreeAddrs} {ea : EnlargedAddrs}
    {ws ws₀ : WordProgram} {lab : IslandShape → ℕ} {A A₀ : ℕ} (ad : IslandAddrs) (N chartL : ℕ)
    (gs : List GraftedDecoder) (hds : ws.word ta.dualStrand = [(A, true)]) (hA : rail (A, true) = true) :
    (Expr.comp (islandVacua s e (.coupon ω src tgt)) (islandJE ta ea ws₀ lab A₀ ad N chartL gs)).CapRails rail ws := by
  refine ⟨?_, allCaps_iff.mpr fun w hw a ha => ?_⟩
  · cases s <;> exact ⟨trivial, trivial⟩
  · rw [TreeAddrs.capAddrs_islandJE ta ea ws₀ lab A₀ ad N chartL gs w hw, hds, List.mem_singleton] at ha
    rw [ha]
    exact hA

/-- **The owner of a retired island has its caps on the rails at its islands** (Lemmas 14.22 and 14.37), when the
dual strand is the one-letter word of a rail. -/
theorem islandsR_capRails_islandOwner (closeL : ℕ → Bool) (s : Bool) {e ω src tgt : ℕ} {ta : TreeAddrs}
    {ea : EnlargedAddrs} {ws ws₀ : WordProgram} {lab : IslandShape → ℕ} {A A₀ : ℕ} (ad : IslandAddrs) (N chartL : ℕ)
    (gs : List GraftedDecoder) (hds : ws.word ta.dualStrand = [(A, true)]) (hA : rail (A, true) = true) :
    Expr.IslandsR closeL (Expr.CapRails rail ws)
      (.comp (islandVacua s e (.coupon ω src tgt)) (islandJE ta ea ws₀ lab A₀ ad N chartL gs)) :=
  Expr.islandsR_of_allCaps (capRails_islandOwner s ad N chartL gs hds hA)

end Caps

/-! ## No cut inside the island cores -/

section Cuts

variable (closeL : ℕ → Bool) (rail : Letter → Bool)

/-- **The owners of a state have their caps on the rails at their islands** (Lemma 14.37). -/
def IslandCapRailsAt (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → Expr.IslandsR closeL (Expr.CapRails rail p.1.1) r

variable {closeL rail}

/-- **The owners of the respelled state have their caps on the rails at their islands** when those of the state do: a
respelled owner reads copies of the words of the owner it respells. -/
theorem islandCapRailsAt_respell {p : MacroState} (h : IslandCapRailsAt closeL rail p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) :
    IslandCapRailsAt closeL rail (respellState p) := by
  intro v' hv' r' hr'
  obtain ⟨v, hv, -, ⟨l, hl, hvv⟩ | ⟨recipe, r'', hr, hr'', hrel, -⟩⟩ :=
    exists_rel_of_mem_right (respellState_nodes p hwf) v' hv'
  · rw [hvv, hl] at hr'
    exact absurd hr' Sum.inl_ne_inr
  · rw [hr''] at hr'
    obtain rfl := Sum.inr.inj hr'
    exact (h v hv recipe hr).capRails_respell hrel

end Cuts

end SymPlGH.Record.Direct
